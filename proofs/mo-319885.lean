import OMAStatements.S_mo_319885
namespace OMA.S_mo_319885
open Matrix Finset
private def cval (t : ZMod 3) : ℝ := if t=0 then 2 else -1
private def ci (t : ZMod 3) : ℤ := if t=0 then 2 else -1
private lemma cast_ci (t : ZMod 3) : (ci t : ℝ)=cval t := by by_cases h : t=0 <;> simp [ci,cval,h]
private lemma c_mul (t u : ZMod 3) : cval t*cval u=cval (t+u)+cval (t-u) := by
  have h : ∀ t u : ZMod 3, ci t*ci u=ci (t+u)+ci (t-u) := by decide
  simp only [←cast_ci];exact_mod_cast h t u
private lemma c_sum (t u : ZMod 3) (hu : u≠0) : cval t+cval (t+u)+cval (t-u)=0 := by
  have h : ∀ t u : ZMod 3, u≠0 → ci t+ci (t+u)+ci (t-u)=0 := by decide
  simp only [←cast_ci];exact_mod_cast h t u hu
private lemma pair_comm {k : ℕ} (x y : G k) : pair x y=pair y x := by simp [pair,mul_comm]
private lemma pair_add {k : ℕ} (x y z : G k) : pair x (y+z)=pair x y+pair x z := by simp [pair,mul_add,sum_add_distrib]
private lemma pair_sub {k : ℕ} (x y z : G k) : pair x (y-z)=pair x y-pair x z := by simp [pair,mul_sub,sum_sub_distrib]
private lemma count {k : ℕ} (x : G k) :
    ∑ y,cval (pair x y)=if x=0 then 2*(Fintype.card (G k):ℝ) else 0 := by
  classical
  split_ifs with h
  · subst x;simp [pair,cval];ring
  · obtain ⟨i,hi⟩ : ∃ i,x i≠0 := by simpa [funext_iff] using h
    let e : G k := Pi.single i 1
    have he : pair x e=x i := by simp [pair,e,Pi.single_apply,Finset.sum_ite_eq']
    have ht (z : G k) : (∑ y,cval (pair x (y+z)))=∑ y,cval (pair x y) :=
      Equiv.sum_comp (Equiv.addRight z) (fun y => cval (pair x y))
    have hsum := Finset.sum_congr (rfl : (Finset.univ : Finset (G k))=Finset.univ) (fun y _ => c_sum (pair x y) (x i) hi)
    simp only [sum_add_distrib,sum_const_zero] at hsum
    have ha := ht e
    have hb := ht (-e)
    simp only [pair_add,he] at ha
    simp only [←sub_eq_add_neg,pair_sub,he] at hb
    linarith
private lemma M_sq {k : ℕ} (x y : G k) :
    (ternary k*ternary k) x y =
      (if y=x then 2*(Fintype.card (G k):ℝ) else 0) +
      (if y= -x then 2*(Fintype.card (G k):ℝ) else 0) := by
  rw [Matrix.mul_apply]
  change ∑ z,cval (pair x z)*cval (pair z y)=_
  calc _ = ∑ z,(cval (pair z (x+y))+cval (pair z (x-y))) := by
         apply sum_congr rfl;intro z _;rw [pair_comm x z,c_mul,pair_add,pair_sub]
       _ = _ := by
         simp only [sum_add_distrib,pair_comm _ (x+y),pair_comm _ (x-y),count]
         have h1 : x+y=0 ↔ y= -x := by rw [add_comm,add_eq_zero_iff_eq_neg]
         have h2 : x-y=0 ↔ y=x := by rw [sub_eq_zero,eq_comm]
         simp only [h1,h2];exact add_comm _ _
end OMA.S_mo_319885
namespace OMA.S_mo_319885
open Matrix Finset
open scoped Matrix.Norms.L2Operator
private lemma symm_ternary (k : ℕ) : (ternary k).IsSymm :=
  Matrix.IsSymm.ext fun x y => by simp only [ternary,Matrix.of_apply,pair_comm x y]
private lemma old_norm (k : ℕ) : op (ternary k) = 2*Real.sqrt (Fintype.card (G k)) := by
  classical
  let A := ternary k
  let p := Equiv.neg (G k)
  let P : Sq (G k) := p.permMatrix ℝ
  let n : ℝ := Fintype.card (G k)
  have hn : 0<n := by dsimp [n];positivity
  have hA : Aᴴ=A := (Matrix.conjTranspose_eq_transpose_of_trivial A).trans (symm_ternary k)
  have hsq : A*A=(2*n) • (1+P) := by
    ext x y
    rw [M_sq]
    change _= (2*n)*((1:Sq (G k)) x y+P x y)
    rw [Matrix.one_apply]
    have hpentry : P x y=(if y= -x then 1 else 0) := by simp [P,p,Equiv.toPEquiv_apply,eq_comm]
    have hxy : (if x=y then (1:ℝ) else 0)=(if y=x then 1 else 0) := if_congr eq_comm rfl rfl
    rw [hpentry,hxy]
    simp only [mul_add,mul_ite,mul_one,mul_zero,n]
  have hp : ‖(1:Sq (G k))+P‖=2 := by
    apply le_antisymm
    · have := norm_add_le (1:Sq (G k)) P
      rw [norm_one,show ‖P‖=1 from Matrix.permMatrix_l2_opNorm_eq _] at this
      linarith
    · let v := EuclideanSpace.basisFun (G k) ℝ (0:G k)
      have hv : ‖v‖=1 := (EuclideanSpace.basisFun _ ℝ).norm_eq_one _
      have hf : ((1:Sq (G k))+P).toEuclideanLin v=(2:ℝ) • v := by
        ext i
        change (((1:Sq (G k))+P) *ᵥ v.ofLp) i=2*v i
        rw [Matrix.add_mulVec,Matrix.one_mulVec,Matrix.permMatrix_mulVec]
        by_cases h:i=0 <;> simp [v,p,Function.comp_def,EuclideanSpace.basisFun_apply,PiLp.single_apply,h] <;> ring
      have h := ((1:Sq (G k))+P).toEuclideanLin.toContinuousLinearMap.le_opNorm v
      change ‖((1:Sq (G k))+P).toEuclideanLin v‖ ≤ ‖(1:Sq (G k))+P‖*‖v‖ at h
      rw [hf,norm_smul,hv] at h;norm_num at h;exact h
  have hh := Matrix.l2_opNorm_conjTranspose_mul_self A
  rw [hA,hsq,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),hp] at hh
  change ‖A‖=2*Real.sqrt n
  nlinarith only [hh,Real.sq_sqrt hn.le,Real.sqrt_nonneg n,norm_nonneg A]

private lemma soft_rows (k : ℕ) (x : G k) :
    3*(∑ y,soft 1 (ternary k) x y)=(Fintype.card (G k):ℝ)+(if x=0 then 2*(Fintype.card (G k):ℝ) else 0) := by
  have hh (y : G k) : 3*soft 1 (ternary k) x y=1+cval (pair x y) := by
    by_cases h : pair x y=0 <;> norm_num [ternary,soft,cval,h,Real.sign_of_pos,Real.sign_of_neg]
  rw [Finset.mul_sum]
  simp_rw [hh,Finset.sum_add_distrib,count]
  simp
private lemma new_norm (k : ℕ) : ((Fintype.card (G k):ℝ)+2)/3 ≤ op (soft 1 (ternary k)) := by
  let n : ℝ := Fintype.card (G k)
  let B := soft 1 (ternary k)
  let v : EuclideanSpace ℝ (G k) := WithLp.toLp 2 (fun _ => 1)
  have hn : 0<n := by dsimp [n];positivity
  have hv : ‖v‖^2=n := by rw [EuclideanSpace.real_norm_sq_eq];simp [v,n]
  have h : inner ℝ v (B.toEuclideanLin v) ≤ op B*‖v‖^2 :=
    calc _ ≤ ‖v‖*‖B.toEuclideanLin v‖ := real_inner_le_norm _ _
         _ ≤ ‖v‖*(op B*‖v‖) := mul_le_mul_of_nonneg_left (B.toEuclideanLin.toContinuousLinearMap.le_opNorm _) (norm_nonneg _)
         _ = _ := by ring
  have hsum := Finset.sum_congr (rfl : (Finset.univ : Finset (G k))=Finset.univ) (fun x _ => soft_rows k x)
  simp only [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true] at hsum
  have he : inner ℝ v (B.toEuclideanLin v)=∑ x,∑ y,B x y := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [v,Matrix.toLpLin_apply,dotProduct,Matrix.mulVec]
  rw [he,hv] at h
  change 3*(∑ x,∑ y,B x y)=n*n+2*n at hsum
  change (n+2)/3 ≤ op B
  apply (le_of_mul_le_mul_right _ hn)
  nlinarith only [h,hsum]
end OMA.S_mo_319885
namespace OMA.S_mo_319885
open Matrix Finset
private lemma scalar_bound {r t : ℝ} (hr : 0 ≤ r) :
    |Real.sign t*max (|t|-r) 0| ≤ |t| := by
  rcases lt_trichotomy t 0 with h|h|h
  · rw [Real.sign_of_neg h,neg_one_mul,abs_neg,abs_of_nonneg (le_max_right _ _)]
    exact max_le (sub_le_self _ hr) (abs_nonneg _)
  · simp [h,hr]
  · rw [Real.sign_of_pos h,one_mul,abs_of_nonneg (le_max_right _ _)]
    exact max_le (sub_le_self _ hr) (abs_nonneg _)

private lemma universal {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Sq ι) (hA : A.IsSymm)
    {r : ℝ} (hr : 0 ≤ r) : op (soft r A) ≤ Real.sqrt (Fintype.card ι)*op A := by
  have hA0 : 0 ≤ op A := norm_nonneg _
  have row (i : ι) : ∑ j,(A i j)^2 ≤ op A^2 := by
    let v := EuclideanSpace.basisFun ι ℝ i
    have h := A.toEuclideanLin.toContinuousLinearMap.le_opNorm v
    change ‖A.toEuclideanLin v‖ ≤ op A*‖v‖ at h
    rw [show ‖v‖=1 from (EuclideanSpace.basisFun ι ℝ).norm_eq_one i,mul_one] at h
    have hh := (sq_le_sq₀ (norm_nonneg _) hA0).2 h
    rw [EuclideanSpace.real_norm_sq_eq] at hh
    simpa [v,EuclideanSpace.basisFun_apply,Matrix.toLpLin_apply,Matrix.mulVec_single_one,hA.apply] using hh
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Real.sqrt_nonneg _) hA0)
  intro x
  change ‖(soft r A).toEuclideanLin x‖ ≤ Real.sqrt (Fintype.card ι)*op A*‖x‖
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.real_norm_sq_eq,mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  have each (i : ι) : (((soft r A).toEuclideanLin x) i)^2 ≤ op A^2*‖x‖^2 := by
    change (∑ j,soft r A i j*x j)^2 ≤ _
    apply (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
    rw [EuclideanSpace.real_norm_sq_eq]
    apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    exact (Finset.sum_le_sum fun j _ => sq_le_sq.mpr (scalar_bound (t:=A i j) hr)).trans (row i)
  calc _ ≤ ∑ _i : ι, op A^2*‖x‖^2 := sum_le_sum fun i _ => each i
       _ = _ := by simp;ring
end OMA.S_mo_319885
namespace OMA.S_mo_319885
open Matrix Finset
private lemma nonnegative_eigen_norm {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (B : Sq ι) (hs : B.IsSymm) (hb : ∀ i j,0 ≤ B i j)
    (u : ι→ℝ) (hu : ∀ i,0<u i) (r : ℝ) (hr : 0 ≤ r)
    (he : ∀ i,∑ j,B i j*u j=r*u i) : op B=r := by
  have hd (i : ι) : (∑ j,B i j*u j/u i)=r := by rw [←sum_div,he,mul_div_cancel_right₀ _ (hu i).ne']
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ hr;intro x
    change ‖B.toEuclideanLin x‖ ≤ r*‖x‖
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr (norm_nonneg _))).mp
    have hrow (i : ι) : ((B.toEuclideanLin x) i)^2 ≤ r*∑ j,(B i j*u i/u j)*(x j)^2 := by
      change (∑ j,B i j*x j)^2 ≤ _
      rw [←hd i]
      apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
      · intro j _;exact div_nonneg (mul_nonneg (hb i j) (hu j).le) (hu i).le
      · intro j _;exact mul_nonneg (div_nonneg (mul_nonneg (hb i j) (hu i).le) (hu j).le) (sq_nonneg _)
      · intro j _
        apply le_of_eq
        field_simp [ne_of_gt (hu i),ne_of_gt (hu j)]
    rw [EuclideanSpace.real_norm_sq_eq,mul_pow,EuclideanSpace.real_norm_sq_eq]
    apply (sum_le_sum fun i _ => hrow i).trans_eq
    rw [←mul_sum,Finset.sum_comm]
    simp_rw [←Finset.sum_mul]
    have hc (j : ι) : ∑ i,B i j*u i/u j=r := by
      calc _ = ∑ i,B j i*u i/u j := by apply sum_congr rfl; intro i _;rw [hs.apply j i]
           _ = _ := hd j
    simp_rw [hc,←Finset.mul_sum];ring
  · let v := WithLp.toLp 2 u
    have hv : 0<‖v‖ := norm_pos_iff.mpr (by
      intro h
      have hh := congrArg (fun w : EuclideanSpace ℝ ι => w (Classical.arbitrary ι)) h
      exact (hu _).ne' hh)
    have hV : B.toEuclideanLin v=r • v := by ext i;exact he i
    have h := B.toEuclideanLin.toContinuousLinearMap.le_opNorm v
    change ‖B.toEuclideanLin v‖ ≤ op B*‖v‖ at h
    rw [hV,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr] at h
    exact le_of_mul_le_mul_right h hv

private lemma threshold_norm (k : ℕ) :
    op (soft 1 (ternary k)) =
      ((Fintype.card (G k):ℝ)+Real.sqrt ((Fintype.card (G k):ℝ)^2+24*(Fintype.card (G k):ℝ)))/6 := by
  classical
  let n : ℝ := Fintype.card (G k)
  let r := (n+Real.sqrt (n^2+24*n))/6
  have hn : 0<n := by dsimp [n];positivity
  have hr : 0<r := by dsimp [r];positivity
  have hroot : r^2=n*r/3+2*n/3 := by
    dsimp [r];nlinarith only [Real.sq_sqrt (by positivity : 0 ≤ n^2+24*n)]
  let b := 2*n/(3*r)
  have hb : 0<b := by dsimp [b];positivity
  have hbmul : b*r=2*n/3 := by dsimp [b];field_simp
  have hbr : r=n/3+b := by apply (mul_right_cancel₀ hr.ne');nlinarith only [hroot,hbmul]
  let B := soft 1 (ternary k)
  have hcol (x : G k) : B x 0=1 := by norm_num [B,soft,ternary,pair,Real.sign_of_pos]
  refine nonnegative_eigen_norm B ?_ ?_ (fun i => 1+(if i=0 then b else 0)) ?_ r hr.le ?_
  · apply Matrix.IsSymm.ext;intro i j;change soft 1 (ternary k) j i=soft 1 (ternary k) i j
    simp only [soft,Matrix.of_apply,(symm_ternary k).apply i j]
  · intro i j;by_cases h:pair i j=0 <;> norm_num [B,soft,ternary,h,Real.sign_of_neg,Real.sign_of_pos]
  · intro i;split_ifs <;> positivity
  · intro i
    have h := soft_rows k i
    change 3*(∑ j,B i j)=n+(if i=0 then 2*n else 0) at h
    calc (∑ j,B i j*(1+if j=0 then b else 0)) = (∑ j,B i j)+b := by simp [mul_add,mul_ite,Finset.sum_add_distrib,hcol]
         _ = _ := by by_cases hh:i=0 <;> simp only [hh,if_true,if_false,add_zero] at h ⊢ <;> nlinarith only [h,hbr,hbmul]
end OMA.S_mo_319885
namespace OMA.S_mo_319885
private lemma threshold_cross {n : ℝ} (hn : 0<n) :
    2*Real.sqrt n < (n+Real.sqrt (n^2+24*n))/6 ↔ 25<n := by
  let z := Real.sqrt n
  let r := (n+Real.sqrt (n^2+24*n))/6
  have hz : 0<z := Real.sqrt_pos.mpr hn
  have hz2 : z^2=n := Real.sq_sqrt hn.le
  have hr2 : r^2=n*r/3+2*n/3 := by
    dsimp [r];nlinarith only [Real.sq_sqrt (by positivity : 0 ≤ n^2+24*n)]
  have hrn : n/3 ≤ r := by
    dsimp [r];nlinarith only [Real.sq_sqrt (by positivity : 0 ≤ n^2+24*n),Real.sqrt_nonneg (n^2+24*n),hn]
  have hp : 0<r+2*z-n/3 := by linarith
  have heq : 3*(r-2*z)*(r+2*z-n/3)=2*n*(z-5) := by linear_combination 3*hr2-12*hz2
  change 2*z<r ↔ _
  constructor
  · intro hh
    have hpos : 0<z-5 := pos_of_mul_pos_right (heq ▸ mul_pos (mul_pos (by norm_num) (sub_pos.mpr hh)) hp) (by positivity : 0 ≤ 2*n)
    nlinarith only [hz2,hpos,mul_pos hpos (by linarith : 0<z+5)]
  · intro hh
    have hz5 : 0<z-5 := by nlinarith only [hz,hz2,hh]
    have hpos : 0<3*(r-2*z) := pos_of_mul_pos_left (heq.symm ▸ mul_pos (by positivity : 0<2*n) hz5) hp.le
    linarith
end OMA.S_mo_319885
namespace OMA.S_mo_319885
private theorem solution : type_of% @main := by
  constructor
  · intro n A hA r hr;simpa using universal A hA hr
  · intro k
    have hc : (Fintype.card (G k):ℝ)=(3:ℝ)^k := by simp [G]
    have ha := old_norm k
    have hb := threshold_norm k
    rw [hc] at ha hb
    exact ⟨symm_ternary k,ha,hb,by rw [ha,hb];exact threshold_cross (by positivity)⟩
end OMA.S_mo_319885
theorem OMA.solution : type_of% @OMA.S_mo_319885.main := OMA.S_mo_319885.solution
