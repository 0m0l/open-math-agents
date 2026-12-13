import OMAStatements.S_mo_228115
namespace OMA.S_mo_228115
open Matrix Finset
private lemma trans_orth {n : ℕ} (V : Orth n) : (V:Sq n)ᵀ*(V:Sq n)=1 :=
  Unitary.coe_star_mul_self V
private lemma orth_trans {n : ℕ} (V : Orth n) : (V:Sq n)*(V:Sq n)ᵀ=1 :=
  Unitary.coe_mul_star_self V

private lemma col_inner {n : ℕ} (A B : Sq n) (i j : Fin n) :
    inner ℝ (col A i) (col B j)=(Aᵀ*B) i j := by
  exact inner_matrix_col_col A B i j

private lemma col_unit {n : ℕ} (Q : Orth n) (i : Fin n) : ‖col (Q:Sq n) i‖=1 := by
  have hi := col_inner (Q:Sq n) (Q:Sq n) i i
  rw [trans_orth,Matrix.one_apply_eq,real_inner_self_eq_norm_sq] at hi
  nlinarith [norm_nonneg (col (Q:Sq n) i)]

private lemma expansion {n : ℕ} (S : Sq n) (Q V : Orth n) :
    score S Q=∑ j,inner ℝ (col ((Q:Sq n)*(V:Sq n)) j) (col (S*(V:Sq n)) j) := by
  simp only [col_inner]
  change ((Q:Sq n)ᵀ*S).trace=(((Q:Sq n)*(V:Sq n))ᵀ*(S*(V:Sq n))).trace
  rw [Matrix.transpose_mul,←Matrix.mul_assoc,Matrix.trace_mul_cycle]
  simp [←Matrix.mul_assoc,orth_trans]

private lemma all_max {n : ℕ} (S : Sq n) (V : Orth n)
    (ho : ∀ i j : Fin n,i≠j → inner ℝ (col (S*(V:Sq n)) i) (col (S*(V:Sq n)) j)=0) :
    IsGreatest (Set.range (fun Q : Orth n => score S Q)) (∑ j,‖col (S*(V:Sq n)) j‖) := by
  classical
  let b (j : Fin n) := col (S*(V:Sq n)) j
  let f (j : Fin n) := (‖b j‖⁻¹:ℝ) • b j
  let s : Set (Fin n) := {j | b j≠0}
  have horth : Orthonormal ℝ (s.domRestrict f) := by
    constructor
    · intro j
      change ‖(‖b j‖⁻¹:ℝ) • b j‖=1
      rw [norm_smul_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr j.property)]
    · intro i j hij
      change inner ℝ ((‖b i‖⁻¹:ℝ) • b i) ((‖b j‖⁻¹:ℝ) • b j)=0
      rw [real_inner_smul_left,real_inner_smul_right,ho i j (fun h => hij (Subtype.ext h))]
      ring
  obtain ⟨u,hu⟩ := horth.exists_orthonormalBasis_extension_of_card_eq (by simp)
  let W : Orth n := ⟨(EuclideanSpace.basisFun (Fin n) ℝ).toBasis.toMatrix u.toBasis,
    (EuclideanSpace.basisFun (Fin n) ℝ).toMatrix_orthonormalBasis_mem_unitary u⟩
  have hw (j : Fin n) : col (W:Sq n) j=u j := by ext i; rfl
  constructor
  · let Q := W*star V
    refine ⟨Q,?_⟩
    change score S Q = _
    rw [expansion S Q V]
    have hQV : (Q:Sq n)*(V:Sq n)=(W:Sq n) := by change (W:Sq n)*(V:Sq n)ᵀ*V=_;rw [Matrix.mul_assoc,trans_orth,Matrix.mul_one]
    rw [hQV]
    apply Finset.sum_congr rfl
    intro j _
    rw [hw]
    change inner ℝ (u j) (b j)=‖b j‖
    by_cases hj : b j=0
    · simp [hj]
    · rw [hu j hj]
      change inner ℝ ((‖b j‖⁻¹:ℝ) • b j) (b j)=‖b j‖
      rw [real_inner_smul_left,real_inner_self_eq_norm_sq]
      field_simp
  · rintro _ ⟨Q,rfl⟩
    change score S Q ≤ _
    rw [expansion S Q V]
    apply Finset.sum_le_sum
    intro j _
    calc
      _ ≤ ‖col ((Q:Sq n)*(V:Sq n)) j‖ * ‖col (S*(V:Sq n)) j‖ := real_inner_le_norm _ _
      _ = _ := by rw [show ‖col ((Q:Sq n)*(V:Sq n)) j‖=1 from col_unit (Q*V) j,one_mul]

private lemma procrustes {n : ℕ} (S : Sq n) : IsGreatest (Set.range (fun Q : Orth n => score S Q)) (nuclear S) := by
  let H := Matrix.isHermitian_conjTranspose_mul_self S
  let V : Orth n := H.eigenvectorUnitary
  have hg : (S*(V:Sq n))ᵀ*(S*(V:Sq n))=Matrix.diagonal H.eigenvalues := by
    have hg' : (S*(V:Sq n))ᴴ*(S*(V:Sq n))=Matrix.diagonal (RCLike.ofReal ∘ H.eigenvalues) := by
      simpa only [V,Matrix.conjTranspose_mul,Matrix.star_eq_conjTranspose,Matrix.mul_assoc,Unitary.conjStarAlgAut_star_apply] using H.conjStarAlgAut_star_eigenvectorUnitary
    rw [←Matrix.conjTranspose_eq_transpose_of_trivial]
    simpa only [Function.comp_def,RCLike.ofReal_real_eq_id,id_eq] using hg'
  have h := all_max S V (fun i j hij => by rw [col_inner,hg,Matrix.diagonal_apply_ne _ hij])
  have hh (j : Fin n) : ‖col (S*(V:Sq n)) j‖=Real.sqrt (H.eigenvalues j) := by
    have hi := col_inner (S*(V:Sq n)) (S*(V:Sq n)) j j
    rw [hg,Matrix.diagonal_apply_eq,real_inner_self_eq_norm_sq] at hi
    rw [←hi,Real.sqrt_sq (norm_nonneg _)]
  simpa only [hh,nuclear,H] using h

end OMA.S_mo_228115
namespace OMA.S_mo_228115
open Matrix Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
private lemma score_eq (S Q : Sq n) : score S Q= ∑ i,∑ j,S i j*Q i j := by
  unfold score Matrix.trace
  simp only [Matrix.diag_apply,Matrix.mul_apply,Matrix.transpose_apply]
  rw [Finset.sum_comm]
  simp [mul_comm]

private lemma orth_energy (Q : Orth n) : (∑ i,∑ j,((Q:Sq n) i j)^2)=(n:ℝ) := by
  simp only [sq,←score_eq,score,trans_orth,Matrix.trace_one,Fintype.card_fin]

omit [DecidableEq ι] in
private lemma score_sum (A : Blocks ι n) (p : Equiv.Perm ι) (Q : Orth n) :
    score (blockSum A p) Q = ∑ a,∑ i,∑ j,A (a,i) (p a,j)*(Q:Sq n) i j := by
  rw [score_eq]
  simp only [blockSum,Matrix.of_apply,Finset.sum_mul]
  calc
    _= ∑ i,∑ a,∑ j,A (a,i) (p a,j)*(Q:Sq n) i j := by
      apply Finset.sum_congr rfl;intro i _;rw [Finset.sum_comm]
    _= _ := Finset.sum_comm

private lemma loss_eq (A : Blocks ι n) (p : Equiv.Perm ι) (Q : Orth n) :
    loss A p Q = sizeSq A + (Fintype.card ι:ℝ)*n - 2*score (blockSum A p) Q := by
  have hs (a b : ι) :
      (∑ i,∑ j,(if p a=b then (Q:Sq n) i j else 0)^2) = if p a=b then (n:ℝ) else 0 := by
    by_cases h : p a=b <;> simp [h,orth_energy]
  have hm (a b : ι) :
      (∑ i,∑ j,A (a,i) (b,j)*(if p a=b then (Q:Sq n) i j else 0)) =
      if p a=b then (∑ i,∑ j,A (a,i) (b,j)*(Q:Sq n) i j) else 0 := by
    by_cases h : p a=b <;> simp [h]
  unfold loss sizeSq
  simp only [show ∀ x y : ℝ,(x-y)^2=x^2+y^2-2*(x*y) by intros;ring,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,hs,hm,Finset.sum_ite_eq,
    Finset.mem_univ,if_true,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,score_sum]

private lemma optimum (A : Blocks ι n) (p : Equiv.Perm ι) (Q : Orth n) :
    (∀ r U,loss A p Q ≤ loss A r U) ↔
    (∀ r,nuclear (blockSum A r)≤nuclear (blockSum A p)) ∧ score (blockSum A p) Q=nuclear (blockSum A p) := by
  have hq p (W : Orth n) : score (blockSum A p) W≤nuclear (blockSum A p) :=
    (procrustes _).2 ⟨W,rfl⟩
  constructor
  · intro h
    obtain ⟨P,hP⟩ := (procrustes (blockSum A p)).1
    change score (blockSum A p) P=nuclear (blockSum A p) at hP
    have he := h p P
    rw [loss_eq,loss_eq,hP] at he
    have hx : score (blockSum A p) Q=nuclear (blockSum A p) := by linarith [hq p Q]
    refine ⟨?_,hx⟩
    intro r
    obtain ⟨W,hW⟩ := (procrustes (blockSum A r)).1
    change score (blockSum A r) W=nuclear (blockSum A r) at hW
    have h' := h r W
    rw [loss_eq,loss_eq,hW,hx] at h';linarith
  · rintro ⟨hr,hx⟩ r U
    rw [loss_eq,loss_eq,hx]
    linarith [hr r,hq r U]

private lemma attained (A : Blocks ι n) : ∃ (p : Equiv.Perm ι) (Q : Orth n),∀ r U,loss A p Q≤loss A r U := by
  classical
  obtain ⟨p,_,hp⟩ := (Finset.univ : Finset (Equiv.Perm ι)).exists_max_image (fun r => nuclear (blockSum A r)) ⟨1,mem_univ _⟩
  obtain ⟨Q,hQ⟩ := (procrustes (blockSum A p)).1
  exact ⟨p,Q,(optimum A p Q).2 ⟨fun r => hp r (mem_univ _),hQ⟩⟩

end OMA.S_mo_228115
namespace OMA.S_mo_228115
open Matrix Finset
private lemma one_column {n : ℕ} (S : Sq (n+1)) (h : ∀ i j,j≠0 → S i j=0) :
    (nuclear S)^2=∑ i,(S i 0)^2 := by
  have hc (j : Fin (n+1)) (hj : j≠0) : col S j=0 := by ext i;exact h i j hj
  have hx := all_max S 1 (by
    intro i j hij
    change inner ℝ (col (S*1) i) (col (S*1) j)=0
    rw [Matrix.mul_one]
    by_cases hi : i=0
    · have hj : j≠0 := fun he => hij (hi.trans he.symm)
      rw [hc j hj,inner_zero_right]
    · rw [hc i hi,inner_zero_left])
  have he := (procrustes S).unique hx
  change nuclear S=∑ j,‖col (S*1) j‖ at he
  rw [Matrix.mul_one,Finset.sum_eq_single 0 (fun j _ hj => by rw [hc j hj,norm_zero]) (by simp)] at he
  rw [he,←real_inner_self_eq_norm_sq,col_inner,Matrix.mul_apply]
  simp [Matrix.transpose_apply,sq]

private def eps {v : ℕ} (p : Equiv.Perm (Fin v × Bool)) (i : Fin v) : ℝ :=
  if (p (i,false)).1=i then (if (p (i,false)).2 then -1 else 1) else 0

private lemma eps_cases {v : ℕ} (p : Equiv.Perm (Fin v × Bool)) (i : Fin v) :
    eps p i=(-1:ℝ) ∨ eps p i=0 ∨ eps p i=1 := by unfold eps;split_ifs <;> simp

private lemma cut_block {v e : ℕ} (s t : Fin e → Fin v) (p : Equiv.Perm (Fin v × Bool))
    (i j : Fin (e+1)) : blockSum (cutInput s t) p i j =
      if j=0 then ∑ a,eps p a * incidence s t a i else 0 := by
  simp only [blockSum,Matrix.of_apply,cutInput,Fintype.sum_prod_type]
  by_cases hj : j=0
  · subst j
    rw [if_pos rfl]
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : (p (a,false)).1=a
    · simp only [Fintype.sum_bool,eps,Bool.true_eq_false,false_and,and_true,true_and,
        if_false,if_pos h,if_pos h.symm,zero_add,eq_self]
    · simp only [Fintype.sum_bool,eps,Bool.true_eq_false,false_and,and_true,true_and,
        if_false,if_neg h,if_neg (Ne.symm h),add_zero,zero_mul,eq_self]
  · simp [hj]

private lemma cut_score {v e : ℕ} (s t : Fin e → Fin v) (p : Equiv.Perm (Fin v × Bool)) :
    (nuclear (blockSum (cutInput s t) p))^2 = ∑ a,(eps p (s a)-eps p (t a))^2 := by
  rw [one_column _ (fun i j hj => by rw [cut_block,if_neg hj]),Fin.sum_univ_succ]
  simp only [cut_block,incidence,Fin.cases_zero,Fin.cases_succ,if_true,mul_zero,Finset.sum_const_zero,zero_pow (by decide : 2≠0),zero_add]
  apply Finset.sum_congr rfl
  intro a _
  simp [mul_sub,Finset.sum_sub_distrib,mul_ite]

private def swapAt {v : ℕ} (b : Fin v → Bool) : Equiv.Perm (Fin v × Bool) where
  toFun := fun x => (x.1, if b x.1 then !x.2 else x.2)
  invFun := fun x => (x.1, if b x.1 then !x.2 else x.2)
  left_inv := by rintro ⟨i,x⟩;cases h:b i <;> simp [h]
  right_inv := by rintro ⟨i,x⟩;cases h:b i <;> simp [h]

private lemma swap_score {v e : ℕ} (s t : Fin e → Fin v) (b : Fin v → Bool) :
    (nuclear (blockSum (cutInput s t) (swapAt b)))^2 = 4*(cut s t b:ℝ) := by
  rw [cut_score,cut,Nat.cast_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  cases h:b (s a) <;> cases h':b (t a) <;> norm_num [eps,swapAt,h,h']

private lemma cut_reduction {v e : ℕ} (s t : Fin e → Fin v) (k : ℕ) :
    (∃ p : Equiv.Perm (Fin v × Bool),4*(k:ℝ)≤(nuclear (blockSum (cutInput s t) p))^2) ↔
      ∃ b : Fin v → Bool,k≤cut s t b := by
  classical
  constructor
  · rintro ⟨p,h⟩
    let b0 (i : Fin v) := decide (eps p i=1)
    let b1 (i : Fin v) := decide (eps p i≠-1)
    have he (a : Fin e) : (eps p (s a)-eps p (t a))^2 ≤
      2*(if b0 (s a)≠b0 (t a) then (1:ℝ) else 0) + 2*(if b1 (s a)≠b1 (t a) then (1:ℝ) else 0) := by
      rcases eps_cases p (s a) with hx|hx|hx <;> rcases eps_cases p (t a) with hy|hy|hy <;>
        norm_num [b0,b1,hx,hy]
    have he' := Finset.sum_le_sum (s:=Finset.univ) (fun a _ => he a)
    rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum] at he'
    have as_cut (b : Fin v → Bool) : (∑ a,if b (s a)≠b (t a) then (1:ℝ) else 0)=(cut s t b:ℝ) := by
      unfold cut;push_cast;apply Finset.sum_congr rfl;intro a _;split_ifs <;> norm_num
    rw [as_cut,as_cut] at he'
    rw [cut_score] at h
    by_contra! hn
    have h0 : (cut s t b0:ℝ)<k := by exact_mod_cast hn b0
    have h1 : (cut s t b1:ℝ)<k := by exact_mod_cast hn b1
    linarith
  · rintro ⟨b,hb⟩
    refine ⟨swapAt b,?_⟩
    rw [swap_score]
    gcongr

end OMA.S_mo_228115
namespace OMA.S_mo_228115
open Matrix Finset
private lemma ternary {v e : ℕ} (s t : Fin e → Fin v) (i j : (Fin v × Bool) × Fin (e+1)) :
    cutInput s t i j= -1 ∨ cutInput s t i j=0 ∨ cutInput s t i j=1 := by
  have hc (a : Fin v) (l : Fin (e+1)) : incidence s t a l= -1 ∨ incidence s t a l=0 ∨ incidence s t a l=1 := by
    refine Fin.cases ?_ (fun q => ?_) l
    · simp [incidence]
    · by_cases h:s q=a <;> by_cases h':t q=a <;> norm_num [incidence,h,h']
  rcases hc i.1.1 i.2 with h|h|h <;>
    simp only [cutInput,Matrix.of_apply,h] <;> split_ifs <;> norm_num
end OMA.S_mo_228115

theorem OMA.solution : type_of% @OMA.S_mo_228115.main := by
  constructor
  · intro ι _ _ n A
    refine ⟨OMA.S_mo_228115.attained A,?_,OMA.S_mo_228115.optimum A⟩
    intro p
    obtain ⟨Q,hQ⟩ := (OMA.S_mo_228115.procrustes (OMA.S_mo_228115.blockSum A p)).1
    change OMA.S_mo_228115.score (OMA.S_mo_228115.blockSum A p) Q=_ at hQ
    refine ⟨⟨Q,?_⟩,?_⟩
    · change OMA.S_mo_228115.loss A p Q=_
      rw [OMA.S_mo_228115.loss_eq,hQ]
    · rintro _ ⟨U,rfl⟩
      change _≤OMA.S_mo_228115.loss A p U
      rw [OMA.S_mo_228115.loss_eq]
      have h := (OMA.S_mo_228115.procrustes (OMA.S_mo_228115.blockSum A p)).2 ⟨U,rfl⟩
      linarith
  · intro v e s t
    exact ⟨OMA.S_mo_228115.ternary s t,OMA.S_mo_228115.cut_reduction s t⟩
