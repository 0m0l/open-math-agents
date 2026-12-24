import OMAStatements.S_mo_91249

open OMA.S_mo_91249 Matrix Function Finset
namespace SpectralSpaces

private abbrev V (n:ℕ) := Fin n→ℝ
variable {n:ℕ} {lam:V n}
private def F (A:Mat n) : ℝ := ∑ i,∑ j,(A i j)^2
private def cross (A B:Mat n) : ℝ := ∑ i,∑ j,A i j*B i j
private theorem Fnn (A:Mat n) : 0≤F A :=
  sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _))
private theorem Fpos {A:Mat n} (h:A≠0) : 0<F A := by
  apply lt_of_le_of_ne (Fnn A)
  intro hf
  apply h
  ext i j
  have E := (sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg
    (fun j (_:j∈(univ:Finset (Fin n))) => sq_nonneg (A i j)))).mp hf.symm i (mem_univ _)
  have L := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (A i j))).mp E j (mem_univ _)
  exact sq_eq_zero_iff.mp L
private theorem Ft (A:Mat n) : F A.transpose=F A := sum_comm
private theorem Ftrace (A:Mat n) : F A=(A*A.transpose).trace := by
  simp [F,trace,mul_apply,pow_two]
private theorem Fmul (A U:Mat n) (h:U*U.transpose=1) : F (A*U)=F A := by
  rw [Ftrace,Ftrace,transpose_mul,mul_assoc,← mul_assoc U,h,one_mul]
private theorem Fconj (A U:Mat n) (h:U.transpose*U=1) : F (U*A*U.transpose)=F A := by
  have h' : U.transpose*U.transpose.transpose=1 := by simpa using h
  rw [Fmul _ _ h',← Ft (U*A),transpose_mul,Fmul _ _ h',Ft]
private theorem Fs (s:ℝ) (A:Mat n) : F (s • A)=s^2*F A := by
  simp [F,mul_pow,mul_sum]
private theorem Fline (A B:Mat n) (t:ℝ) : F (A+t • B)=F A+2*t*cross A B+t^2*F B := by
  have H (a b:ℝ) : (a+t*b)^2=a^2+2*t*(a*b)+t^2*b^2 := by ring
  simp [F,cross,H,sum_add_distrib,mul_sum]
private theorem eigen_in_list (U:Mat n) (h:U.transpose*U=1) (h':U*U.transpose=1)
    (s e:ℝ) (v:V n) (hv:v≠0) (he:(s • (U*diagonal lam*U.transpose)).mulVec v=e • v) :
    ∃ j,e=s*lam j := by
  let w := U.transpose.mulVec v
  have hw : w≠0 := by
    intro hz
    have H := congrArg U.mulVec hz
    apply hv
    simpa [w,mulVec_mulVec,h'] using H
  obtain ⟨j,hj⟩ : ∃ j,w j≠0 := by contrapose! hw; exact funext hw
  have E := congrArg U.transpose.mulVec he
  simp only [smul_mulVec,mulVec_smul,mulVec_mulVec,
    ← mul_assoc,h,one_mul] at E
  have E' := congrFun E j
  change s*((diagonal lam*U.transpose).mulVec v j)=e*w j at E'
  rw [← mulVec_mulVec,mulVec_diagonal] at E'
  change s*(lam j*w j)=e*w j at E'
  exact ⟨j,mul_right_cancel₀ hj (by simpa [mul_assoc] using E'.symm)⟩
private theorem boundEigen {X:Mat n} (h:orbit lam X) {v:V n} (hv:v≠0) {e:ℝ} (he:e≠0)
    (hx:X.mulVec v=e • v) :
    F X≤(∑ k,(e/lam k)^2)*F (diagonal lam) := by
  obtain ⟨s,U,hU,hU',rfl⟩ := h
  obtain ⟨j,hj⟩ := eigen_in_list U hU hU' s e v hv hx
  have hn : lam j≠0 := fun h => he (by simp [hj,h])
  have hs : s=e/lam j := (eq_div_iff hn).mpr hj.symm
  rw [Fs,Fconj _ _ hU,hs]
  exact mul_le_mul_of_nonneg_right (single_le_sum (fun k _ => sq_nonneg (e/lam k)) (mem_univ j)) (Fnn _)

private theorem test_vector {W:Submodule ℝ (Mat n)} (hW:∀ X∈W,orbit lam X) {A:Mat n} (hA:A∈W)
    {v:V n} (hv:v≠0) {e:ℝ} (he:e≠0) (hAv:A.mulVec v=e • v) :
    Injective (fun B:W => B.val.mulVec v) := by
  intro B C hBC
  let Z := B.val-C.val
  have hz : Z.mulVec v=0 := by simp [Z,sub_mulVec,show B.val.mulVec v=C.val.mulVec v from hBC]
  let L := (∑ k,(e/lam k)^2)*F (diagonal lam)
  have H (t:ℝ) : F A+2*t*cross A Z+t^2*F Z ≤ L := by
    rw [← Fline]
    apply boundEigen (hW _ (W.add_mem hA (W.smul_mem t (W.sub_mem B.property C.property)))) hv he
    change (A+t • Z).mulVec v=e • v
    simp [add_mulVec,smul_mulVec,hz,hAv]
  by_contra hn
  have p := Fpos (show Z≠0 from fun z => hn (Subtype.ext (sub_eq_zero.mp z)))
  let t := max 1 ((L+1)/F Z)
  have h1 : 1≤t := le_max_left ..
  have h2 : L+1≤t*F Z := (div_le_iff₀ p).mp (le_max_right ..)
  have h3 := mul_le_mul_of_nonneg_right (show t≤t^2 by nlinarith) p.le
  nlinarith [H t,H (-t),Fnn A]

private def sqn (v:V n) := v ⬝ᵥ v
private theorem sqline (u v:V n) (t:ℝ) :
    sqn (u+t • v)=sqn u+2*t*(u ⬝ᵥ v)+t^2*sqn v := by
  simp only [sqn,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  rw [dotProduct_comm v u]; ring
private theorem sqscale (u:V n) (r:ℝ) : sqn (r • u)=r^2*sqn u := by
  simp [sqn,smul_dotProduct,dotProduct_smul,smul_eq_mul,pow_two,mul_assoc]
private theorem sqorth (U:Mat n) (h:U.transpose*U=1) (v:V n) : sqn (U.mulVec v)=sqn v := by
  have E := dotProduct_transpose_mulVec U v (U.mulVec v)
  rw [mulVec_mulVec,h,one_mulVec] at E
  exact E.symm
private theorem estimate {X:Mat n} (h:orbit lam X) {i:Fin n} (hi:∀ j,|lam j|≤|lam i|) (v:V n) :
    sqn (X.mulVec v)*F (diagonal lam)≤(lam i)^2*sqn v*F X := by
  obtain ⟨s,U,h1,h2,rfl⟩ := h
  let w := U.transpose.mulVec v
  have bound : sqn ((diagonal lam).mulVec w)≤(lam i)^2*sqn w := by
    unfold sqn dotProduct
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    rw [mulVec_diagonal]
    have H := mul_le_mul_of_nonneg_right ((sq_le_sq).mpr (hi j)) (sq_nonneg (w j))
    nlinarith only [H]
  have hw : sqn w=sqn v := sqorth U.transpose (by simpa using h2) v
  rw [hw] at bound
  rw [Fs,Fconj _ _ h1,smul_mulVec,← mulVec_mulVec,← mulVec_mulVec,
    sqscale,sqorth _ h1]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bound (sq_nonneg s))
    (Fnn (diagonal lam))).trans_eq (by ring)
private theorem noLinear (a b:ℝ) (h:∀ t:ℝ,0≤a*t+b*t^2) : a=0 := by
  have mini : IsLocalMin (fun t:ℝ => a*t+b*t^2) 0 :=
    Filter.Eventually.of_forall (fun t => by simpa using h t)
  have he := ((hasDerivAt_id (0:ℝ)).const_mul a).add (((hasDerivAt_id (0:ℝ)).pow 2).const_mul b)
  simp [Function.id_def] at he
  exact mini.hasDerivAt_eq_zero he
private theorem compression {W:Submodule ℝ (Mat n)} (hW:∀ X∈W,orbit lam X)
    (diag_in:diagonal lam∈W) {i:Fin n} (hi:∀ j,|lam j|≤|lam i|) (hne:lam i≠0)
    {B:Mat n} (hB:B∈W) (v:V n) (hv:(diagonal lam).mulVec v=lam i • v) :
    (v ⬝ᵥ B.mulVec v)*F (diagonal lam)=lam i*sqn v*cross (diagonal lam) B := by
  let D := diagonal lam
  let l := lam i
  have H (t:ℝ) := estimate (hW (D+t • B) (W.add_mem diag_in (W.smul_mem t hB))) hi v
  have lin := noLinear (2*l^2*sqn v*cross D B-2*l*(v ⬝ᵥ B.mulVec v)*F D)
    (l^2*sqn v*F B-sqn (B.mulVec v)*F D) (fun t => by
      have hh := H t
      rw [Fline,add_mulVec,smul_mulVec,show D.mulVec v=l • v from hv,
        sqline,sqscale,smul_dotProduct,smul_eq_mul] at hh
      change _ ≤ l^2*sqn v*(F D+2*t*cross D B+t^2*F B) at hh
      change _*t+_*t^2≥0
      nlinarith only [hh])
  apply mul_left_cancel₀ (show (2:ℝ)*l≠0 from mul_ne_zero (by norm_num) hne)
  change 2*l*((v ⬝ᵥ B.mulVec v)*F D)=2*l*(l*sqn v*cross D B)
  linarith only [lin]

private def unitv (i:Fin n) : V n := Pi.single i 1
private theorem eval_unit (B:Mat n) (i j:Fin n) : (unitv j) ⬝ᵥ B.mulVec (unitv i)=B j i := by
  simp [unitv,mulVec_single_one,single_one_dotProduct]
private theorem pair_unit (i j:Fin n) : unitv i ⬝ᵥ unitv j=if i=j then 1 else 0 := by
  simp [unitv,single_one_dotProduct,Pi.single_apply,eq_comm]
private theorem diag_unit (i:Fin n) : (diagonal lam).mulVec (unitv i)=lam i • unitv i := by
  funext j
  by_cases h:i=j <;> simp [mulVec_diagonal,unitv,Pi.single_apply,h]
private theorem symmetric {X:Mat n} (h:orbit lam X) : X.transpose=X := by
  obtain ⟨r,U,_,_,rfl⟩ := h
  simp [transpose_mul,mul_assoc]
private theorem offdiag {W:Submodule ℝ (Mat n)} (hW:∀ X∈W,orbit lam X) (diag_in:diagonal lam∈W)
    {i j:Fin n} (hi:∀ k,|lam k|≤|lam i|) (hne:lam i≠0) (hij:j≠i) (hj:lam j=lam i)
    {B:Mat n} (hB:B∈W) : B j i=0 := by
  have hdj : (diagonal lam).mulVec (unitv j)=lam i • unitv j := hj ▸ diag_unit j
  have hdi := diag_unit (lam:=lam) i
  have C := compression hW diag_in hi hne hB
  have Ei := C _ hdi
  have Ej := C _ hdj
  have E := C (unitv i+unitv j) (by rw [mulVec_add,hdi,hdj,smul_add])
  have sym : B i j=B j i := congrFun (congrFun (symmetric (hW _ hB)) j) i
  simp only [sqn,mulVec_add,add_dotProduct,dotProduct_add,eval_unit,pair_unit,
    if_pos rfl,if_neg hij,if_neg (Ne.symm hij),sym] at Ei Ej E
  have hp := Fpos (show diagonal lam≠0 from fun h => hne (by simpa using congrFun (congrFun h i) i))
  have hz : (B j i)*F (diagonal lam)=0 := by linarith only [Ei,Ej,E]
  exact (mul_eq_zero.mp hz).resolve_right hp.ne'

private theorem diag_bound {W:Submodule ℝ (Mat n)} (hW:∀ X∈W,orbit lam X) (diag_in:diagonal lam∈W)
    (i:Fin n) (hne:lam i≠0) (hi:∀ k,|lam k|≤|lam i|) :
    Module.finrank ℝ W + (Finset.univ.filter (fun j => lam j=lam i)).card ≤ n+1 := by
  classical
  let S := Finset.univ.filter (fun j => ¬lam j=lam i)
  let T : W→ₗ[ℝ] ℝ × (S→ℝ) := {
    toFun := fun B => (B.val i i,fun j => B.val j.val i)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have inj := test_vector hW diag_in (v:=unitv i) (show unitv i≠0 from fun h =>
    (one_ne_zero : (1:ℝ)≠0) (by simpa [unitv] using congrFun h i)) hne (diag_unit i)
  have ht : Injective T := by
    intro B C h
    apply inj
    funext j
    change (B.val.mulVec (unitv i)) j=(C.val.mulVec (unitv i)) j
    simp only [unitv,mulVec_single_one,col_apply]
    by_cases hj:j=i
    · subst j; exact congrArg Prod.fst h
    by_cases he:lam j=lam i
    · rw [offdiag hW diag_in hi hne hj he B.property,offdiag hW diag_in hi hne hj he C.property]
    · exact congrFun (congrArg Prod.snd h) ⟨j,Finset.mem_filter.mpr ⟨mem_univ _,he⟩⟩
  have H := LinearMap.finrank_le_finrank_of_injective ht
  simp only [Module.finrank_prod,Module.finrank_self,Module.finrank_pi,Fintype.card_coe] at H
  have C := card_filter_add_card_filter_not (s:=(univ:Finset (Fin n))) (fun j => lam j=lam i)
  simp only [card_univ,Fintype.card_fin] at C
  have E : (Finset.univ.filter (fun j => lam j=lam i)).card + S.card=n := C
  omega

private def conjL (U:Mat n) : Mat n→ₗ[ℝ]Mat n where
  toFun X := U*X*U.transpose
  map_add' X Y := by simp [mul_add,add_mul]
  map_smul' s X := by simp [mul_smul,smul_mul]
private theorem conj_comp (U V X:Mat n) : conjL U (conjL V X)=conjL (U*V) X := by
  simp [conjL,transpose_mul,mul_assoc]
private theorem conj_one (X:Mat n) : conjL 1 X=X := by simp [conjL]
private def rotate (U:Mat n) (h1:U.transpose*U=1) (h2:U*U.transpose=1) : Mat n ≃ₗ[ℝ] Mat n where
  toLinearMap := conjL U.transpose
  invFun := conjL U
  left_inv X := by change conjL U (conjL U.transpose X)=X; rw [conj_comp,h2,conj_one]
  right_inv X := by change conjL U.transpose (conjL U X)=X; rw [conj_comp,h1,conj_one]
private theorem rotate_orbit {X:Mat n} (U:Mat n) (h1:U.transpose*U=1) (h2:U*U.transpose=1)
    (hx:orbit lam X) : orbit lam (rotate U h1 h2 X) := by
  obtain ⟨r,V,hV,hV',rfl⟩ := hx
  refine ⟨r,U.transpose*V,?_,?_,?_⟩
  · rw [transpose_mul,transpose_transpose,mul_assoc,← mul_assoc U,h2,one_mul,hV]
  · rw [transpose_mul,transpose_transpose,mul_assoc,← mul_assoc V,hV',one_mul,h1]
  · change conjL U.transpose (r • conjL V (diagonal lam))=r • _
    rw [map_smul,conj_comp]; rfl

end SpectralSpaces
open SpectralSpaces

theorem OMA.solution : type_of% @OMA.S_mo_91249.main := by
  classical
  intro n lam W hW
  constructor
  · intro A hA v e hv he hAv
    exact test_vector hW hA hv he hAv
  intro i hne hi
  by_cases hz:W=⊥
  · rw [hz]; simp only [finrank_bot,zero_add]
    have H := card_filter_le (s:=(univ:Finset (Fin n))) (fun j => lam j=lam i)
    simp only [card_univ,Fintype.card_fin] at H
    exact H.trans (Nat.le_succ n)
  obtain ⟨X,hX,hX'⟩ : ∃ X∈W,X≠0 := by
    by_contra! h
    exact hz (W.eq_bot_iff.mpr h)
  obtain ⟨r,U,h1,h2,hr⟩ := hW X hX
  have hn : r≠0 := fun h => hX' (by simp [hr,h])
  let e := rotate U h1 h2
  let Z := W.map e.toLinearMap
  have hz : ∀ X∈Z,orbit lam X := by
    rintro _ ⟨Y,hY,rfl⟩
    exact rotate_orbit U h1 h2 (hW Y hY)
  have hd : diagonal lam∈Z := by
    refine ⟨r⁻¹ • X,W.smul_mem _ hX,?_⟩
    rw [hr,inv_smul_smul₀ hn]
    change conjL U.transpose (conjL U (diagonal lam))=diagonal lam
    rw [conj_comp,h1,conj_one]
  have H := diag_bound hz hd i hne hi
  rwa [show Module.finrank ℝ Z=Module.finrank ℝ W from e.finrank_map_eq W] at H
