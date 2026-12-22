import OMAStatements.S_mo_66524

namespace OMA.S_mo_66524
open Matrix Polynomial Finset

private def scalarQ (d : ℝ) : QuadraticForm ℝ ℝ := d • QuadraticMap.sq

private lemma scalarQ_apply (d x : ℝ) : scalarQ d x = d * x ^ 2 := by
  simp [scalarQ,QuadraticMap.sq,pow_two]

private lemma sig_prod_scalar {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (Q : QuadraticForm ℝ E) (d : ℝ) :
    sigNeg (Q.prod (scalarQ d)) = sigNeg Q + (if d < 0 then 1 else 0) ∧
    sigPos (Q.prod (scalarQ d)) = sigPos Q + (if 0 < d then 1 else 0) := by
  classical
  obtain ⟨w, ⟨e⟩⟩ := Q.equivalent_weightedSumSquares
  let I := Fin (Module.finrank ℝ E)
  let z : I ⊕ Unit → ℝ := Sum.elim w (fun _ => d)
  let f : (E × ℝ) ≃ₗ[ℝ] (I ⊕ Unit → ℝ) :=
    (e.toLinearEquiv.prodCongr (LinearEquiv.funUnique Unit ℝ ℝ).symm).trans
      (LinearEquiv.sumPiEquivProdPi ℝ I Unit (fun _ => ℝ)).symm
  have eqv : (Q.prod (scalarQ d)).Equivalent (QuadraticMap.weightedSumSquares ℝ z) := by
    refine ⟨⟨f, ?_⟩⟩
    rintro ⟨x,t⟩
    simp only [QuadraticMap.weightedSumSquares_apply,Fintype.sum_sum_type,smul_eq_mul]
    change (∑ j, w j * (e x j * e x j)) + (∑ _ : Unit, d * (t * t)) = _
    rw [show (∑ j, w j * (e x j * e x j)) = Q x from by simpa only [QuadraticMap.weightedSumSquares_apply,smul_eq_mul] using e.map_app x]
    simp [scalarQ_apply,pow_two]
  have count (p : ℝ → Prop) [DecidablePred p] :
      {i | p (z i)}.ncard = {i | p (w i)}.ncard + if p d then 1 else 0 := by
    have hf : {i | p (z i)} = (Sum.inl '' {i | p (w i)}) ∪
        (Sum.inr '' {i : Unit | p d}) := by
      ext i
      cases i <;> simp [z]
    have hd : Disjoint (Sum.inl '' {i | p (w i)}) (Sum.inr '' {i : Unit | p d}) :=
      Set.disjoint_left.mpr (by rintro _ ⟨i,_,rfl⟩ ⟨j,_,hj⟩; cases hj)
    rw [hf,Set.ncard_union_eq hd, Set.ncard_image_of_injective _ Sum.inl_injective,
      Set.ncard_image_of_injective _ Sum.inr_injective]
    by_cases h : p d <;> simp [h]
  rw [QuadraticForm.sigNeg_of_equiv_weightedSumSquares eqv,
    QuadraticForm.sigPos_of_equiv_weightedSumSquares eqv,
    QuadraticForm.sigNeg_of_equiv_weightedSumSquares ⟨e⟩,
    QuadraticForm.sigPos_of_equiv_weightedSumSquares ⟨e⟩]
  exact ⟨count (fun t => t < 0), count (fun t => 0 < t)⟩

private lemma sec_update {n : ℕ} (A : Mat n) (c : ℝ) (u : Vec n) :
    (A + update c u).charpoly = secular A c u := by
  classical
  let B := A.charmatrix
  let U : Matrix (Fin n) Unit ℝ[X] := fun i _ => C (u i)
  let V : Matrix Unit (Fin n) ℝ[X] := fun _ j => -C c * C (u j)
  have hM : (A + update c u).charmatrix = B + U*V := by
    apply Matrix.ext
    intro i j
    rw [Matrix.add_apply,Matrix.mul_apply,Fintype.sum_unique]
    simp [B,U,V,Matrix.charmatrix_apply,update,Matrix.vecMulVec_apply]
    ring
  let L := fromBlocks B U (-V) (1 : Matrix Unit Unit ℝ[X])
  let Q := fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ[X]) (-(B.adjugate*U))
    (0 : Matrix Unit (Fin n) ℝ[X]) (B.det • (1 : Matrix Unit Unit ℝ[X]))
  have he : L*Q = fromBlocks B 0 (-V) (B.det • (1: Matrix Unit Unit ℝ[X])+V*B.adjugate*U) := by
    simp [L,Q,fromBlocks_multiply,← Matrix.mul_assoc,mul_adjugate,add_comm]
  have hd := congrArg Matrix.det he
  have hp : (B+U*V).det * B.det = B.det *
      (B.det • (1: Matrix Unit Unit ℝ[X]) + V*B.adjugate*U) () () := by
    simpa [L,Q,det_mul,det_fromBlocks_one₂₂,det_fromBlocks_zero₂₁,det_fromBlocks_zero₁₂,
      det_smul,Matrix.det_unique] using hd
  rw [mul_comm B.det] at hp
  have hn : B.det ≠ 0 := A.charpoly_monic.ne_zero
  have hm := mul_right_cancel₀ hn hp
  rw [Matrix.charpoly,hM,hm]
  rw [Matrix.add_apply,Matrix.smul_apply,Matrix.mul_apply]
  simp only [Matrix.mul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one]
  change B.det + ∑ i, (∑ j, (-C c * C (u j)) * B.adjugate j i) * C (u i) =
    B.det - C c * (∑ j, C (u j) * ∑ i, B.adjugate j i * C (u i))
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

private lemma congr_split {n : ℕ} (M : Mat n) (hM : M.IsSymm) (v : Vec n)
    (hd : v ⬝ᵥ (M *ᵥ v) ≠ 0) :
    let d := v ⬝ᵥ (M *ᵥ v)
    let H := M - update d⁻¹ (M *ᵥ v)
    (H.toQuadraticForm'.prod (scalarQ d)).Equivalent (M.toQuadraticForm'.prod (scalarQ 0)) := by
  let w := M *ᵥ v
  let d := v ⬝ᵥ w
  let l (x : Vec n) := (x ⬝ᵥ w) / d
  have hl : l v = 1 := div_self hd
  have hadd (x y : Vec n) : l (x+y) = l x + l y := by simp [l,add_dotProduct,add_div]
  have hsmul (t : ℝ) (x : Vec n) : l (t • x) = t * l x := by
    simp [l,smul_dotProduct,mul_div_assoc]
  let f (p : Vec n × ℝ) := (p.1 + (p.2 - l p.1) • v, l p.1)
  have inv : Function.Involutive f := by
    rintro ⟨x,t⟩
    change (x + (t-l x) • v + (l x - l (x+(t-l x) • v)) • v, l (x+(t-l x) • v)) = _
    simp only [hadd,hsmul,hl,mul_one]
    congr 1 <;> module
  let L : (Vec n × ℝ) ≃ₗ[ℝ] (Vec n × ℝ) :=
    { toFun := f, invFun := f, left_inv := inv, right_inv := inv
      map_add' := by
        rintro ⟨x,t⟩ ⟨y,s⟩
        apply Prod.ext
        · change x+y+((t+s)-l (x+y)) • v = (x+(t-l x) • v)+(y+(s-l y) • v)
          rw [hadd]
          module
        · exact hadd _ _
      map_smul' := by
        rintro t ⟨x,s⟩
        apply Prod.ext
        · change t • x + (t*s - l (t • x)) • v = t • (x+(s-l x) • v)
          rw [hsmul]
          module
        · exact hsmul _ _ }
  refine ⟨⟨L, ?_⟩⟩
  rintro ⟨x,t⟩
  have hc : v ⬝ᵥ (M *ᵥ x) = x ⬝ᵥ w := by
    simpa only [hM.eq] using M.dotProduct_transpose_mulVec v x
  simp only [QuadraticMap.prod_apply,scalarQ_apply,zero_mul,add_zero]
  simp only [Matrix.toQuadraticForm',LinearMap.BilinMap.toQuadraticMap_apply,Matrix.toLinearMap₂'_apply']
  change (x+(t-l x) • v) ⬝ᵥ (M *ᵥ (x+(t-l x) • v)) =
    x ⬝ᵥ ((M - update d⁻¹ w) *ᵥ x) + d * t^2
  rw [mulVec_add,mulVec_smul,add_dotProduct,smul_dotProduct,dotProduct_add,dotProduct_smul,
    dotProduct_add,dotProduct_smul,hc,sub_mulVec,dotProduct_sub]
  simp only [update,smul_mulVec,vecMulVec_mulVec,dotProduct_smul,smul_eq_mul,
    op_smul_eq_smul]
  rw [dotProduct_comm w x]
  change _ = x ⬝ᵥ (M *ᵥ x) - d⁻¹ * ((x ⬝ᵥ w) * (x ⬝ᵥ w)) + d * t^2
  dsimp only [l]
  change x ⬝ᵥ (M *ᵥ x) + _ * (x ⬝ᵥ w) + _ * ((x ⬝ᵥ w) + _ * d) = _
  field_simp [show d ≠ 0 from hd]
  ring

open Unitary in
private lemma eig_counts {n : ℕ} (A : Mat n) (hA : A.IsHermitian) (t : ℝ) :
    sigNeg (A-t • 1).toQuadraticForm' = below A t ∧
    sigPos (A-t • 1).toQuadraticForm' = above A t := by
  classical
  let U := hA.eigenvectorUnitary
  let W : Mat n := U
  let L : Vec n ≃ₗ[ℝ] Vec n :=
    { W.mulVecLin with
      invFun := (star W).mulVec
      left_inv := fun x => by
        change star (U : Mat n) *ᵥ ((U : Mat n) *ᵥ x) = x
        rw [mulVec_mulVec,Unitary.coe_star_mul_self,one_mulVec]
      right_inv := fun x => by
        change (U : Mat n) *ᵥ (star (U : Mat n) *ᵥ x) = x
        rw [mulVec_mulVec,show (U : Mat n) * star (U : Mat n) = 1 from Unitary.coe_mul_star_self U,one_mulVec] }
  let D := diagonal hA.eigenvalues
  have hs : A = W*D*star W := by simpa [W,U,D,conjStarAlgAut_apply] using hA.spectral_theorem
  have hi : star W * W = 1 := Unitary.coe_star_mul_self U
  have htr : Wᵀ = star W := by ext i j; rfl
  let w (i : Fin n) := hA.eigenvalues i - t
  have he : (QuadraticMap.weightedSumSquares ℝ w).Equivalent (A-t • 1).toQuadraticForm' := by
    refine ⟨⟨L, ?_⟩⟩
    intro x
    simp only [Matrix.toQuadraticForm',LinearMap.BilinMap.toQuadraticMap_apply,
      Matrix.toLinearMap₂'_apply',QuadraticMap.weightedSumSquares_apply,smul_eq_mul]
    change (W *ᵥ x) ⬝ᵥ ((A-t • 1) *ᵥ (W *ᵥ x)) = _
    have hAW : A*W = W*D := by rw [hs,Matrix.mul_assoc _ (star W),hi,mul_one]
    rw [sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,
      mulVec_mulVec x A W,hAW,← mulVec_mulVec]
    have uip (y : Vec n) : (W *ᵥ x) ⬝ᵥ (W *ᵥ y) = x ⬝ᵥ y := by
      rw [dotProduct_mulVec,← mulVec_transpose,htr,mulVec_mulVec,hi,one_mulVec]
    rw [uip,uip]
    simp only [D,w,dotProduct,smul_eq_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.mulVec_diagonal]
    ring
  rw [he.symm.sigNeg_eq,he.symm.sigPos_eq,QuadraticForm.sigNeg_weightedSumSquares,
    QuadraticForm.sigPos_weightedSumSquares]
  simp only [below,above,hA.roots_charpoly_eq_eigenvalues,Multiset.filter_map,
    Multiset.card_map,w,sub_neg,sub_pos,Function.comp_apply,RCLike.ofReal_real_eq_id,id_eq]
  have cnt (p : Fin n → Prop) [DecidablePred p] :
      {i | p i}.ncard = (Multiset.filter p (Finset.univ : Finset (Fin n)).val).card := by
    have hs : {i | p i} = (Finset.univ.filter p : Finset (Fin n)) := by ext; simp
    rw [hs,Set.ncard_coe_finset]
    rfl
  exact ⟨cnt _,cnt _⟩

private lemma update_mul {n : ℕ} (c : ℝ) (u v : Vec n) :
    update c u *ᵥ v = (c * (u ⬝ᵥ v)) • u := by
  simp [update,smul_mulVec,vecMulVec_mulVec,op_smul_eq_smul,smul_smul]

private lemma rank_outer {n : ℕ} (H : Mat n) (hH : H.IsSymm) (hr : H.rank = 1) :
    ∃ c : ℝ, ∃ u : Vec n, c ≠ 0 ∧ u ≠ 0 ∧ H = update c u := by
  classical
  have hh : H.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hH
  let W := hh.eigenvectorUnitary
  let e := hh.eigenvalues
  have hr' : Fintype.card {j // e j ≠ 0} = 1 := hh.rank_eq_card_non_zero_eigs.symm.trans hr
  obtain ⟨j,hj⟩ := Fintype.card_eq_one_iff.mp hr'
  have hrest (i : Fin n) (hi : i ≠ j.1) : e i = 0 := by
    by_contra hn
    exact hi (congrArg Subtype.val (hj ⟨i,hn⟩))
  let u : Vec n := fun i => (W : Mat n) i j.1
  have hs : H = update (e j.1) u := by
    have hd : H = (W:Mat n) * diagonal e * star (W:Mat n) := by
      simpa [W,e,Unitary.conjStarAlgAut_apply] using hh.spectral_theorem
    rw [hd]
    apply Matrix.ext
    intro i k
    rw [Matrix.mul_apply,Finset.sum_eq_single j.1]
    · simp [u,update,Matrix.mul_diagonal,Matrix.vecMulVec_apply,Matrix.star_apply]
      ring
    · intro l _ hl
      rw [Matrix.mul_diagonal,hrest l hl,mul_zero,zero_mul]
    · simp
  refine ⟨e j.1,u,j.2,?_,hs⟩
  rintro hu
  have Hz : H = 0 := by rw [hs,hu]; apply Matrix.ext; intro i j; simp [update]
  simp [Hz] at hr

private lemma forced {n : ℕ} (A : Mat n) (v : Vec n) (hv : v ⬝ᵥ v = 1)
    (c : ℝ) (u : Vec n) (hc : c ≠ 0) (t : ℝ)
    (he : (A + update c u) *ᵥ v = t • v) :
    (t = ray A v ∧ A *ᵥ v = t • v ∧ u ⬝ᵥ v = 0) ∨
    (t ≠ ray A v ∧ update c u = update (t-ray A v)⁻¹ (residual A v t)) := by
  let k := u ⬝ᵥ v
  have hw : residual A v t = (c*k) • u := by
    rw [residual,sub_eq_iff_eq_add,← he,add_mulVec,update_mul,add_comm]
  have hdot : v ⬝ᵥ residual A v t = t - ray A v := by
    rw [residual,dotProduct_sub,dotProduct_smul,hv,smul_eq_mul,mul_one,ray]
  rw [hw,dotProduct_smul,smul_eq_mul,dotProduct_comm v u] at hdot
  by_cases hk : k = 0
  · left
    have ht : t = ray A v := by change c*k*k = t-ray A v at hdot; rw [hk] at hdot; linarith
    refine ⟨ht,?_,hk⟩
    simpa [add_mulVec,update_mul,show u ⬝ᵥ v = 0 from hk] using he
  · right
    have hn : c*k*k ≠ 0 := mul_ne_zero (mul_ne_zero hc hk) hk
    have htr : t-ray A v ≠ 0 := by rwa [← hdot]
    refine ⟨sub_ne_zero.mp htr,?_⟩
    rw [hw]
    apply Matrix.ext
    intro i j
    simp only [update,Matrix.smul_apply,Matrix.vecMulVec_apply,Pi.smul_apply,smul_eq_mul]
    rw [← hdot]
    change c * (u i * u j) = (c*k*k)⁻¹ * _
    field_simp

private lemma forced_eigen {n : ℕ} (A : Mat n) (v : Vec n) (hv : v ⬝ᵥ v = 1)
    (t : ℝ) (ht : t ≠ ray A v) :
    (A + update (t-ray A v)⁻¹ (residual A v t)) *ᵥ v = t • v := by
  have hd : residual A v t ⬝ᵥ v = t-ray A v := by
    rw [dotProduct_comm,residual,dotProduct_sub,dotProduct_smul,hv,smul_eq_mul,mul_one,ray]
  rw [add_mulVec,update_mul,hd,inv_mul_cancel₀ (sub_ne_zero.mpr ht),one_smul,residual]
  abel

private lemma rank_update {n : ℕ} (c : ℝ) (u : Vec n) (hc : c ≠ 0) (hu : u ≠ 0) :
    (update c u).rank = 1 := by
  classical
  rw [update,rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hc)]
  apply le_antisymm (rank_vecMulVec_le _ _)
  obtain ⟨i,hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra! h
    exact hu (funext h)
  let r : Unit → Fin n := fun _ => i
  have h := (vecMulVec u u).rank_submatrix_le r r
  have hd : ((vecMulVec u u).submatrix r r).det ≠ 0 := by
    simpa [Matrix.det_unique,r,vecMulVec_apply] using mul_ne_zero hi hi
  simpa [rank_of_det_ne_zero hd] using h

private lemma forced_rank {n : ℕ} (A : Mat n) (v : Vec n) (hv : v ⬝ᵥ v = 1)
    (t : ℝ) (ht : t ≠ ray A v) :
    (update (t-ray A v)⁻¹ (residual A v t)).rank = 1 := by
  apply rank_update _ _ (inv_ne_zero (sub_ne_zero.mpr ht))
  intro h
  have hw : v ⬝ᵥ residual A v t = t-ray A v := by
    rw [residual,dotProduct_sub,dotProduct_smul,hv,smul_eq_mul,mul_one,ray]
  exact ht (sub_eq_zero.mp (by simpa [h] using hw.symm))

private lemma update_symm {n : ℕ} (c : ℝ) (u : Vec n) : (update c u).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  simp [update,vecMulVec_apply,mul_comm]

private lemma inertia {n : ℕ} (A : Mat n) (hA : A.IsSymm) (v : Vec n)
    (hv : v ⬝ᵥ v = 1) (t : ℝ) (ht : t ≠ ray A v) :
    let B := A + update (t-ray A v)⁻¹ (residual A v t)
    below A t = below B t + (if ray A v < t then 1 else 0) ∧
    above A t = above B t + (if t < ray A v then 1 else 0) := by
  let M := A - t • 1
  let B := A + update (t-ray A v)⁻¹ (residual A v t)
  let d := ray A v-t
  have hm : M.IsSymm := hA.sub (Matrix.isSymm_one.smul t)
  have hb : B.IsSymm := hA.add (update_symm _ _)
  have hw : M *ᵥ v = -residual A v t := by
    simp [M,residual,sub_mulVec,smul_mulVec]
  have hd : v ⬝ᵥ (M *ᵥ v) = d := by
    simp [M,d,ray,sub_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,hv]
  have hn : v ⬝ᵥ (M *ᵥ v) ≠ 0 := hd.trans_ne (sub_ne_zero.mpr ht.symm)
  have hmat : M - update (v ⬝ᵥ (M *ᵥ v))⁻¹ (M *ᵥ v) = B - t • 1 := by
    rw [hd,hw,show d = -(t-ray A v) by dsimp [d]; ring,inv_neg]
    apply Matrix.ext
    intro i j
    simp [M,B,update,Matrix.vecMulVec_apply]
    ring
  have he := congr_split M hm v hn
  dsimp only at he
  rw [hmat,hd] at he
  have hN := he.sigNeg_eq
  have hP := he.sigPos_eq
  rw [(sig_prod_scalar _ d).1,(sig_prod_scalar _ 0).1] at hN
  rw [(sig_prod_scalar _ d).2,(sig_prod_scalar _ 0).2] at hP
  have hAc := eig_counts A (Matrix.isHermitian_iff_isSymm.mpr hA) t
  have hBc := eig_counts B (Matrix.isHermitian_iff_isSymm.mpr hb) t
  change sigNeg (B-t • 1).toQuadraticForm' + _ = sigNeg (A-t • 1).toQuadraticForm' + _ at hN
  change sigPos (B-t • 1).toQuadraticForm' + _ = sigPos (A-t • 1).toQuadraticForm' + _ at hP
  rw [hBc.1,hAc.1] at hN
  rw [hBc.2,hAc.2] at hP
  simpa [B,d,sub_neg,sub_pos] using And.intro hN.symm hP.symm

private lemma second_iff {n : ℕ} (A : Mat n) (hA : A.IsSymm) (t : ℝ) :
    secondRoot A.charpoly t ↔ below A t ≤ 1 ∧ above A t + 2 ≤ n := by
  let h := Matrix.isHermitian_iff_isSymm.mpr hA
  have ht : A.charpoly.roots.card = n := by simp [h.roots_charpoly_eq_eigenvalues]
  have hc := congrArg Multiset.card (Multiset.filter_add_not (fun s => t < s) A.charpoly.roots)
  simp only [Multiset.card_add,not_lt,ht] at hc
  unfold secondRoot above below
  omega

private lemma classify {n : ℕ} (A H : Mat n) (v : Vec n) (t : ℝ) (hA : A.IsSymm)
    (hH : H.IsSymm) (hr : H.rank = 1) (hv : v ⬝ᵥ v = 1) :
    ((A+H) *ᵥ v = t • v ∧ secondRoot (A+H).charpoly t ↔
      (t ≠ ray A v ∧ H = update (t-ray A v)⁻¹ (residual A v t) ∧
        below A t ≤ 1 + (if ray A v < t then 1 else 0) ∧
        above A t + 2 ≤ n + (if t < ray A v then 1 else 0)) ∨
      (t = ray A v ∧ A *ᵥ v = t • v ∧ ∃ c : ℝ, ∃ u : Vec n,
        c ≠ 0 ∧ u ≠ 0 ∧ u ⬝ᵥ v = 0 ∧ H = update c u ∧ secondRoot (secular A c u) t)) := by
  constructor
  · rintro ⟨he,hs⟩
    obtain ⟨c,u,hc,hu,rfl⟩ := rank_outer H hH hr
    rcases forced A v hv c u hc t he with ⟨ht,he',ho⟩ | ⟨ht,hm⟩
    · exact Or.inr ⟨ht,he',c,u,hc,hu,ho,rfl,by rwa [← sec_update]⟩
    · apply Or.inl
      refine ⟨ht,hm,?_⟩
      obtain ⟨hl,hh⟩ := (second_iff _ (hA.add hH) t).mp hs
      obtain ⟨hn,hp⟩ := inertia A hA v hv t ht
      rw [← hm] at hn hp
      omega
  · rintro (⟨ht,rfl,hl,hh⟩ | ⟨_,he,c,u,_,_,ho,rfl,hs⟩)
    · refine ⟨forced_eigen A v hv t ht,(second_iff _ (hA.add hH) t).mpr ?_⟩
      obtain ⟨hn,hp⟩ := inertia A hA v hv t ht
      omega
    · simpa [add_mulVec,update_mul,ho,he,sec_update] using And.intro (Eq.refl (t • v)) hs

end OMA.S_mo_66524
open OMA.S_mo_66524 in
theorem OMA.solution : type_of% @OMA.S_mo_66524.main := by
  refine ⟨fun A H v t hA hH hr hv => classify A H v t hA hH hr hv, ?_⟩
  intro n A v t hA hv ht
  exact ⟨forced_rank A v hv t ht, forced_eigen A v hv t ht, inertia A hA v hv t ht⟩
