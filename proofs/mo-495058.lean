import OMAStatements.S_mo_495058

namespace OMA.S_mo_495058
open Matrix Finset Unitary
open scoped Matrix.Norms.L2Operator

private lemma conjugate_norm {n : ℕ} (U : unitary (Mat n)) (D : Mat n) :
    ‖conjStarAlgAut ℝ _ U D‖ = ‖D‖ := by
  change ‖(U : Mat n) * D * (↑(star U) : Mat n)‖ = _
  exact (CStarRing.norm_mul_coe_unitary _ (star U)).trans (CStarRing.norm_coe_unitary_mul U D)

private lemma spectral_diag {n : ℕ} (H : Mat n) (hs : H.IsHermitian) :
    H = conjStarAlgAut ℝ _ hs.eigenvectorUnitary (diagonal hs.eigenvalues) := by
  simpa using hs.spectral_theorem

private lemma scale_diag {n : ℕ} (H : Mat n) (hs : H.IsHermitian) (u : ℝ) :
    (1:Mat n) - u • H = conjStarAlgAut ℝ _ hs.eigenvectorUnitary
      (diagonal (fun i => 1-u*hs.eigenvalues i)) := by
  have e : diagonal (fun i => 1-u*hs.eigenvalues i) =
      (1:Mat n) - u • diagonal hs.eigenvalues := by
    rw [← diagonal_one',← diagonal_smul,← diagonal_sub]
    rfl
  rw [e,map_sub,map_one,map_smul,← spectral_diag H hs]

private lemma ev_norm {n : ℕ} (H : Mat n) (hs : H.IsHermitian) :
    ‖H‖ = ‖hs.eigenvalues‖ := by
  calc
    _ = _ := congrArg norm (spectral_diag H hs)
    _ = _ := conjugate_norm _ _
    _ = _ := Matrix.l2_opNorm_diagonal _

lemma norm_block {n m : ℕ} (A : Rect n m) :
    ‖A‖ ≤ 1 ↔ (fromBlocks (1:Mat n) A A.transpose (1:Mat m)).PosSemidef := by
  let : Invertible (1:Mat n) := invertibleOne
  change ‖A‖ ≤ 1 ↔ (fromBlocks (1:Mat n) A Aᴴ (1:Mat m)).PosSemidef
  rw [Matrix.PosDef.fromBlocks₁₁ A _ Matrix.PosDef.one,inv_one,Matrix.mul_one]
  let B := Aᴴ*A
  have hb : B.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  have ee := scale_diag B hb.1 1
  rw [one_smul] at ee
  rw [ee]
  simp only [conjStarAlgAut_apply, isUnit_coe.posSemidef_star_right_conjugate_iff,
    posSemidef_diagonal_iff, one_mul]
  have hnorm : ‖A‖*‖A‖ = ‖hb.1.eigenvalues‖ :=
    (Matrix.l2_opNorm_conjTranspose_mul_self A).symm.trans (ev_norm B hb.1)
  constructor
  · intro h j
    have he := norm_le_pi_norm hb.1.eigenvalues j
    rw [Real.norm_eq_abs, abs_of_nonneg (hb.eigenvalues_nonneg j),← hnorm] at he
    nlinarith [norm_nonneg A]
  · intro h
    have he : ‖hb.1.eigenvalues‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hb.eigenvalues_nonneg j)]
      exact sub_nonneg.mp (h j)
    nlinarith only [he,hnorm,sq_nonneg (‖A‖-1)]

lemma psd_norm {n : ℕ} (H : Mat n) (hs : H.IsHermitian) (c : ℝ) (hc : 0<c) (hb : ‖H‖ ≤ c) :
    H.PosSemidef ↔ ‖(1:Mat n) - c⁻¹ • H‖ ≤ 1 := by
  rw [hs.posSemidef_iff_eigenvalues_nonneg, scale_diag H hs c⁻¹, conjugate_norm,
    Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
  rw [ev_norm H hs] at hb
  constructor
  · intro h i
    have hu := le_trans (norm_le_pi_norm hs.eigenvalues i) hb
    rw [Real.norm_eq_abs,abs_of_nonneg (h i)] at hu
    change |1 - c⁻¹ * hs.eigenvalues i| ≤ 1
    rw [← div_eq_inv_mul]
    exact abs_le.mpr ⟨by linarith [((div_le_one hc).mpr hu)],by linarith [div_nonneg (h i) hc.le]⟩
  · intro h i
    have he : |1 - c⁻¹ * hs.eigenvalues i| ≤ 1 := h i
    have hp : 0 ≤ c⁻¹ * hs.eigenvalues i := by linarith [(abs_le.mp he).2]
    exact nonneg_of_mul_nonneg_right hp (inv_pos.mpr hc)

lemma decisionScale_spec {n : ℕ} (H : Mat n) :
    0 < decisionScale H ∧ ‖H‖ ≤ decisionScale H := by
  let S := ∑ i, ∑ j, (H i j)^2
  have hs : 0 ≤ S := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hr := Real.sqrt_nonneg S
  change 0 < 1+Real.sqrt S ∧ ‖H‖ ≤ 1+Real.sqrt S
  refine ⟨by linarith, le_trans ?_ (show Real.sqrt S ≤ 1+Real.sqrt S by linarith)⟩
  rw [Matrix.l2_opNorm_def H]
  apply ContinuousLinearMap.opNorm_le_bound _ hr
  intro x
  change ‖H.toEuclideanLin x‖ ≤ Real.sqrt S * ‖x‖
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr (norm_nonneg _))).mp
  rw [mul_pow,Real.sq_sqrt hs,EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
  change (∑ i,(∑ j,H i j * x j)^2) ≤ S * ∑ j, (x j)^2
  dsimp [S]
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (H i) (fun j => x j)
end OMA.S_mo_495058

namespace OMA.S_mo_495058
private lemma least_quadratic (p q s : ℝ) :
    let low := (p+s-Real.sqrt ((p-s)^2+4*q^2))/2
    (∀ x y : ℝ, x^2+y^2=1 → low ≤ p*x^2+2*q*x*y+s*y^2) ∧
    (∃ x y : ℝ, x^2+y^2=1 ∧ low = p*x^2+2*q*x*y+s*y^2) := by
  dsimp only
  let r := Real.sqrt ((p-s)^2+4*q^2)
  let l := (p+s-r)/2
  change (∀ x y : ℝ, x^2+y^2=1 → l ≤ _) ∧ ∃ x y : ℝ, x^2+y^2=1 ∧ l = _
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr : r^2 = (p-s)^2+4*q^2 := Real.sq_sqrt (by positivity)
  have hab := Real.le_sqrt_of_sq_le (show (p-s)^2 ≤ (p-s)^2+4*q^2 by nlinarith [sq_nonneg q])
  have hba := Real.le_sqrt_of_sq_le (show (s-p)^2 ≤ (p-s)^2+4*q^2 by nlinarith [sq_nonneg q])
  change p-s ≤ r at hab
  change s-p ≤ r at hba
  have hp : 0 ≤ p-l := by dsimp [l]; linarith
  have hs : 0 ≤ s-l := by dsimp [l]; linarith
  have he : (p-l)*(s-l)=q^2 := by dsimp [l]; nlinarith only [hr]
  by_cases hz : p-l=0
  · have hq : q=0 := by rw [hz,zero_mul] at he; nlinarith
    constructor
    · intro x y h
      rw [hq]
      nlinarith only [mul_nonneg hs (sq_nonneg y),congrArg (fun t : ℝ => t*l) h,
        congrArg (fun t : ℝ => t*x^2) hz]
    · exact ⟨1,0,by norm_num,by simp; linarith⟩
  · have hpos : 0 < p-l := lt_of_le_of_ne hp (Ne.symm hz)
    have hsq (x y : ℝ) (hxy : x^2+y^2=1) :
        (p*x^2+2*q*x*y+s*y^2-l)*(p-l) = ((p-l)*x+q*y)^2 := by
      linear_combination y^2*he + l*(p-l)*hxy
    constructor
    · intro x y hxy
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_left
        ((hsq x y hxy).symm ▸ sq_nonneg _) hpos)
    · let t := Real.sqrt (q^2+(p-l)^2)
      have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
      have hts : t^2 = q^2+(p-l)^2 := Real.sq_sqrt (by positivity)
      have hxy : (q/t)^2+(-(p-l)/t)^2=1 := by
        field_simp
        nlinarith only [hts]
      refine ⟨q/t,-(p-l)/t,hxy,?_⟩
      have h := hsq _ _ hxy
      have hn : (p-l)*(q/t)+q*(-(p-l)/t)=0 := by ring
      rw [hn,zero_pow (by decide : (2:ℕ) ≠ 0)] at h
      exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hz)).symm

end OMA.S_mo_495058

namespace OMA.S_mo_495058
open Matrix Finset
open scoped Matrix.Norms.L2Operator
private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

private lemma op_sq {n m : ℕ} (A : Rect n m) (w : ℝ) (hw : 0≤w)
    (h : ∀ x : E m, ‖x‖=1 → ‖A.toEuclideanLin x‖^2 ≤ w) : ‖A‖^2 ≤ w := by
  have hh : ‖A‖ ≤ Real.sqrt w := by
    rw [Matrix.l2_opNorm_def A]
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg w)
    intro x
    change ‖A.toEuclideanLin x‖ ≤ _
    by_cases hz : x=0
    · simp [hz]
    have hx := norm_pos_iff.mpr hz
    have hunit : ‖‖x‖⁻¹ • x‖=1 := by simp [norm_smul,hx.ne']
    have hd := h (‖x‖⁻¹ • x) hunit
    have hu : ‖A.toEuclideanLin (‖x‖⁻¹ • x)‖ ≤ Real.sqrt w :=
      (Real.le_sqrt (norm_nonneg _) hw).mpr hd
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,← div_eq_inv_mul] at hu
    exact (div_le_iff₀ hx).mp hu
  exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr hh |>.trans_eq (Real.sq_sqrt hw)

private lemma pair_quad {m : ℕ} (A : Rect 2 m) (x : E 2) :
    ‖A.transpose.toEuclideanLin x‖^2 = rowSq (A 0)*(x 0)^2 +
      2*rowDot (A 0) (A 1)*(x 0)*(x 1)+rowSq (A 1)*(x 1)^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  change (∑ j,(∑ i : Fin 2,A i j*x i)^2) = _
  simp only [Fin.sum_univ_two,rowSq,rowDot,Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

private lemma pair_exact {m : ℕ} (A : Rect 2 m) : ‖A‖^2 = pairTop (A 0) (A 1) := by
  let p := rowSq (A 0)
  let q := rowDot (A 0) (A 1)
  let s := rowSq (A 1)
  let w := pairTop (A 0) (A 1)
  have hh := least_quadratic (-p) (-q) (-s)
  have he : (-p - -s)^2+4*(-q)^2 = (p-s)^2+4*q^2 := by ring
  dsimp only at hh
  rw [he] at hh
  have hw : w=(p+s+Real.sqrt ((p-s)^2+4*q^2))/2 := rfl
  have htop (x y : ℝ) (h : x^2+y^2=1) : p*x^2+2*q*x*y+s*y^2 ≤ w := by
    rw [hw]
    linarith [hh.1 x y h]
  obtain ⟨u,v,huv,hu⟩ := hh.2
  let e : E 2 := WithLp.toLp 2 ![u,v]
  have hen : ‖e‖=1 := by
    have hsq : ‖e‖^2=1 := by simpa [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,e] using huv
    nlinarith [norm_nonneg e]
  have heq : ‖A.transpose.toEuclideanLin e‖^2 = w := by
    rw [pair_quad,hw]
    change p*u^2+2*q*u*v+s*v^2 = _
    linarith
  have hw0 : 0≤w := heq ▸ sq_nonneg _
  have htrans : ‖A.transpose‖ = ‖A‖ := Matrix.l2_opNorm_conjTranspose A
  change ‖A‖^2=w
  rw [← htrans]
  refine le_antisymm (op_sq _ w hw0 ?_) ?_
  · intro x hx
    rw [pair_quad]
    apply htop
    have h0 := EuclideanSpace.real_norm_sq_eq x
    simpa only [Fin.sum_univ_two,hx,one_pow] using h0.symm
  · rw [← heq]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
    have h := A.transpose.l2_opNorm_mulVec e
    rwa [hen,mul_one] at h
end OMA.S_mo_495058

namespace OMA.S_mo_495058
open Matrix Finset
open scoped Matrix.Norms.L2Operator

private lemma single_exact {m : ℕ} (A : Rect 1 m) : ‖A‖^2 = rowSq (A 0) := by
  have heq (x : E 1) (hx : ‖x‖=1) : ‖A.transpose.toEuclideanLin x‖^2 = rowSq (A 0) := by
    have h0 : (x 0)^2=1 := by
      have h := EuclideanSpace.real_norm_sq_eq x
      rw [hx,one_pow] at h
      simpa only [Fin.sum_univ_one] using h.symm
    rw [EuclideanSpace.real_norm_sq_eq]
    change (∑ j,(∑ i : Fin 1,A i j*x i)^2) = _
    simp [rowSq,mul_pow,h0]
  have htrans : ‖A.transpose‖ = ‖A‖ := Matrix.l2_opNorm_conjTranspose A
  rw [← htrans]
  apply le_antisymm
  · exact op_sq _ _ (Finset.sum_nonneg fun j _ => sq_nonneg _) fun x hx => (heq x hx).le
  · let e : E 1 := EuclideanSpace.single 0 1
    have he : ‖e‖=1 := by simp [e]
    rw [← heq e he]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
    have h := A.transpose.l2_opNorm_mulVec e
    rwa [he,mul_one] at h

private lemma action_sq {n m : ℕ} (A : Rect n m) (x : E m) (h : ‖x‖=1) :
    ‖A.toEuclideanLin x‖^2 ≤ ‖A‖^2 := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
  have hh := A.l2_opNorm_mulVec x
  rwa [h,mul_one] at hh

private theorem upper_bounds {m : ℕ} : (n : ℕ) → (A : Rect n m) →
    ‖A‖^2 ≤ upperSq A ∧ upperSq A ≤ (((n+1)/2:ℕ):ℝ)*‖A‖^2
  | 0,A => by
    have hA : A=0 := Subsingleton.elim _ _
    simp [hA,upperSq]
  | 1,A => by simp [upperSq,← single_exact A]
  | n+2,A => by
    let F : Rect 2 m := fun i j => A (Fin.castLE (by omega) i) j
    let T : Rect n m := fun i j => A i.succ.succ j
    have split (x : E m) : ‖A.toEuclideanLin x‖^2 =
        ‖F.toEuclideanLin x‖^2 + ‖T.toEuclideanLin x‖^2 := by
      simp only [EuclideanSpace.real_norm_sq_eq]
      change (∑ i,(∑ j,A i j*x j)^2) =
        (∑ i,(∑ j,F i j*x j)^2) + (∑ i,(∑ j,T i j*x j)^2)
      rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_two]
      have f0 : Fin.castLE (show 2≤n+2 by omega) (0:Fin 2) = 0 := Fin.ext rfl
      have f1 : Fin.castLE (show 2≤n+2 by omega) (1:Fin 2) = 1 := Fin.ext (by simp)
      have fs : (0 : Fin (n+1)).succ = 1 := Fin.ext (by simp)
      simp only [F,T,f0,f1,fs]
      ring
    have hF : ‖F‖^2 ≤ ‖A‖^2 := by
      apply op_sq _ _ (sq_nonneg _)
      intro x hx
      linarith [action_sq A x hx,split x,sq_nonneg ‖T.toEuclideanLin x‖]
    have hT : ‖T‖^2 ≤ ‖A‖^2 := by
      apply op_sq _ _ (sq_nonneg _)
      intro x hx
      linarith [action_sq A x hx,split x,sq_nonneg ‖F.toEuclideanLin x‖]
    have hstep : upperSq A = ‖F‖^2 + upperSq T := by rw [pair_exact]; rfl
    obtain ⟨htl,htu⟩ := upper_bounds n T
    rw [hstep]
    constructor
    · apply op_sq _ _ (by linarith [sq_nonneg ‖F‖,sq_nonneg ‖T‖])
      intro x hx
      linarith [split x,action_sq F x hx,action_sq T x hx]
    · have hcount : (n+2+1)/2 = (n+1)/2+1 := by omega
      rw [hcount,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      linarith [mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg ((n+1)/2) : (0:ℝ) ≤ _)]
end OMA.S_mo_495058

namespace OMA.S_mo_495058
open Matrix Finset
open scoped Matrix.Norms.L2Operator

lemma upperSq_orthonormal {m : ℕ} : ∀ {n : ℕ} (A : Rect n m), (∀ i, rowSq (A i)=1) →
    (∀ i j, i ≠ j → rowDot (A i) (A j)=0) → upperSq A = (((n+1)/2 : ℕ):ℝ)
  | 0, _, _, _ => by simp [upperSq]
  | 1, A, h, _ => by simp [upperSq,h]
  | n+2, A, h, ho => by
    let B : Rect n m := fun i j => A i.succ.succ j
    have hB := upperSq_orthonormal B (fun i => h i.succ.succ)
      (fun i j hij => ho i.succ.succ j.succ.succ (fun he => hij (Fin.succ_injective _ (Fin.succ_injective _ he))))
    have hz : (0 : Fin (n+2)) ≠ 1 := by intro h; simpa using congrArg Fin.val h
    rw [upperSq,show pairTop (A 0) (A 1)=1 by
      norm_num [pairTop,h,ho 0 1 hz]]
    change 1+upperSq B = _
    rw [hB]
    exact_mod_cast (show 1+(n+1)/2=(n+2+1)/2 by omega)

lemma upperSq_one (n : ℕ) : upperSq (1 : Mat n) = (((n+1)/2 : ℕ):ℝ) := by
  apply upperSq_orthonormal
  · intro i
    simp [rowSq,Matrix.one_apply]
  · intro i j hij
    apply sum_eq_zero
    intro k _
    by_cases hk : i = k
    · subst k
      simp [hij.symm]
    · simp [Matrix.one_apply,hk]

end OMA.S_mo_495058

namespace OMA.S_mo_495058
open Matrix Finset
open scoped Matrix.Norms.L2Operator

private def rowOnly {n : ℕ} (i : Fin n) (A : Mat n) : Mat n :=
  fun u v => if u=i then A i v else 0

private lemma scale_apply {n : ℕ} (d c : Fin n → ℝ) (A : Mat n) (i j) :
    scale d c A i j = d i*A i j*c j := by rw [scale,mul_diagonal,diagonal_mul]

private lemma rowOnly_norm {n : ℕ} (i : Fin n) (A : Mat n) : ‖rowOnly i A‖=Real.sqrt (rowSq (A i)) := by
  let R := rowOnly i A
  have he : R*Rᴴ = diagonal (Pi.single i (rowSq (A i))) := by
    ext u v
    by_cases hu : u=i <;> by_cases hv : v=i
    · subst u; subst v
      simp [R,rowOnly,mul_apply,rowSq,pow_two]
    · subst u; simp [R,rowOnly,mul_apply,hv,Ne.symm hv]
    · subst v; simp [R,rowOnly,mul_apply,hu]
    · by_cases huv : u=v <;> simp [R,rowOnly,mul_apply,hu,hv,huv]
  have h := Matrix.l2_opNorm_conjTranspose_mul_self Rᴴ
  rw [conjTranspose_conjTranspose,he,Matrix.l2_opNorm_diagonal,Pi.norm_single,Matrix.l2_opNorm_conjTranspose] at h
  have hr : 0≤rowSq (A i) := sum_nonneg fun j _ => sq_nonneg _
  rw [Real.norm_eq_abs,abs_of_nonneg hr] at h
  change ‖R‖=_
  nlinarith [norm_nonneg R,Real.sq_sqrt hr,Real.sqrt_nonneg (rowSq (A i))]

private lemma row_le_max {n : ℕ} (A : Mat n) (i : Fin n) : Real.sqrt (rowSq (A i)) ≤ maxRow n A := by
  have h := norm_le_pi_norm (fun j => Real.sqrt (rowSq (A j))) i
  simpa [maxRow,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)] using h

lemma maxRow_lower {n : ℕ} (A : Mat n) : maxRow n A ≤ ‖A‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg A)).mpr
  intro i
  have he : rowOnly i A = diagonal (Pi.single i (1:ℝ))*A := by
    ext u v
    by_cases h : u=i <;> simp [rowOnly,diagonal_mul,h,Pi.single_eq_of_ne]
  simp only [Real.norm_eq_abs,←rowOnly_norm,he]
  have h := norm_mul_le (diagonal (Pi.single i (1:ℝ))) A
  simpa [Matrix.l2_opNorm_diagonal,Pi.norm_single] using h

private lemma all_rows {n : ℕ} (A : Mat n) : ‖A‖ ≤ n*maxRow n A := by
  have he : A = ∑ i,rowOnly i A := by ext u v; simp [Matrix.sum_apply,rowOnly]
  calc
    ‖A‖ = ‖∑ i,rowOnly i A‖ := congrArg norm he
    _ ≤ ∑ i,‖rowOnly i A‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin n,maxRow n A := sum_le_sum fun i _ => (rowOnly_norm i A).le.trans (row_le_max A i)
    _ = _ := by simp

lemma scale_lower {n : ℕ} (d c : Fin n → ℝ) (a b : ℝ) (ha : 0<a) (hb : 0<b)
    (hd : ∀ i,a≤|d i|) (hc : ∀ i,b≤|c i|) (A : Mat n) : a*b*‖A‖ ≤ ‖scale d c A‖ := by
  let D : Mat n := diagonal fun i => (d i)⁻¹
  let C : Mat n := diagonal fun i => (c i)⁻¹
  have bound (f : Fin n → ℝ) (s : ℝ) (hs : 0<s) (hf : ∀ i,s≤|f i|) :
      ‖(diagonal (fun i => (f i)⁻¹) : Mat n)‖ ≤ s⁻¹ := by
    rw [Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg (inv_pos.mpr hs).le).mpr
    intro i
    change ‖(f i)⁻¹‖ ≤ _
    rw [Real.norm_eq_abs,abs_inv]
    exact inv_anti₀ hs (hf i)
  have he : D*scale d c A*C=A := by
    ext i j
    change ((diagonal (fun i => (d i)⁻¹) * scale d c A) * diagonal (fun j => (c j)⁻¹)) i j = _
    rw [mul_diagonal, diagonal_mul, scale_apply]
    field_simp [abs_pos.mp (ha.trans_le (hd i)),abs_pos.mp (hb.trans_le (hc j))]
  have hh : ‖A‖ ≤ (a⁻¹*‖scale d c A‖)*b⁻¹ := calc
    ‖A‖ = ‖D*scale d c A*C‖ := congrArg norm he.symm
    _ ≤ ‖D*scale d c A‖*‖C‖ := norm_mul_le _ _
    _ ≤ (a⁻¹*‖scale d c A‖)*b⁻¹ := by
      apply mul_le_mul _ (bound _ _ hb hc) (norm_nonneg _) (mul_nonneg (inv_pos.mpr ha).le (norm_nonneg _))
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (bound _ _ ha hd) (norm_nonneg _))
  calc
    a*b*‖A‖ ≤ a*b*((a⁻¹*‖scale d c A‖)*b⁻¹) := mul_le_mul_of_nonneg_left hh (mul_nonneg ha.le hb.le)
    _ = _ := by field_simp

lemma scale_sharp {n : ℕ} (d c : Fin n → ℝ) (i j : Fin n) :
    ∃ A : Mat n, ‖A‖=1 ∧ ‖scale d c A‖= |d i| * |c j| := by
  let A : Mat n := fun u v => if u=i ∧ v=j then 1 else 0
  have he : rowOnly i A=A := by ext u v; by_cases h : u=i <;> simp [rowOnly,A,h]
  have hn := rowOnly_norm i A
  rw [he] at hn
  have ha : ‖A‖=1 := by simpa [A,rowSq,apply_ite] using hn
  have he' : scale d c A=(d i*c j) • A := by
    ext u v
    rw [scale_apply,Matrix.smul_apply,smul_eq_mul]
    by_cases h:u=i ∧ v=j
    · obtain ⟨rfl,rfl⟩ := h; simp [A]
    · simp [A,h]
  refine ⟨A,ha,?_⟩
  rw [he',norm_smul,ha,mul_one,Real.norm_eq_abs,abs_mul]

lemma free_scaling {n : ℕ} (hn : 0<n) (A : Mat n) (ε : ℝ) (hε : 0<ε) :
    ∃ i : Fin n, Real.sqrt (rowSq (A i))=maxRow n A ∧
      let d : Fin n → ℝ := fun j => if j=i then 2+2*n/ε else 2
      (∀ j, 2≤d j) ∧ ‖scale d (fun _ => 2) A‖ ≤ (1+ε)*maxRow n (scale d (fun _ => 2) A) := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun j => Real.sqrt (rowSq (A j))) Finset.univ_nonempty
  have hR : Real.sqrt (rowSq (A i))=maxRow n A := by
    apply le_antisymm (row_le_max _ _)
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro j
    simpa [Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)] using hi j (mem_univ j)
  refine ⟨i,hR,?_⟩
  let t : ℝ := 2+2*n/ε
  let d : Fin n → ℝ := fun j => if j=i then t else 2
  let B := scale d (fun _ => 2) A
  have ht : 2≤t := by dsimp [t]; exact le_add_of_nonneg_right (by positivity)
  change (∀ j,2≤d j) ∧ ‖B‖ ≤ (1+ε)*maxRow n B
  refine ⟨fun j => by dsimp [d]; split <;> linarith,?_⟩
  have he : B=(4:ℝ) • A+(2*(t-2)) • rowOnly i A := by
    ext u v; change scale d _ A u v = _
    rw [scale_apply]
    by_cases h : u=i <;> simp [d,h,rowOnly,smul_eq_mul] <;> ring
  have hb : rowOnly i B=(2*t) • rowOnly i A := by
    ext u v
    by_cases h:u=i <;> simp [rowOnly,B,scale_apply,d,h,smul_eq_mul]
    ring
  have hrow : 2*t*maxRow n A ≤ maxRow n B := by
    have heq := congrArg norm hb
    rw [norm_smul,rowOnly_norm,rowOnly_norm,hR,Real.norm_eq_abs,abs_of_nonneg (by linarith)] at heq
    rw [←heq]; exact row_le_max B i
  have ha : ‖B‖ ≤ 4*(n*maxRow n A)+2*(t-2)*maxRow n A := calc
    ‖B‖ = _ := congrArg norm he
    _ ≤ _ := norm_add_le _ _
    _ ≤ _ := by
      rw [norm_smul,norm_smul,rowOnly_norm,hR,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_nonneg (by norm_num : 0≤(4:ℝ)),abs_of_nonneg (by linarith : 0≤2*(t-2))]
      linarith [all_rows A]
  have hte : (t-2)*ε=2*n := by dsimp [t]; field_simp; ring
  have hp : (4*n:ℝ) ≤ (1+ε)*2*t-2*(t-2) := by nlinarith
  have hpos : 0 ≤ maxRow n A := norm_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right hp hpos,mul_le_mul_of_nonneg_left hrow (by linarith : 0≤1+ε)]

end OMA.S_mo_495058

open OMA.S_mo_495058
theorem OMA.solution : type_of% @OMA.S_mo_495058.main :=
  ⟨fun _ _ => norm_block,fun _ H hs =>
    psd_norm H hs _ (decisionScale_spec H).1 (decisionScale_spec H).2,
   fun n _ => upper_bounds n,upperSq_one,fun _ => maxRow_lower,
   fun _ => scale_lower,fun _ => scale_sharp,fun _ => free_scaling⟩
