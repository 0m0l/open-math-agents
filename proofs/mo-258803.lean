import OMAStatements.S_mo_258803
namespace OMA.S_mo_258803
noncomputable def diagonalAction {n : ℕ} (s : Fin n → ℝ) (x : E n) : E n :=
  WithLp.toLp 2 (fun i => s i*x i)
def feasible {n : ℕ} (ε : ℝ) (s : Fin n → ℝ) : Prop :=
  (∀ i,0 ≤ s i) ∧ ∃ N : Finset (E n), net N ε ∧ ∀ y ∈ N, 1 ≤ ‖diagonalAction s y‖
noncomputable def traceValues (n : ℕ) (ε : ℝ) : Set ℝ :=
  {S | ∃ s : Fin n → ℝ, feasible ε s ∧ (∑ i,s i)=S}
end OMA.S_mo_258803
namespace OMA.S_mo_258803
open Finset
private noncomputable def e {n : ℕ} (j : Fin n) : E n := EuclideanSpace.basisFun (Fin n) ℝ j
private lemma e_norm {n : ℕ} (j : Fin n) : ‖e j‖=1 := (EuclideanSpace.basisFun _ ℝ).norm_eq_one j
private lemma e_inner {n : ℕ} (j : Fin n) (x : E n) : inner ℝ (e j) x=x j :=
  EuclideanSpace.basisFun_inner (Fin n) ℝ x j
private lemma rad_props {ε : ℝ} (he : 0<ε) (hle : ε<1) :
    0<sineRadius ε ∧ (sineRadius ε)^2=1-(1-ε^2/2)^2 ∧ 1/2<1-ε^2/2 := by
  have h : 0<ε^2 := sq_pos_of_pos he
  have h' : ε^2<1 := by nlinarith [sq_nonneg (1-ε),mul_pos (by linarith : 0<1-ε) (by linarith : 0<1+ε)]
  have h'' : 0<1-(1-ε^2/2)^2 := by nlinarith [mul_pos (by linarith : 0<ε^2/2) (by linarith : 0<2-ε^2/2)]
  exact ⟨Real.sqrt_pos.2 h'',Real.sq_sqrt h''.le,by linarith⟩

private lemma orth_coord {n : ℕ} {y : E n} (hy : ‖y‖=1) {i j : Fin n} (hij : i≠j) :
    (y i)^2+(y j)^2 ≤ 1 := by
  have h := Finset.sum_le_sum_of_subset_of_nonneg (s:={i,j}) (t:=Finset.univ) (f:= fun k => (y k)^2)
    (Finset.subset_univ _) (by intros;positivity)
  rw [Finset.sum_pair hij,←EuclideanSpace.real_norm_sq_eq,hy,one_pow] at h;exact h

private lemma least_test {n : ℕ} {s : Fin n→ℝ} {ε : ℝ} (he : 0<ε) (hle : ε<1)
    (h : feasible ε s) (j : Fin n) (hj : ∀i,s j ≤ s i) :
    1 ≤ s j+sineRadius ε*((∑ i,s i)-(n:ℝ)*s j) := by
  obtain ⟨hs,N,⟨hsphere,hnet⟩,hpass⟩ := h
  obtain ⟨y,hy,hd⟩ := hnet (e j) (e_norm j)
  have hy1 := hsphere y hy
  have hsq := norm_sub_sq_real (e j) y
  rw [←dist_eq_norm,e_norm,hy1,e_inner] at hsq
  have hyj : 1-ε^2/2 ≤ y j := by nlinarith [sq_le_sq₀ (dist_nonneg (x:=e j) (y:=y)) he.le |>.2 hd]
  obtain ⟨hv,hv2,hu⟩ := rad_props he hle
  have hcoord (i : Fin n) (hi : i≠j) : |y i| ≤ sineRadius ε := by
    have hh := orth_coord hy1 hi
    have hyy := sq_le_sq₀ (by linarith : 0 ≤ 1-ε^2/2) (by linarith : 0 ≤ y j) |>.2 hyj
    nlinarith [sq_abs (y i),abs_nonneg (y i)]
  let d := fun i : Fin n => (s i-s j)*y i
  have decomp : diagonalAction s y=s j • y+∑ i,d i • e i := by
    have hd := (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (WithLp.toLp 2 d)
    change (∑ i,d i • e i)=WithLp.toLp 2 d at hd
    rw [hd]
    ext i
    change s i*y i=s j*y i+d i
    dsimp [d];ring
  calc
    1 ≤ ‖diagonalAction s y‖ := hpass y hy
    _ ≤ ‖s j • y‖+∑ i,‖d i • e i‖ := by rw [decomp];exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
    _ ≤ s j+∑ i,(s i-s j)*sineRadius ε := by
      simp only [norm_smul,Real.norm_eq_abs,e_norm,hy1,mul_one,abs_of_nonneg (hs j)]
      refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
      by_cases hh : i=j
      · subst i;simp [d]
      · simpa [d,abs_mul,abs_of_nonneg (sub_nonneg.mpr (hj i))] using
          mul_le_mul_of_nonneg_left (hcoord i hh) (sub_nonneg.mpr (hj i))
    _ = _ := by rw [←Finset.sum_mul,Finset.sum_sub_distrib];simp;ring

private lemma lower_bound {n : ℕ} (hn : 0<n) {ε : ℝ} (he : 0<ε) (hle : ε<1)
    {S : ℝ} (hS : S∈traceValues n ε) : min (n:ℝ) (1/sineRadius ε) ≤ S := by
  obtain ⟨s,hs,rfl⟩ := hS
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin n)) s ⟨⟨0,hn⟩,Finset.mem_univ _⟩
  have hj' (i : Fin n) : s j ≤ s i := hj i (Finset.mem_univ _)
  have h := least_test he hle hs j hj'
  have hv := (rad_props he hle).1
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have ha : (n:ℝ)*s j ≤ ∑ i,s i := by simpa using Finset.sum_le_sum (s:=Finset.univ) (f:=fun _ => s j) (g:=s) (fun i _ => hj' i)
  by_cases hb : 1 ≤ (n:ℝ)*sineRadius ε
  · apply (min_le_right _ _).trans
    apply (div_le_iff₀ hv).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) (hs.1 j)]
  · apply (min_le_left _ _).trans
    have hnn := mul_le_mul_of_nonneg_left h hn'.le
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (by linarith : 0 ≤ 1-(n:ℝ)*sineRadius ε)]
end OMA.S_mo_258803
namespace OMA.S_mo_258803
open Set Finset
set_option maxHeartbeats 800000 in
private lemma cap_point_positive {n : ℕ} (j : Fin n) {ε q : ℝ} (he : 0<ε) (hle : ε<1)
    (hq : 0<q) (hq' : q<sineRadius ε) (x : E n) (hx : ‖x‖=1) (ht : 0 ≤ x j) :
    ∃ y : E n, ‖y‖=1 ∧ q ≤ |y j| ∧ dist x y<ε := by
  by_cases h : q ≤ x j
  · exact ⟨x,hx,h.trans (le_abs_self _),by simpa using he⟩
  let t := x j
  let z := x-t • e j
  let d := ‖z‖
  let A := Real.sqrt (1-q^2)
  obtain ⟨hv,hv2,hbase⟩ := rad_props he hle
  have hq2 := (sq_lt_sq₀ hq.le hv.le).2 hq'
  have hA2 : A^2=1-q^2 := Real.sq_sqrt (by nlinarith [sq_nonneg (1-ε^2/2)])
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hA : 1-ε^2/2<A := by nlinarith
  have htq : t<q := lt_of_not_ge h
  have ht0 : 0 ≤ t := ht
  have hxe : inner ℝ x (e j)=x j := EuclideanSpace.inner_basisFun_real _ _ _
  have hz : inner ℝ (e j) z=0 := by
    rw [show z=x-t • e j by rfl,inner_sub_right,real_inner_smul_right,e_inner,real_inner_self_eq_norm_sq,e_norm];dsimp [t];ring
  have hd2 : d^2=1-t^2 := by
    dsimp [d,z];rw [norm_sub_sq_real,hx,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht0,e_norm,real_inner_smul_right,hxe]
    dsimp [t];ring
  have hd : 0<d := by nlinarith [norm_nonneg z,(sq_lt_sq₀ ht0 hq.le).2 htq]
  let w := d⁻¹ • z
  have hw : ‖w‖=1 := by simp [w,norm_smul,Real.norm_eq_abs,abs_of_pos hd,show ‖z‖=d by rfl,hd.ne']
  have hew : inner ℝ (e j) w=0 := by simp [w,real_inner_smul_right,hz]
  let y := q • e j+A • w
  have hy : ‖y‖=1 := by
    have l := norm_add_sq_real (q • e j) (A • w)
    rw [real_inner_smul_left,real_inner_smul_right,hew,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hq,abs_of_nonneg hA0,e_norm,hw] at l
    change ‖q • e j+A • w‖=1
    nlinarith [norm_nonneg (q • e j+A • w)]
  have hey : y j=q := by
    rw [←e_inner];change inner ℝ (e j) (q • e j+A • w)=_
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,hew,real_inner_self_eq_norm_sq,e_norm];ring
  have xsplit : x = t • e j+d • w := by dsimp [w];rw [smul_smul,mul_inv_cancel₀ hd.ne',one_smul];dsimp [z];abel
  have hxw : inner ℝ x w=d := by
    rw [xsplit,inner_add_left,real_inner_smul_left,real_inner_smul_left,hew,real_inner_self_eq_norm_sq,hw];ring
  have hxy : inner ℝ x y=q*t+A*d := by
    rw [show y=q • e j+A • w by rfl,inner_add_right,real_inner_smul_right,real_inner_smul_right,hxw,hxe]
  have hslack : 0 ≤ t*(2*A*q-t) := by
    apply mul_nonneg ht0
    nlinarith [mul_nonneg (by linarith : 0 ≤ 2*A-1) hq.le]
  have heq : (A*d)^2-(A-q*t)^2=t*(2*A*q-t) := by
    rw [mul_pow,hd2]
    linear_combination -t^2*hA2
  have hdot : A ≤ q*t+A*d := by
    have hh := sq_le_sq.mp (show (A-q*t)^2 ≤ (A*d)^2 by linarith only [heq,hslack])
    rw [abs_of_nonneg (mul_nonneg hA0 hd.le)] at hh
    linarith only [le_abs_self (A-q*t),hh]
  refine ⟨y,hy,by rw [hey,abs_of_pos hq],?_⟩
  have hdist := norm_sub_sq_real x y
  rw [←dist_eq_norm,hx,hy,hxy] at hdist
  nlinarith [dist_nonneg (x:=x) (y:=y)]

private lemma cap_net {n : ℕ} (j : Fin n) {ε q : ℝ} (he : 0<ε) (hle : ε<1)
    (hq : 0<q) (hq' : q<sineRadius ε) :
    ∃ N : Finset (E n), net N ε ∧ ∀ y ∈ N,q ≤ |y j| := by
  classical
  let S := Metric.sphere (0:E n) 1
  let C := {y : E n | ‖y‖=1 ∧ q ≤ |y j|}
  have cover : S ⊆ ⋃ y : C,Metric.ball (y:E n) ε := by
    intro x hx
    have hx' : ‖x‖=1 := by simpa [S] using hx
    by_cases hp : 0 ≤ x j
    · obtain ⟨y,hy,hc,hd⟩ := cap_point_positive j he hle hq hq' x hx' hp
      exact mem_iUnion.mpr ⟨⟨y,hy,hc⟩,hd⟩
    · obtain ⟨y,hy,hc,hd⟩ := cap_point_positive j he hle hq hq' (-x) (by simpa using hx') (by change 0 ≤ -(x j);linarith)
      refine mem_iUnion.mpr ⟨⟨-y,by simpa using hy,by simpa using hc⟩,?_⟩
      change dist x (-y)<ε
      simpa only [dist_neg_neg,neg_neg] using (show dist (- -x) (-y)<ε by rwa [dist_neg_neg])
  obtain ⟨F,hF⟩ := (isCompact_sphere (0:E n) 1).elim_finite_subcover (fun y : C => Metric.ball (y:E n) ε) (fun _ => Metric.isOpen_ball) cover
  let N := F.image (fun y : C => (y:E n))
  refine ⟨N,⟨?_,?_⟩,?_⟩
  · intro y hy;obtain ⟨u,_,rfl⟩ := mem_image.mp hy;exact u.prop.1
  · intro x hx
    obtain ⟨y,hy⟩ := mem_iUnion.mp (hF (show x∈S by simpa [S] using hx))
    obtain ⟨hm,hd⟩ := mem_iUnion.mp hy
    exact ⟨y,mem_image.mpr ⟨y,hm,rfl⟩,hd.le⟩
  · intro y hy;obtain ⟨u,_,rfl⟩ := mem_image.mp hy;exact u.prop.2
end OMA.S_mo_258803
namespace OMA.S_mo_258803
open Finset Set
private lemma ones_ok {n : ℕ} (j : Fin n) {ε : ℝ} (he : 0<ε) (hle : ε<1) :
    (n:ℝ)∈traceValues n ε := by
  have hv := (rad_props he hle).1
  obtain ⟨N,hN,_⟩ := cap_net j he hle (q:=sineRadius ε/2) (by positivity) (by linarith)
  refine ⟨fun _ => 1,⟨by intros;norm_num,N,hN,?_⟩,by simp⟩
  intro y hy
  have : diagonalAction (fun _ => 1) y=y := by ext i;change 1*y i=y i;ring
  rw [this,hN.1 y hy]

private lemma rank_one {n : ℕ} (j : Fin n) {ε R : ℝ} (he : 0<ε) (hle : ε<1)
    (hR : 1/sineRadius ε<R) :
    ∃ s : Fin n → ℝ, feasible ε s ∧ (∑ i,s i)=R ∧ (∑ i,(s i)^2)=R^2 := by
  classical
  have hv := (rad_props he hle).1
  have hpos : 0<R := (one_div_pos.mpr hv).trans hR
  have hh : 1/R<sineRadius ε := (div_lt_iff₀ hpos).2 (by rw [mul_comm];exact (div_lt_iff₀ hv).1 hR)
  obtain ⟨N,hN,hq⟩ := cap_net j he hle (one_div_pos.mpr hpos) hh
  let s : Fin n → ℝ := Pi.single j R
  refine ⟨s,⟨?_,N,hN,?_⟩,?_,?_⟩
  · intro i;simp [s,Pi.single_apply];split <;> positivity
  · intro y hy
    have hd : diagonalAction s y=(R*y j) • e j := by
      ext i
      change s i*y i=(R*y j)*(e j i)
      by_cases h : i=j <;> simp [s,e,EuclideanSpace.basisFun_apply,PiLp.single_apply,h]
    rw [hd,norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos hpos,e_norm,mul_one,mul_comm]
    exact (div_le_iff₀ hpos).mp (hq y hy)
  · simp [s,Pi.single_apply]
  · simp [s,Pi.single_apply,ite_pow]

private theorem trace_inf {n : ℕ} (hn : 0<n) {ε : ℝ} (he : 0<ε) (hle : ε<1) :
    IsGLB (traceValues n ε) (min (n:ℝ) (1/sineRadius ε)) := by
  constructor
  · intro S hS;exact lower_bound hn he hle hS
  · intro a ha
    apply le_min (ha (ones_ok (⟨0,hn⟩ : Fin n) he hle))
    by_contra! hh
    obtain ⟨R,hR,hRa⟩ := exists_between hh
    obtain ⟨s,hs,h,_⟩ := rank_one (⟨0,hn⟩ : Fin n) he hle hR
    exact (not_le_of_gt hRa) (ha (show R∈traceValues n ε from ⟨s,hs,h⟩))
end OMA.S_mo_258803
namespace OMA.S_mo_258803
open Finset Matrix
private lemma gram_frame {n : ℕ} (T : Mat n) :
    ∃ (s : Fin n → ℝ) (V : E n ≃ₗᵢ[ℝ] E n), (∀ i,0 ≤ s i) ∧
      nuclear T=∑ i,s i ∧ ∀ x, ‖T.toEuclideanLin x‖=‖diagonalAction s (V x)‖ := by
  let H := Matrix.isHermitian_conjTranspose_mul_self T
  let B := H.eigenvectorBasis
  let s : Fin n → ℝ := fun i => Real.sqrt (H.eigenvalues i)
  have hs (i : Fin n) : (s i)^2=H.eigenvalues i := Real.sq_sqrt (Matrix.eigenvalues_conjTranspose_mul_self_nonneg T i)
  have eig (i : Fin n) : (Tᴴ*T).toEuclideanLin (B i)=H.eigenvalues i • B i := by
    apply (WithLp.ofLp_injective 2);exact H.mulVec_eigenvectorBasis i
  refine ⟨s,B.repr,fun _ => Real.sqrt_nonneg _,?_,?_⟩
  · unfold nuclear
    rw [H.roots_charpoly_eq_eigenvalues,Multiset.map_map]
    rfl
  · intro x
    have hc (i : Fin n) : B.repr ((Tᴴ*T).toEuclideanLin x) i=H.eigenvalues i*(B.repr x i) := by
      rw [B.repr_apply_apply,B.repr_apply_apply,←(Matrix.isSymmetric_toEuclideanLin_iff.mpr H) (B i) x,eig,real_inner_smul_left]
    have hq : ‖T.toEuclideanLin x‖^2=inner ℝ x ((Tᴴ*T).toEuclideanLin x) := by
      rw [←real_inner_self_eq_norm_sq]
      change _=inner ℝ x ((Tᴴ*T).toLpLin 2 2 x)
      rw [Matrix.toLpLin_mul 2 2 2,LinearMap.comp_apply]
      change _=inner ℝ x (Tᴴ.toEuclideanLin (T.toEuclideanLin x))
      rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint,LinearMap.adjoint_inner_right]
    have hh : ‖T.toEuclideanLin x‖^2=‖diagonalAction s (B.repr x)‖^2 := by
      rw [hq,←B.repr.inner_map_map x ((Tᴴ*T).toEuclideanLin x),EuclideanSpace.inner_eq_star_dotProduct,EuclideanSpace.real_norm_sq_eq]
      apply Finset.sum_congr rfl
      intro i _
      change (B.repr ((Tᴴ*T).toEuclideanLin x) i)*(B.repr x i)=(s i*B.repr x i)^2
      rw [hc,mul_pow,hs];ring
    nlinarith only [hh,norm_nonneg (T.toEuclideanLin x),norm_nonneg (diagonalAction s (B.repr x))]

private lemma diag_info {n : ℕ} (s : Fin n→ℝ) (hs : ∀ i,0 ≤ s i) :
    nuclear (Matrix.diagonal s)=∑ i,s i ∧ frobeniusSq (Matrix.diagonal s)=∑ i,(s i)^2 ∧
    ∀ x : E n, (Matrix.diagonal s).toEuclideanLin x=diagonalAction s x := by
  have hg : (Matrix.diagonal s)ᴴ*(Matrix.diagonal s)=Matrix.diagonal (fun i => (s i)^2) := by
    simp [Matrix.diagonal_mul_diagonal,pow_two]
  refine ⟨?_,?_,?_⟩
  · rw [nuclear,hg,Matrix.charpoly_diagonal,Polynomial.roots_prod]
    · simp only [Polynomial.roots_X_sub_C,Multiset.bind_singleton,Multiset.map_map]
      change (∑ i,Real.sqrt ((s i)^2))=∑ i,s i
      simp [Real.sqrt_sq,hs]
    · exact Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _
  · rw [frobeniusSq,hg,Matrix.trace_diagonal]
  · intro x;ext i;change (Matrix.diagonal s *ᵥ x.ofLp) i=s i*x i
    rw [Matrix.mulVec_diagonal]

private lemma matrix_values (n : ℕ) (ε : ℝ) : matrixValues n ε=traceValues n ε := by
  classical
  ext S
  constructor
  · rintro ⟨T,⟨N,hN,hpass⟩,rfl⟩
    obtain ⟨s,V,hs,hn,hv⟩ := gram_frame T
    refine ⟨s,⟨hs,N.image V,⟨?_,?_⟩,?_⟩,hn.symm⟩
    · intro y hy;obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy;rw [V.norm_map,hN.1 x hx]
    · intro x hx
      obtain ⟨y,hy,hd⟩ := hN.2 (V.symm x) (by simpa using hx)
      refine ⟨V y,Finset.mem_image_of_mem _ hy,?_⟩
      simpa using (V.dist_map (V.symm x) y).le.trans hd
    · intro y hy;obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy;rw [←hv];exact hpass x hx
  · rintro ⟨s,⟨hs,N,hN,hpass⟩,rfl⟩
    obtain ⟨hn,_,hact⟩ := diag_info s hs
    exact ⟨Matrix.diagonal s,⟨N,hN,fun y hy => hact y ▸ hpass y hy⟩,hn⟩
end OMA.S_mo_258803
namespace OMA.S_mo_258803
open Finset Matrix
private lemma nuc_sq {n : ℕ} (T : Mat n) : 0 ≤ nuclear T ∧ frobeniusSq T ≤ (nuclear T)^2 := by
  let H := Matrix.isHermitian_conjTranspose_mul_self T
  let s : Fin n → ℝ := fun i => Real.sqrt (H.eigenvalues i)
  have hs (i : Fin n) : (s i)^2=H.eigenvalues i := Real.sq_sqrt (Matrix.eigenvalues_conjTranspose_mul_self_nonneg T i)
  have hn : nuclear T=∑ i,s i := by rw [nuclear,H.roots_charpoly_eq_eigenvalues,Multiset.map_map];rfl
  rw [hn]
  constructor
  · exact sum_nonneg fun i _ => Real.sqrt_nonneg _
  · change (Tᴴ*T).trace ≤ _
    rw [H.trace_eq_sum_eigenvalues]
    have hh := Finset.sum_sq_le_sq_sum_of_nonneg (s:=Finset.univ) (f:=s) (fun i _ => Real.sqrt_nonneg _)
    simpa only [hs,RCLike.ofReal_real_eq_id,id_eq] using hh

private lemma conditioned {n : ℕ} (hn : 0<n) {ε : ℝ} (he : 0<ε) (hle : ε<1)
    (hsize : 1/sineRadius ε<Real.sqrt n) :
    IsLeast {S : ℝ | ∃ T : Mat n, matrixPass ε T ∧ (n:ℝ) ≤ frobeniusSq T ∧ nuclear T=S} (Real.sqrt n) := by
  constructor
  · obtain ⟨s,⟨hs,N,hN,hpass⟩,htrace,hfro⟩ := rank_one (⟨0,hn⟩ : Fin n) he hle hsize
    obtain ⟨h1,h2,h3⟩ := diag_info s hs
    exact ⟨Matrix.diagonal s,⟨N,hN,fun y hy => h3 y ▸ hpass y hy⟩,by rw [h2,hfro,Real.sq_sqrt (by positivity)],h1.trans htrace⟩
  · rintro S ⟨T,_,hf,rfl⟩
    obtain ⟨hp,h⟩ := nuc_sq T
    exact (Real.sqrt_le_iff.mpr ⟨hp,hf.trans h⟩)

end OMA.S_mo_258803
namespace OMA.S_mo_258803
private theorem solution : type_of% @main := by
  intro n hn ε he hle
  refine ⟨?_,conditioned hn he hle⟩
  rw [matrix_values]
  exact trace_inf hn he hle
end OMA.S_mo_258803
theorem OMA.solution : type_of% @OMA.S_mo_258803.main := OMA.S_mo_258803.solution
