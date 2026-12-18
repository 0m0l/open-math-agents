import OMAStatements.S_mo_457206

open Filter Set Metric Topology
namespace OMA.ModalGluingPreparation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

lemma kernel_modal_gluing (C N P : E →L[ℂ] E) (Φ : E→ℝ) (hΦ : Continuous Φ)
    (hPC : P.comp C=0) (hP : ∀v : E,C v=0 → P v=v)
    (hfast : ∀(ζ : ℂ) (v : E),‖v‖=1 → C v=ζ • v → ζ≠0 → 0<Φ v)
    (hslow : ∀(μ : ℂ) (v : E),‖v‖=1 → C v=0 → P (N v)=μ • v → 0<Φ v) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,∀(ζ : ℂ) (v : E),‖v‖=1 →
      C v+(ε : ℂ) • N v=ζ • v → 0<Φ v := by
  classical
  let R : ℝ := ‖C‖+‖N‖
  let X := E × (ℂ × (ℝ × ℂ))
  let K : Set X := sphere 0 1 ×ˢ (closedBall 0 R ×ˢ (Icc 0 1 ×ˢ closedBall 0 1))
  have hK : IsCompact K := (isCompact_sphere 0 1).prod
    ((isCompact_closedBall 0 R).prod (isCompact_Icc.prod (isCompact_closedBall 0 1)))
  let F : Set (ℝ × X) := {y | C y.2.1+(y.1 : ℂ) • N y.2.1=y.2.2.1 • y.2.1 ∧
    y.2.2.2.2 • P y.2.1=(y.2.2.2.1 : ℂ) • P (N y.2.1) ∧
    y.2.2.2.1+‖y.2.2.2.2‖=1 ∧ Φ y.2.1≤0}
  have hF : IsClosed F := by
    dsimp only [F,X]
    apply IsClosed.inter
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    · apply IsClosed.inter
      · exact isClosed_eq (by fun_prop) (by fun_prop)
      · exact (isClosed_eq (by fun_prop) continuous_const).inter
          (isClosed_le (hΦ.comp (continuous_fst.comp continuous_snd)) continuous_const)
  let bad : Set (ℝ × X) := (Icc 0 1 ×ˢ K) ∩ F
  have hbad : IsCompact bad := (isCompact_Icc.prod hK).inter_right hF
  have hzero : (0 : ℝ)∉Prod.fst '' bad := by
    rintro ⟨⟨ε,v,ζ,s,r⟩,⟨⟨hε,hv,hζ,hs,hr⟩,he,hp,hsr,hvbad⟩,hεzero⟩
    change ε=0 at hεzero
    subst ε
    have hvnorm : ‖v‖=1 := by simpa only [mem_sphere_zero_iff_norm] using hv
    have he' : C v=ζ • v := by simpa only [Complex.ofReal_zero,zero_smul,add_zero] using he
    by_cases hζzero : ζ=0
    · have hCv : C v=0 := by simpa only [hζzero,zero_smul] using he'
      have hPv := hP v hCv
      rw [hPv] at hp
      have hsz : s≠0 := by
        intro hsz
        have hrzero : r=0 := by
          have hrnorm := congrArg norm hp
          simp only [hsz,Complex.ofReal_zero,zero_smul,norm_zero,norm_smul,hvnorm,mul_one] at hrnorm
          exact norm_eq_zero.mp hrnorm
        simp only [hsz,hrzero,norm_zero,zero_add] at hsr
        norm_num at hsr
      have hcomp : P (N v)=((s : ℂ)⁻¹*r) • v := by
        have hszc : (s : ℂ)≠0 := by exact_mod_cast hsz
        apply_fun (fun w : E => (s : ℂ)⁻¹ • w) at hp
        simpa only [smul_smul,inv_mul_cancel₀ hszc,one_smul] using hp.symm
      exact (not_lt_of_ge hvbad) (hslow _ v hvnorm hCv hcomp)
    · exact (not_lt_of_ge hvbad) (hfast ζ v hvnorm he' hζzero)
  have hevent : ∀ᶠ ε : ℝ in 𝓝 0,ε∉Prod.fst '' bad :=
    (hbad.image continuous_fst).isClosed.isOpen_compl.mem_nhds hzero
  filter_upwards [hevent.filter_mono nhdsWithin_le_nhds,
    (show ∀ᶠ ε : ℝ in 𝓝[>] 0,0<ε from self_mem_nhdsWithin),(eventually_lt_nhds (by norm_num : (0 : ℝ)<1)).filter_mono nhdsWithin_le_nhds]
    with ε hεbad hεpos hεlt ζ v hvnorm he
  by_contra hΦpos
  have hε : 0<ε := hεpos
  have hden : 0<ε+‖ζ‖ := add_pos_of_pos_of_nonneg hε (norm_nonneg _)
  let s : ℝ := ε/(ε+‖ζ‖)
  let r : ℂ := ζ/(ε+‖ζ‖ : ℝ)
  have hPCv : P (C v)=0 := by
    have hh := congrArg (fun T : E →L[ℂ] E => T v) hPC
    exact hh
  have hp : r • P v=(s : ℂ) • P (N v) := by
    have hh := congrArg P he
    simp only [map_add,map_smul,hPCv,zero_add] at hh
    apply_fun (fun w : E => ((ε+‖ζ‖ : ℝ) : ℂ)⁻¹ • w) at hh
    simpa only [s,r,div_eq_mul_inv,smul_smul,Complex.ofReal_div,Complex.ofReal_add,
      Complex.ofReal_inv,Complex.ofReal_mul,mul_comm] using hh.symm
  have hs : s∈Icc (0 : ℝ) 1 := ⟨le_of_lt (div_pos hε hden),
    (div_le_one hden).mpr (by linarith [norm_nonneg ζ])⟩
  have hrnorm : ‖r‖=‖ζ‖/(ε+‖ζ‖) := by
    simp only [r,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hden]
  have hsr : s+‖r‖=1 := by rw [hrnorm,← add_div];exact div_self hden.ne'
  have hr : r∈closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff]
    linarith [hs.1]
  have hζ : ζ∈closedBall (0 : ℂ) R := by
    rw [mem_closedBall_zero_iff]
    have hh : ‖ζ‖=‖ζ • v‖ := by rw [norm_smul,hvnorm,mul_one]
    rw [hh,← he]
    calc
      ‖C v+(ε : ℂ) • N v‖≤‖C v‖+‖(ε : ℂ) • N v‖ := norm_add_le _ _
      _≤‖C‖*‖v‖+‖(ε : ℂ)‖*(‖N‖*‖v‖) := by
        rw [norm_smul]
        gcongr
        · exact C.le_opNorm v
        · exact N.le_opNorm v
      _≤R := by
        simp only [hvnorm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hε]
        dsimp [R]
        nlinarith [norm_nonneg N]
  apply hεbad
  refine ⟨(ε,v,ζ,s,r),?_,rfl⟩
  refine ⟨⟨⟨hε.le,hεlt.le⟩,?_,hζ,hs,hr⟩,he,hp,hsr,le_of_not_gt hΦpos⟩
  simpa only [mem_sphere_zero_iff_norm] using hvnorm
end OMA.ModalGluingPreparation
namespace OMA.GyroTwoModePreparation
lemma generalized_skew_pair_positive (p q r a b c : ℝ)
    (hr : 0 < r) (hdet : 0 < p*r-q^2) (htrace : 0 < r*a-2*q*b+p*c)
    (x y ζ : ℂ) (hv : x ≠ 0 ∨ y ≠ 0)
    (h₀ : ζ*x = (q:ℂ)*x+(r:ℂ)*y)
    (h₁ : ζ*y = -(p:ℂ)*x-(q:ℂ)*y) :
    0 < a * Complex.normSq x + 2*b*(star x*y).re + c*Complex.normSq y := by
  have hr0 : (r:ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hr)
  have hx : x ≠ 0 := by
    intro hx0
    have hy0 : y = 0 := by
      have heq : (r:ℂ)*y = 0 := by simpa [hx0] using h₀.symm
      exact (mul_eq_zero.mp heq).resolve_left hr0
    exact hv.elim (fun h => h hx0) (fun h => h hy0)
  have hcharprod : x * (ζ^2+(p:ℂ)*(r:ℂ)-(q:ℂ)^2) = 0 := by
    linear_combination (ζ+(q:ℂ))*h₀+(r:ℂ)*h₁
  have hchar : ζ^2+(p:ℂ)*(r:ℂ)-(q:ℂ)^2 = 0 :=
    (mul_eq_zero.mp hcharprod).resolve_left hx
  have hre := congrArg Complex.re hchar
  have him := congrArg Complex.im hchar
  norm_num [pow_two, Complex.mul_re, Complex.mul_im] at hre him
  have him0 : ζ.im ≠ 0 := by
    intro hz
    rw [hz] at hre
    nlinarith [sq_nonneg ζ.re]
  have hζre : ζ.re = 0 := by
    rcases mul_eq_zero.mp (show ζ.re*ζ.im = 0 by nlinarith [him]) with h | h
    · exact h
    · exact (him0 h).elim
  have hζsq : ζ.im^2 = p*r-q^2 := by nlinarith [hre]
  have h0re := congrArg Complex.re h₀
  have h0im := congrArg Complex.im h₀
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, Complex.add_im, zero_mul, sub_zero, zero_add, add_zero, hζre] at h0re h0im
  have hcross : r*(star x*y).re = -q*Complex.normSq x := by
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.normSq_apply]
    linear_combination -x.re*h0re-x.im*h0im
  have hryre : r*y.re = -ζ.im*x.im-q*x.re := by linarith [h0re]
  have hryim : r*y.im = ζ.im*x.re-q*x.im := by linarith [h0im]
  have hnorm : r^2*Complex.normSq y = p*r*Complex.normSq x := by
    calc
      _ = (r*y.re)^2+(r*y.im)^2 := by simp only [Complex.normSq_apply]; ring
      _ = (ζ.im^2+q^2)*Complex.normSq x := by
        rw [hryre,hryim]
        simp only [Complex.normSq_apply]
        ring
      _ = _ := by rw [hζsq]; ring
  have hnorm' : r*Complex.normSq y = p*Complex.normSq x := by
    nlinarith [hnorm]
  have hidentity : r*(a*Complex.normSq x+2*b*(star x*y).re+c*Complex.normSq y) =
      (r*a-2*q*b+p*c)*Complex.normSq x := by
    linear_combination 2*b*hcross+c*hnorm'
  have hxpos : 0 < Complex.normSq x := Complex.normSq_pos.mpr hx
  have hpos := mul_pos htrace hxpos
  nlinarith [hidentity]
end OMA.GyroTwoModePreparation

namespace OMA.GyroModalPreparation
open Matrix
def quadratic [Fintype ι] (D : Matrix ι ι ℝ) (v : ι→ℂ) : ℝ :=
  (star v ⬝ᵥ (D.map (fun r => (r : ℂ)) *ᵥ v)).re
def planeRotation : Matrix (Fin 2) (Fin 2) ℝ := !![0,1;-1,0]
lemma plane_modal_positive (F E : Matrix (Fin 2) (Fin 2) ℝ)
    (hF : F.PosDef) (hE : E.transpose=E) (htrace : 0<Matrix.trace (F⁻¹*E))
    (ζ : ℂ) (v : Fin 2→ℂ) (hv : v≠0)
    (heig : ((planeRotation*F).map (fun r => (r : ℂ))) *ᵥ v=ζ • v) :
    0<quadratic E v := by
  have hFs : F.transpose=F := by
    simpa only [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial] using hF.isHermitian
  have hF10 : F 1 0=F 0 1 := congrArg (fun M => M 0 1) hFs
  have hE10 : E 1 0=E 0 1 := congrArg (fun M => M 0 1) hE
  have hdet : 0<F 0 0*F 1 1-(F 0 1)^2 := by
    simpa only [Matrix.det_fin_two,hF10,pow_two] using hF.det_pos
  have htrid : Matrix.trace (F⁻¹*E)*F.det=
      F 1 1*E 0 0-2*F 0 1*E 0 1+F 0 0*E 1 1 := by
    simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.adjugate_fin_two,
      Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two,Matrix.smul_apply,
      smul_eq_mul,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_fin_one,hE10,hF10]
    field_simp [hF.det_pos.ne']
    <;> ring
  have htr : 0<F 1 1*E 0 0-2*F 0 1*E 0 1+F 0 0*E 1 1 := by
    rw [←htrid]
    exact mul_pos htrace hF.det_pos
  have h₀ := congrFun heig 0
  have h₁ := congrFun heig 1
  simp [planeRotation,Matrix.mulVec,Matrix.vecMul,dotProduct,Matrix.mul_apply,Fin.sum_univ_two,hF10] at h₀ h₁
  have hv' : v 0≠0 ∨ v 1≠0 := by
    by_contra h
    push_neg at h
    apply hv
    ext i
    fin_cases i <;> simp [h]
  have hh := OMA.GyroTwoModePreparation.generalized_skew_pair_positive
    (F 0 0) (F 0 1) (F 1 1) (E 0 0) (E 0 1) (E 1 1)
    hF.diag_pos hdet htr (v 0) (v 1) ζ hv' h₀.symm (by linear_combination -h₁)
  convert hh using 1
  simp [quadratic,Matrix.mulVec,dotProduct,Fin.sum_univ_two,hE10,
    Complex.mul_re,Complex.mul_im,Complex.normSq_apply,Complex.star_def]
  <;> ring
lemma quadratic_congruence {ι κ : Type*} [Fintype ι] [Fintype κ]
    (D : Matrix ι ι ℝ) (A : Matrix ι κ ℝ) (v : κ→ℂ) :
    quadratic (A.transpose*D*A) v=quadratic D (A.map (fun r => (r : ℂ)) *ᵥ v) := by
  let Ac := A.map (fun r => (r : ℂ))
  let Dc := D.map (fun r => (r : ℂ))
  have hstar : Ac.conjTranspose=A.transpose.map (fun r => (r : ℂ)) := by
    ext i j
    simp [Ac,Matrix.conjTranspose_apply]
  unfold quadratic
  have hmap : (A.transpose*D*A).map (fun r => (r : ℂ))=
      A.transpose.map (fun r => (r : ℂ))*Dc*Ac := by
    change (A.transpose*D*A).map Complex.ofRealHom=
      A.transpose.map Complex.ofRealHom*D.map Complex.ofRealHom*A.map Complex.ofRealHom
    simp only [Matrix.map_mul]
  rw [hmap]
  congr 1
  rw [star_mulVec,← dotProduct_mulVec,hstar]
  simp only [Matrix.mulVec_mulVec,Dc,Ac,Matrix.mul_assoc]
end OMA.GyroModalPreparation

namespace OMA.GyroModalPreparation
open Matrix Filter
open scoped Topology
noncomputable def operator {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℂ) : (κ→ℂ) →L[ℂ] (ι→ℂ) := A.mulVecLin.toContinuousLinearMap
@[simp] lemma operator_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℂ) (v : κ→ℂ) : operator A v=A *ᵥ v := rfl
lemma continuous_quadratic {ι : Type*} [Fintype ι] (D : Matrix ι ι ℝ) :
    Continuous (quadratic D) := by
  unfold quadratic Matrix.mulVec dotProduct
  fun_prop
lemma matrix_kernel_modal_gluing {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C N P : Matrix ι ι ℂ) (D : Matrix ι ι ℝ)
    (hPC : P*C=0)
    (hP : ∀v,C *ᵥ v=0→P *ᵥ v=v)
    (hfast : ∀(ζ : ℂ) (v : ι→ℂ),‖v‖=1→C *ᵥ v=ζ • v→ζ≠0→0<quadratic D v)
    (hslow : ∀(μ : ℂ) (v : ι→ℂ),‖v‖=1→C *ᵥ v=0→P *ᵥ (N *ᵥ v)=μ • v→0<quadratic D v) :
    ∀ᶠε : ℝ in 𝓝[>] 0,∀(ζ : ℂ) (v : ι→ℂ),‖v‖=1→
      C *ᵥ v+(ε : ℂ) • (N *ᵥ v)=ζ • v→0<quadratic D v := by
  apply OMA.ModalGluingPreparation.kernel_modal_gluing
    (operator C) (operator N) (operator P) (quadratic D) (continuous_quadratic D)
  · ext v i
    change (P *ᵥ (C *ᵥ v)) i=0
    rw [Matrix.mulVec_mulVec,hPC,Matrix.zero_mulVec]
    rfl
  · exact hP
  · exact hfast
  · exact hslow
end OMA.GyroModalPreparation

namespace OMA.GyroModalPreparation
open Matrix
noncomputable def complexify {ι κ : Type*} (A : Matrix ι κ ℝ) : Matrix ι κ ℂ :=
  A.map (fun r => (r : ℂ))
lemma complexify_mul {ι κ ν : Type*} [Fintype κ]
    (A : Matrix ι κ ℝ) (B : Matrix κ ν ℝ) :
    complexify (A*B)=complexify A*complexify B := by
  change (A*B).map Complex.ofRealHom=A.map Complex.ofRealHom*B.map Complex.ofRealHom
  exact Matrix.map_mul
@[simp] lemma complexify_one {ι : Type*} [DecidableEq ι] :
    complexify (1 : Matrix ι ι ℝ)=1 := by
  ext i j
  by_cases h : i=j <;> simp [complexify,Matrix.one_apply,h]
lemma fast_factor_modal_positive {ι : Type*} [Fintype ι]
    (A : Matrix ι (Fin 2) ℝ) (B L : Matrix (Fin 2) ι ℝ)
    (hLA : L*A=1) (hF : (B*A).PosDef)
    (D : Matrix ι ι ℝ) (hD : D.transpose=D)
    (htr : 0<Matrix.trace ((B*A)⁻¹*(A.transpose*D*A)))
    (ζ : ℂ) (v : ι→ℂ) (hv : v≠0) (hζ : ζ≠0)
    (heig : complexify (A*planeRotation*B) *ᵥ v=ζ • v) :
    0<quadratic D v := by
  have hAinj : Function.Injective (complexify A).mulVec := by
    intro x y h
    have hh := congrArg (fun w => complexify L *ᵥ w) h
    rwa [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,←complexify_mul,hLA,
      complexify_one,Matrix.one_mulVec,Matrix.one_mulVec] at hh
  let w := ζ⁻¹ • (complexify planeRotation *ᵥ (complexify B *ᵥ v))
  have hwrep : complexify A *ᵥ w=v := by
    dsimp only [w]
    rw [Matrix.mulVec_smul,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,
      ←complexify_mul,←complexify_mul,heig,smul_smul,inv_mul_cancel₀ hζ,one_smul]
  have hw : w≠0 := by
    intro hz
    rw [hz,Matrix.mulVec_zero] at hwrep
    exact hv hwrep.symm
  have hmode : complexify (planeRotation*(B*A)) *ᵥ w=ζ • w := by
    apply hAinj
    calc
      _=complexify (A*planeRotation*B) *ᵥ (complexify A *ᵥ w) := by
        simp only [complexify_mul,Matrix.mulVec_mulVec,Matrix.mul_assoc]
      _=ζ • (complexify A *ᵥ w) := by rw [hwrep,heig]
      _=complexify A *ᵥ (ζ • w) := (Matrix.mulVec_smul _ _ _).symm
  have hE : (A.transpose*D*A).transpose=A.transpose*D*A := by
    rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,hD]
    simp only [Matrix.mul_assoc]
  have hp := plane_modal_positive (B*A) (A.transpose*D*A) hF hE htr ζ w hw hmode
  rw [quadratic_congruence] at hp
  change 0<quadratic D (complexify A *ᵥ w) at hp
  rwa [hwrep] at hp
end OMA.GyroModalPreparation

namespace OMA.GyroModalPreparation
open Matrix
lemma subspace_modal_positive {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (W : Matrix ι κ ℝ) (L : Matrix κ ι ℝ) (hLW : L*W=1)
    (T : Matrix κ κ ℂ) (D : Matrix ι ι ℝ)
    (hresidual : ∀(μ : ℂ) (ξ : κ→ℂ),ξ≠0→T *ᵥ ξ=μ • ξ→
      0<quadratic (W.transpose*D*W) ξ)
    (μ : ℂ) (v : ι→ℂ) (hv : v≠0)
    (hrep : complexify W *ᵥ (complexify L *ᵥ v)=v)
    (hmode : complexify W *ᵥ (T *ᵥ (complexify L *ᵥ v))=μ • v) :
    0<quadratic D v := by
  let ξ := complexify L *ᵥ v
  have hξ : ξ≠0 := by
    intro hz
    change complexify W *ᵥ ξ=v at hrep
    rw [hz,Matrix.mulVec_zero] at hrep
    exact hv hrep.symm
  have hξmode : T *ᵥ ξ=μ • ξ := by
    have hh := congrArg (fun z => complexify L *ᵥ z) hmode
    change complexify L *ᵥ (complexify W *ᵥ (T *ᵥ ξ))=
      complexify L *ᵥ (μ • v) at hh
    rwa [Matrix.mulVec_mulVec,←complexify_mul,hLW,complexify_one,
      Matrix.one_mulVec,Matrix.mulVec_smul] at hh
  have hp := hresidual μ ξ hξ hξmode
  rw [quadratic_congruence] at hp
  change 0<quadratic D (complexify W *ᵥ ξ) at hp
  exact hrep ▸ hp
end OMA.GyroModalPreparation

namespace OMA.GyroModalPreparation
open Matrix
lemma quadratic_smul {ι : Type*} [Fintype ι]
    (D : Matrix ι ι ℝ) (c : ℂ) (v : ι→ℂ) :
    quadratic D (c • v)=Complex.normSq c*quadratic D v := by
  unfold quadratic
  rw [star_smul,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul]
  simp only [smul_eq_mul]
  have hc : star c*c=(Complex.normSq c : ℂ) := Complex.normSq_eq_conj_mul_self.symm
  rw [←mul_assoc,hc]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
lemma positive_mode_of_unit {ι : Type*} [Fintype ι]
    (C : Matrix ι ι ℂ) (D : Matrix ι ι ℝ)
    (hunit : ∀(ζ : ℂ) (v : ι→ℂ),‖v‖=1→C *ᵥ v=ζ • v→0<quadratic D v)
    (ζ : ℂ) (v : ι→ℂ) (hv : v≠0) (heig : C *ᵥ v=ζ • v) :
    0<quadratic D v := by
  let c : ℂ := ((‖v‖ : ℝ) : ℂ)⁻¹
  have hvn : ‖v‖≠0 := norm_ne_zero_iff.mpr hv
  have hc : c≠0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hvn)
  have hw : ‖c • v‖=1 := by
    rw [norm_smul]
    dsimp only [c]
    rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg v),inv_mul_cancel₀ hvn]
  have hmode : C *ᵥ (c • v)=ζ • (c • v) := by
    rw [Matrix.mulVec_smul,heig,smul_comm]
  have hp := hunit ζ (c • v) hw hmode
  rw [quadratic_smul] at hp
  exact (mul_pos_iff_of_pos_left (Complex.normSq_pos.mpr hc)).mp hp
end OMA.GyroModalPreparation

namespace OMA.GyroModalPreparation
open Matrix
lemma complexify_add {ι κ : Type*} (A B : Matrix ι κ ℝ) :
    complexify (A+B)=complexify A+complexify B := by
  ext i j
  simp [complexify]
lemma complexify_injective_of_left_inverse {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℝ) (L : Matrix κ ι ℝ) (hLA : L*A=1) :
    Function.Injective (complexify A).mulVec := by
  intro x y h
  have hh := congrArg (fun z => complexify L *ᵥ z) h
  rwa [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,←complexify_mul,hLA,
    complexify_one,Matrix.one_mulVec,Matrix.one_mulVec] at hh
lemma planeRotation_transpose_mul : planeRotation.transpose*planeRotation=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [planeRotation,Matrix.mul_apply,Fin.sum_univ_two]
lemma fast_factor_kernel_iff {ι : Type*} [Fintype ι]
    (A : Matrix ι (Fin 2) ℝ) (B L : Matrix (Fin 2) ι ℝ)
    (hLA : L*A=1) (v : ι→ℂ) :
    complexify (A*planeRotation*B) *ᵥ v=0 ↔complexify B *ᵥ v=0 := by
  have hAinj := complexify_injective_of_left_inverse A L hLA
  have hJinj := complexify_injective_of_left_inverse planeRotation planeRotation.transpose
    planeRotation_transpose_mul
  constructor
  · intro h
    apply hJinj
    apply hAinj
    simpa only [complexify_mul,Matrix.mulVec_mulVec,Matrix.mulVec_zero,Matrix.mul_assoc] using h
  · intro h
    simp only [complexify_mul,←Matrix.mulVec_mulVec,h,Matrix.mulVec_zero]
lemma complementary_kernel_representation {ι κ ν : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype ν]
    (U : Matrix ι κ ℝ) (W : Matrix ι ν ℝ)
    (hcomplete : W*W.transpose+U*U.transpose=1)
    (v : ι→ℂ) (hUv : complexify U.transpose *ᵥ v=0) :
    complexify W *ᵥ (complexify W.transpose *ᵥ v)=v := by
  have hh := congrArg (fun M => complexify M *ᵥ v) hcomplete
  rw [complexify_add,complexify_mul,complexify_mul,complexify_one,Matrix.add_mulVec,
    ←Matrix.mulVec_mulVec v (complexify U) (complexify U.transpose),hUv,
    Matrix.mulVec_zero,add_zero,Matrix.one_mulVec] at hh
  simpa only [Matrix.mulVec_mulVec] using hh
end OMA.GyroModalPreparation

namespace OMA.GyroModalPreparation
open Matrix Filter
open scoped Topology
@[simp] lemma complexify_zero {ι κ : Type*} : complexify (0 : Matrix ι κ ℝ)=0 := by
  ext i j
  simp [complexify]
lemma ordinary_frame_modal_gluing {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (U : Matrix ι (Fin 2) ℝ) (W : Matrix ι κ ℝ)
    (hU : U.transpose*U=1) (hW : W.transpose*W=1) (hUW : U.transpose*W=0)
    (hcomplete : W*W.transpose+U*U.transpose=1)
    (D : Matrix ι ι ℝ) (hD : D.transpose=D) (hfast : 0<Matrix.trace (U.transpose*D*U))
    (H : Matrix κ κ ℝ)
    (hresidual : ∀(ζ : ℂ) (ξ : κ→ℂ),ξ≠0→complexify H *ᵥ ξ=ζ • ξ→
      0<quadratic (W.transpose*D*W) ξ) :
    ∀ᶠε : ℝ in 𝓝[>] 0,∀(ζ : ℂ) (v : ι→ℂ),‖v‖=1→
      complexify (U*planeRotation*U.transpose) *ᵥ v+
        (ε : ℂ) • (complexify (W*H*W.transpose) *ᵥ v)=ζ • v→0<quadratic D v := by
  let C := complexify (U*planeRotation*U.transpose)
  let N := complexify (W*H*W.transpose)
  let P := complexify (W*W.transpose)
  have hWU : W.transpose*U=0 := by
    have hh := congrArg Matrix.transpose hUW
    simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_zero] using hh
  have hPC : P*C=0 := by
    rw [←complexify_mul]
    have hh : (W*W.transpose)*(U*planeRotation*U.transpose)=0 := by
      calc
        _=W*(W.transpose*U)*planeRotation*U.transpose := by simp only [Matrix.mul_assoc]
        _=0 := by rw [hWU,Matrix.mul_zero,Matrix.zero_mul,Matrix.zero_mul]
    rw [hh,complexify_zero]
  have hPN : P*N=N := by
    rw [←complexify_mul]
    congr 1
    calc
      _=W*(W.transpose*W)*H*W.transpose := by simp only [Matrix.mul_assoc]
      _=W*H*W.transpose := by rw [hW,Matrix.mul_one]
  have hrep (v : ι→ℂ) (hv : C *ᵥ v=0) :
      complexify W *ᵥ (complexify W.transpose *ᵥ v)=v := by
    apply complementary_kernel_representation U W hcomplete v
    exact (fast_factor_kernel_iff U U.transpose U.transpose hU v).mp hv
  apply matrix_kernel_modal_gluing C N P D hPC
  · intro v hv
    simpa only [P,complexify_mul,Matrix.mulVec_mulVec] using hrep v hv
  · intro ζ v hv heig hζ
    apply fast_factor_modal_positive U U.transpose U.transpose hU
      (by rw [hU];exact Matrix.PosDef.one) D hD _ ζ v _ hζ heig
    · simpa only [hU,inv_one,Matrix.one_mul] using hfast
    · intro hz
      simpa [hz] using hv
  · intro μ v hv hCv hmode
    have hvne : v≠0 := by intro hz;simpa [hz] using hv
    apply subspace_modal_positive W W.transpose hW (complexify H) D hresidual μ v hvne (hrep v hCv)
    rw [Matrix.mulVec_mulVec,hPN] at hmode
    simpa only [N,complexify_mul,←Matrix.mulVec_mulVec] using hmode
end OMA.GyroModalPreparation

namespace OMA.GyroModalPreparation
open Matrix Filter
open scoped Topology
lemma generalized_frame_modal_gluing {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (K : Matrix ι ι ℝ) (hK : K.PosDef)
    (U : Matrix ι (Fin 2) ℝ) (W : Matrix ι κ ℝ)
    (hU : U.transpose*U=1) (hW : W.transpose*W=1) (hUW : U.transpose*W=0)
    (hcomplete : W*W.transpose+U*U.transpose=1)
    (D : Matrix ι ι ℝ) (hD : D.transpose=D)
    (hfast : 0<Matrix.trace ((U.transpose*K⁻¹*U)⁻¹*(U.transpose*K⁻¹*D*K⁻¹*U)))
    (H : Matrix κ κ ℝ)
    (hresidual : ∀(ζ : ℂ) (ξ : κ→ℂ),ξ≠0→
      complexify H *ᵥ ξ=ζ • (complexify (W.transpose*K*W) *ᵥ ξ)→
      0<quadratic (W.transpose*D*W) ξ) :
    ∀ᶠε : ℝ in 𝓝[>] 0,∀(ζ : ℂ) (v : ι→ℂ),‖v‖=1→
      complexify (K⁻¹*U*planeRotation*U.transpose) *ᵥ v+
        (ε : ℂ) • (complexify (K⁻¹*W*H*W.transpose) *ᵥ v)=ζ • v→0<quadratic D v := by
  let R := K⁻¹
  let F := U.transpose*R*U
  let K₁ := W.transpose*K*W
  let C := complexify (R*U*planeRotation*U.transpose)
  let N := complexify (R*W*H*W.transpose)
  let P₀ := W*K₁⁻¹*W.transpose*K
  let P := complexify P₀
  have hKR : K*R=1 := Matrix.mul_nonsing_inv K (isUnit_iff_ne_zero.mpr hK.det_pos.ne')
  have hR : R.PosDef := hK.inv
  have hRs : R.transpose=R := by
    simpa only [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial] using hR.isHermitian
  have hUinj : Function.Injective U.mulVec := by
    intro v w h
    have hh := congrArg (fun z => U.transpose *ᵥ z) h
    simpa only [Matrix.mulVec_mulVec,hU,Matrix.one_mulVec] using hh
  have hWinj : Function.Injective W.mulVec := by
    intro v w h
    have hh := congrArg (fun z => W.transpose *ᵥ z) h
    simpa only [Matrix.mulVec_mulVec,hW,Matrix.one_mulVec] using hh
  have hF : F.PosDef := by
    simpa only [F,Matrix.conjTranspose_eq_transpose_of_trivial] using hR.conjTranspose_mul_mul_same hUinj
  have hK₁ : K₁.PosDef := by
    simpa only [K₁,Matrix.conjTranspose_eq_transpose_of_trivial] using hK.conjTranspose_mul_mul_same hWinj
  have hFinv : F⁻¹*F=1 := Matrix.nonsing_inv_mul F (isUnit_iff_ne_zero.mpr hF.det_pos.ne')
  have hK₁inv : K₁⁻¹*K₁=1 := Matrix.nonsing_inv_mul K₁ (isUnit_iff_ne_zero.mpr hK₁.det_pos.ne')
  have hK₁inv' : K₁*K₁⁻¹=1 := Matrix.mul_nonsing_inv K₁ (isUnit_iff_ne_zero.mpr hK₁.det_pos.ne')
  have hLA : (F⁻¹*U.transpose)*(R*U)=1 := by
    simpa only [F,Matrix.mul_assoc] using hFinv
  have hWU : W.transpose*U=0 := by
    have hh := congrArg Matrix.transpose hUW
    simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_zero] using hh
  have hPC : P*C=0 := by
    rw [←complexify_mul]
    have hh : P₀*(R*U*planeRotation*U.transpose)=0 := by
      calc
        _=W*K₁⁻¹*(W.transpose*(K*R)*U)*planeRotation*U.transpose := by simp only [P₀,Matrix.mul_assoc]
        _=0 := by rw [hKR,Matrix.mul_one,hWU,Matrix.mul_zero,Matrix.zero_mul,Matrix.zero_mul]
    rw [hh,complexify_zero]
  have hPN : P*N=complexify (W*K₁⁻¹*H*W.transpose) := by
    rw [←complexify_mul]
    congr 1
    calc
      _=W*K₁⁻¹*(W.transpose*(K*R)*W)*H*W.transpose := by simp only [P₀,Matrix.mul_assoc]
      _=W*K₁⁻¹*H*W.transpose := by rw [hKR,Matrix.mul_one,hW,Matrix.mul_one]
  have hPW : P₀*W=W := by
    calc
      _=W*(K₁⁻¹*K₁) := by simp only [P₀,K₁,Matrix.mul_assoc]
      _=W := by rw [hK₁inv,Matrix.mul_one]
  have hrep (v : ι→ℂ) (hv : C *ᵥ v=0) :
      complexify W *ᵥ (complexify W.transpose *ᵥ v)=v := by
    apply complementary_kernel_representation U W hcomplete v
    exact (fast_factor_kernel_iff (R*U) U.transpose (F⁻¹*U.transpose) hLA v).mp hv
  apply matrix_kernel_modal_gluing C N P D hPC
  · intro v hv
    rw [←hrep v hv,Matrix.mulVec_mulVec,←complexify_mul,hPW]
  · intro ζ v hv heig hζ
    have hvne : v≠0 := by intro hz;simpa [hz] using hv
    apply fast_factor_modal_positive (R*U) U.transpose (F⁻¹*U.transpose) hLA
      (by simpa only [F,Matrix.mul_assoc] using hF) D hD _ ζ v hvne hζ heig
    simpa only [Matrix.transpose_mul,hRs,Matrix.mul_assoc,F,R] using hfast
  · intro μ v hv hCv hmode
    have hvne : v≠0 := by intro hz;simpa [hz] using hv
    have hresT : ∀(ζ : ℂ) (ξ : κ→ℂ),ξ≠0→complexify (K₁⁻¹*H) *ᵥ ξ=ζ • ξ→
        0<quadratic (W.transpose*D*W) ξ := by
      intro ζ ξ hξ hξmode
      apply hresidual ζ ξ hξ
      have hh := congrArg (fun z => complexify K₁ *ᵥ z) hξmode
      have hprod : K₁*(K₁⁻¹*H)=H := by rw [←Matrix.mul_assoc,hK₁inv',Matrix.one_mul]
      rw [Matrix.mulVec_mulVec,←complexify_mul,hprod,Matrix.mulVec_smul] at hh
      exact hh
    apply subspace_modal_positive W W.transpose hW (complexify (K₁⁻¹*H)) D hresT μ v hvne (hrep v hCv)
    rw [Matrix.mulVec_mulVec,hPN] at hmode
    simpa only [complexify_mul,←Matrix.mulVec_mulVec] using hmode
end OMA.GyroModalPreparation

namespace OMA.GyroModalPreparation
open Matrix Filter
open scoped Topology
def modalPositive {ι : Type*} [Fintype ι]
    (K D G : Matrix ι ι ℝ) : Prop :=
  (∀(ζ : ℂ) (v : ι→ℂ),v≠0→complexify G *ᵥ v=ζ • v→0<quadratic D v) ∧
  (∀(ζ : ℂ) (v : ι→ℂ),v≠0→complexify G *ᵥ v=ζ • (complexify K *ᵥ v)→0<quadratic D v)
lemma complexify_smul {ι κ : Type*} (t : ℝ) (A : Matrix ι κ ℝ) :
    complexify (t • A)=(t : ℂ) • complexify A := by
  ext i j
  simp [complexify,Matrix.smul_apply,smul_eq_mul]
lemma planeRotation_transpose : planeRotation.transpose= -planeRotation := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [planeRotation]
lemma exists_modal_skew_from_frame {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (K : Matrix ι ι ℝ) (hK : K.PosDef)
    (U : Matrix ι (Fin 2) ℝ) (W : Matrix ι κ ℝ)
    (hU : U.transpose*U=1) (hW : W.transpose*W=1) (hUW : U.transpose*W=0)
    (hcomplete : W*W.transpose+U*U.transpose=1)
    (D : Matrix ι ι ℝ) (hD : D.transpose=D)
    (hfast : 0<Matrix.trace (U.transpose*D*U))
    (hfastK : 0<Matrix.trace ((U.transpose*K⁻¹*U)⁻¹*(U.transpose*K⁻¹*D*K⁻¹*U)))
    (H : Matrix κ κ ℝ) (hH : H.transpose= -H)
    (hresidual : modalPositive (W.transpose*K*W) (W.transpose*D*W) H) :
    ∃G : Matrix ι ι ℝ,G.transpose= -G ∧ modalPositive K D G := by
  have hord := ordinary_frame_modal_gluing U W hU hW hUW hcomplete D hD hfast H hresidual.1
  have hgen := generalized_frame_modal_gluing K hK U W hU hW hUW hcomplete D hD hfastK H hresidual.2
  have hpos : ∀ᶠε : ℝ in 𝓝[>] 0,0<ε := self_mem_nhdsWithin
  obtain ⟨ε,hεpos,hord,hgen⟩ := (hpos.and (hord.and hgen)).exists
  let G := U*planeRotation*U.transpose+ε • (W*H*W.transpose)
  have hskewU : (U*planeRotation*U.transpose).transpose= -(U*planeRotation*U.transpose) := by
    rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,planeRotation_transpose]
    simp only [Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_assoc]
  have hskewW : (W*H*W.transpose).transpose= -(W*H*W.transpose) := by
    rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,hH]
    simp only [Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_assoc]
  refine ⟨G,?_,?_,?_⟩
  · dsimp only [G]
    rw [Matrix.transpose_add,Matrix.transpose_smul,hskewU,hskewW,smul_neg,neg_add]
  · apply positive_mode_of_unit
    intro ζ v hv heig
    apply hord ζ v hv
    simpa only [G,complexify_add,complexify_smul,Matrix.add_mulVec,Matrix.smul_mulVec] using heig
  · have hgenunit : ∀(ζ : ℂ) (v : ι→ℂ),‖v‖=1→complexify (K⁻¹*G) *ᵥ v=ζ • v→
        0<quadratic D v := by
      intro ζ v hv heig
      apply hgen ζ v hv
      simpa only [G,Matrix.mul_add,Matrix.mul_smul,complexify_add,complexify_smul,
        Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.mul_assoc] using heig
    intro ζ v hv heig
    apply positive_mode_of_unit (complexify (K⁻¹*G)) D hgenunit ζ v hv
    have hh := congrArg (fun w => complexify K⁻¹ *ᵥ w) heig
    rw [Matrix.mulVec_smul,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,
      ←complexify_mul,←complexify_mul,Matrix.nonsing_inv_mul K (isUnit_iff_ne_zero.mpr hK.det_pos.ne'),
      complexify_one,Matrix.one_mulVec] at hh
    exact hh
end OMA.GyroModalPreparation

namespace OMA.GyroModalPreparation
open Matrix
lemma quadratic_fin_one (D : Matrix (Fin 1) (Fin 1) ℝ) (v : Fin 1→ℂ) :
    quadratic D v=D 0 0*Complex.normSq (v 0) := by
  simp [quadratic,Matrix.mulVec,dotProduct,Fin.sum_univ_one,Complex.mul_re,
    Complex.mul_im,Complex.normSq_apply]
  ring
lemma exists_modal_skew_one (K D : Matrix (Fin 1) (Fin 1) ℝ)
    (htr : 0<Matrix.trace D) :
    ∃G : Matrix (Fin 1) (Fin 1) ℝ,G.transpose= -G ∧ modalPositive K D G := by
  have hq (v : Fin 1→ℂ) (hv : v≠0) : 0<quadratic D v := by
    rw [quadratic_fin_one]
    have hv0 : v 0≠0 := by
      intro hz
      apply hv
      ext i
      have hi : i=0 := Subsingleton.elim _ _
      simpa only [hi,Pi.zero_apply] using hz
    exact mul_pos (by simpa only [Matrix.trace_fin_one] using htr) (Complex.normSq_pos.mpr hv0)
  refine ⟨0,by simp,?_,?_⟩ <;> intro ζ v hv heig <;> exact hq v hv
lemma exists_modal_skew_two (K D : Matrix (Fin 2) (Fin 2) ℝ) (hK : K.PosDef)
    (hD : D.transpose=D) (htr : 0<Matrix.trace D) (hT : 0<Matrix.trace (K⁻¹*D)) :
    ∃G : Matrix (Fin 2) (Fin 2) ℝ,G.transpose= -G ∧ modalPositive K D G := by
  have hKunit := isUnit_iff_ne_zero.mpr hK.det_pos.ne'
  have hKR := Matrix.mul_nonsing_inv K hKunit
  have hRK := Matrix.nonsing_inv_mul K hKunit
  have hRs : (K⁻¹).transpose=K⁻¹ := by
    simpa only [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial] using hK.inv.isHermitian
  have hJinj := complexify_injective_of_left_inverse planeRotation planeRotation.transpose planeRotation_transpose_mul
  refine ⟨planeRotation,planeRotation_transpose,?_,?_⟩
  · intro ζ v hv heig
    have htI : 0<Matrix.trace ((1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹*D) := by
      simpa only [inv_one,Matrix.one_mul] using htr
    exact plane_modal_positive 1 D Matrix.PosDef.one hD htI ζ v hv
      (by simpa only [Matrix.mul_one,complexify] using heig)
  · intro ζ v hv heig
    have hζ : ζ≠0 := by
      intro hz
      apply hv
      apply hJinj
      simpa only [hz,zero_smul,Matrix.mulVec_zero] using heig
    have hmode : complexify (K⁻¹*planeRotation) *ᵥ v=ζ • v := by
      have hh := congrArg (fun w => complexify K⁻¹ *ᵥ w) heig
      rw [Matrix.mulVec_smul,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,
        ←complexify_mul,←complexify_mul,hRK,complexify_one,Matrix.one_mulVec] at hh
      exact hh
    apply fast_factor_modal_positive K⁻¹ 1 K hKR
      (by simpa only [Matrix.one_mul] using hK.inv) D hD _ ζ v hv hζ
      (by simpa only [Matrix.mul_one] using hmode)
    rw [Matrix.one_mul,hRs,Matrix.nonsing_inv_nonsing_inv K hKunit]
    have ht : Matrix.trace (K*(K⁻¹*D*K⁻¹))=Matrix.trace (K⁻¹*D) := by
      calc
        _=Matrix.trace (D*K⁻¹) := by rw [←Matrix.mul_assoc,←Matrix.mul_assoc,hKR,Matrix.one_mul]
        _=_ := Matrix.trace_mul_comm _ _
    have hp : 0<Matrix.trace (K*(K⁻¹*D*K⁻¹)) := ht.symm ▸ hT
    simpa only [Matrix.mul_assoc] using hp
end OMA.GyroModalPreparation

namespace OMA.GyroExchangePreparation
open Matrix
lemma transport_nonzero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K Q : Matrix ι ι ℂ) (h : K*Q*Q=1) (v : ι→ℂ) (hv : v≠0) : Q*ᵥv≠0 := by
  intro hz
  apply hv
  have hh := congrArg (fun x => (K*Q)*ᵥx) hz
  simpa only [Matrix.mulVec_mulVec,h,Matrix.one_mulVec,Matrix.mulVec_zero] using hh
lemma ordinary_to_generalized {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K Q G : Matrix ι ι ℂ) (h : K*Q*Q=1) (v : ι→ℂ) (z : ℂ)
    (he : (Q*G*Q)*ᵥv=z • v) : G*ᵥ(Q*ᵥv)=z • (K*ᵥ(Q*ᵥv)) := by
  have hh := congrArg (fun x => (K*Q)*ᵥx) he
  simp only [Matrix.mulVec_smul,Matrix.mulVec_mulVec] at hh ⊢
  simp only [← Matrix.mul_assoc,h,Matrix.one_mul] at hh
  exact hh
lemma generalized_to_ordinary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K Q G : Matrix ι ι ℂ) (h : K*Q*Q=1) (v : ι→ℂ) (z : ℂ)
    (he : (Q*G*Q)*ᵥv=z • ((Q*Q)*ᵥv)) : G*ᵥ(Q*ᵥv)=z • (Q*ᵥv) := by
  have hh := congrArg (fun x => (K*Q)*ᵥx) he
  simp only [Matrix.mulVec_smul,Matrix.mulVec_mulVec] at hh ⊢
  simp only [← Matrix.mul_assoc,h,Matrix.one_mul] at hh
  exact hh
lemma trace_congruence {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q D : Matrix ι ι ℝ) : (Q*D*Q).trace=((Q*Q)*D).trace := by
  rw [Matrix.trace_mul_comm (Q*D) Q]
  simp only [Matrix.mul_assoc]
lemma trace_inverse_congruence {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K Q D : Matrix ι ι ℝ) (h : Q*K*Q=1) : (K*(Q*D*Q)).trace=D.trace := by
  calc
    (K*(Q*D*Q)).trace=(Q*(K*Q*D)).trace := by
      simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (K*Q*D) Q
    _=D.trace := by simp only [← Matrix.mul_assoc,h,Matrix.one_mul]
lemma skew_congruence {ι : Type*} [Fintype ι]
    (Q G : Matrix ι ι ℝ) (hQ : Q.transpose=Q) (hG : G.transpose= -G) :
    (Q*G*Q).transpose= -(Q*G*Q) := by
  simp only [Matrix.transpose_mul,hQ,hG,Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_assoc]
lemma square_inverse_other {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K Q : Matrix ι ι ℝ) (h : K*Q*Q=1) : Q*K*Q=1 := by
  have hh := mul_eq_one_comm.mp h
  simpa only [Matrix.mul_assoc] using hh
lemma complexify_square_inverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K Q : Matrix ι ι ℝ) (h : K*Q*Q=1) :
    K.map Complex.ofRealHom * Q.map Complex.ofRealHom * Q.map Complex.ofRealHom = 1 := by
  rw [← Matrix.map_mul,← Matrix.map_mul,h]
  simp
end OMA.GyroExchangePreparation

namespace OMA.GyroModalPreparation
open Matrix
lemma modalPositive_exchange_forward {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K Q D G : Matrix ι ι ℝ) (hKQQ : K*Q*Q=1) (hQ : Q.transpose=Q)
    (hmodal : modalPositive K D G) :
    modalPositive (Q*Q) (Q*D*Q) (Q*G*Q) := by
  have hc : complexify K*complexify Q*complexify Q=1 := by
    rw [←complexify_mul,←complexify_mul,hKQQ,complexify_one]
  have hquad (v : ι→ℂ) : quadratic (Q*D*Q) v=quadratic D (complexify Q *ᵥ v) := by
    simpa only [hQ,complexify] using quadratic_congruence D Q v
  constructor
  · intro ζ v hv heig
    rw [hquad]
    apply hmodal.2 ζ (complexify Q *ᵥ v)
      (OMA.GyroExchangePreparation.transport_nonzero (complexify K) (complexify Q) hc v hv)
    apply OMA.GyroExchangePreparation.ordinary_to_generalized (complexify K) (complexify Q) (complexify G) hc v ζ
    simpa only [complexify_mul] using heig
  · intro ζ v hv heig
    rw [hquad]
    apply hmodal.1 ζ (complexify Q *ᵥ v)
      (OMA.GyroExchangePreparation.transport_nonzero (complexify K) (complexify Q) hc v hv)
    apply OMA.GyroExchangePreparation.generalized_to_ordinary (complexify K) (complexify Q) (complexify G) hc v ζ
    simpa only [complexify_mul] using heig
lemma exists_modal_skew_exchange_back {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K D Q : Matrix ι ι ℝ) (hK : K.PosDef) (hQ : Q.PosDef) (hQQ : Q*Q=K⁻¹)
    (hex : ∃H : Matrix ι ι ℝ,H.transpose= -H ∧ modalPositive K⁻¹ (Q*D*Q) H) :
    ∃G : Matrix ι ι ℝ,G.transpose= -G ∧ modalPositive K D G := by
  obtain ⟨H,hH,hmodal⟩ := hex
  let P := Q⁻¹
  have hQdet := isUnit_iff_ne_zero.mpr hQ.det_pos.ne'
  have hPQ : P*Q=1 := Matrix.nonsing_inv_mul Q hQdet
  have hQP : Q*P=1 := Matrix.mul_nonsing_inv Q hQdet
  have hKQQ : K*Q*Q=1 := by
    rw [Matrix.mul_assoc,hQQ,Matrix.mul_nonsing_inv K (isUnit_iff_ne_zero.mpr hK.det_pos.ne')]
  have hQKQ := OMA.GyroExchangePreparation.square_inverse_other K Q hKQQ
  have hKQ : K*Q=P := by
    calc
      _=K*Q*(Q*P) := by rw [hQP,Matrix.mul_one]
      _=P := by rw [←Matrix.mul_assoc,hKQQ,Matrix.one_mul]
  have hPP : P*P=K := by
    rw [←hKQ]
    calc
      _=K*(Q*K*Q) := by simp only [Matrix.mul_assoc]
      _=K := by rw [hQKQ,Matrix.mul_one]
  have hKinvPP : K⁻¹*P*P=1 := by
    rw [Matrix.mul_assoc,hPP,Matrix.nonsing_inv_mul K (isUnit_iff_ne_zero.mpr hK.det_pos.ne')]
  have hPs : P.transpose=P := by
    simpa only [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial] using hQ.inv.isHermitian
  have hDback : P*(Q*D*Q)*P=D := by
    calc
      _=(P*Q)*D*(Q*P) := by simp only [Matrix.mul_assoc]
      _=D := by rw [hPQ,hQP,Matrix.one_mul,Matrix.mul_one]
  have hreturn := modalPositive_exchange_forward K⁻¹ P (Q*D*Q) H hKinvPP hPs hmodal
  rw [hPP,hDback] at hreturn
  exact ⟨P*H*P,OMA.GyroExchangePreparation.skew_congruence P H hPs hH,hreturn⟩
end OMA.GyroModalPreparation


namespace OMA.GyroWeightedPairsPreparation
open scoped BigOperators
lemma weighted_mean_brackets {ι : Type*} [Fintype ι] (w x : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hW : 0 < ∑ i, w i) (a : ℝ)
    (ha : ∑ i, w i * x i = a * ∑ i, w i) :
    (∃ i, 0 < w i ∧ x i ≤ a) ∧ (∃ i, 0 < w i ∧ a ≤ x i) := by
  have hsupport : ∃ i, 0 < w i := by
    simpa using (Finset.sum_pos_iff_of_nonneg (fun i _ => hw i)).mp hW
  have lower : ∀ (y : ι → ℝ) (b : ℝ),
      (∑ i, w i * y i = b * ∑ i, w i) → ∃ i, 0 < w i ∧ y i ≤ b := by
    intro y b hb
    by_contra h
    push Not at h
    have hnonneg : ∀ i, 0 ≤ w i * (y i - b) := by
      intro i
      by_cases hi : 0 < w i
      · exact mul_nonneg (hw i) (le_of_lt (sub_pos.mpr (h i hi)))
      · have hi0 : w i = 0 := le_antisymm (le_of_not_gt hi) (hw i)
        simp [hi0]
    obtain ⟨i, hi⟩ := hsupport
    have hpos : 0 < ∑ i, w i * (y i - b) := by
      apply (Finset.sum_pos_iff_of_nonneg (fun j _ => hnonneg j)).mpr
      exact ⟨i, Finset.mem_univ i, mul_pos hi (sub_pos.mpr (h i hi))⟩
    have hzero : ∑ i, w i * (y i - b) = 0 := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hb]
      ring
    linarith
  refine ⟨lower x a ha, ?_⟩
  obtain ⟨i, hi, hx⟩ := lower (fun i => -x i) (-a) (by
    simp_rw [mul_neg, Finset.sum_neg_distrib]
    rw [ha]
    ring)
  exact ⟨i, hi, by linarith⟩

lemma pair_weight_sum {ι : Type*} [Fintype ι] (p n : ι → ℝ) :
    (∑ z : ι × ι, p z.1 * n z.2) = (∑ i, p i) * ∑ j, n j := by
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]

lemma pair_weighted_gap_sum {ι : Type*} [Fintype ι] (p n r : ι → ℝ) :
    (∑ z : ι × ι, p z.1 * n z.2 * (r z.1 - r z.2)) =
      (∑ j, n j) * (∑ i, p i * r i) - (∑ i, p i) * ∑ j, n j * r j := by
  calc
    _ = ∑ i, ∑ j, ((p i * r i) * n j - p i * (n j * r j)) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = (∑ i, p i * r i) * (∑ j, n j) - (∑ i, p i) * ∑ j, n j * r j := by
      simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    _ = _ := by ring

lemma pair_gaps_bracket {ι : Type*} [Fintype ι] (p n r : ι → ℝ) (P T : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hn : ∀ i, 0 ≤ n i)
    (hP : 0 < P) (hpP : ∑ i, p i = P) (hnP : ∑ i, n i = P)
    (hT : (∑ i, p i * r i) - (∑ i, n i * r i) = T) (hT0 : 0 ≤ T) :
    (∃ i j, 0 < p i ∧ 0 < n j ∧ 0 ≤ r i - r j) ∧
    (∃ i j, 0 < p i ∧ 0 < n j ∧ r i - r j ≤ T / P) := by
  have hW : 0 < ∑ z : ι × ι, p z.1 * n z.2 := by
    rw [pair_weight_sum, hpP, hnP]
    positivity
  have hmean : (∑ z : ι × ι, p z.1 * n z.2 * (r z.1 - r z.2)) =
      T / P * ∑ z : ι × ι, p z.1 * n z.2 := by
    rw [pair_weighted_gap_sum, pair_weight_sum, hpP, hnP]
    have hP0 : P ≠ 0 := ne_of_gt hP
    field_simp
    nlinarith [hT]
  obtain ⟨⟨⟨i,j⟩, hij, hgap⟩, ⟨⟨k,l⟩, hkl, hgap'⟩⟩ :=
    weighted_mean_brackets (fun z : ι × ι => p z.1 * n z.2)
      (fun z => r z.1 - r z.2) (fun z => mul_nonneg (hp z.1) (hn z.2)) hW (T/P) hmean
  have hij' := (mul_pos_iff.mp hij).resolve_right (by intro h; linarith [hp i])
  have hkl' := (mul_pos_iff.mp hkl).resolve_right (by intro h; linarith [hp k])
  exact ⟨⟨k,l,hkl'.1,hkl'.2,le_trans (div_nonneg hT0 (le_of_lt hP)) hgap'⟩,
    ⟨i,j,hij'.1,hij'.2,hgap⟩⟩
lemma pair_ratio_bounds {d f P u v g T : ℝ}
    (hd : 0 ≤ d) (hf : 0 ≤ f) (hdP : d ≤ P) (hfP : f ≤ P)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : 0 < u + v) (hP : 0 < P)
    (hT : 0 ≤ T) :
    (0 ≤ g → 0 ≤ g * ((d*u+f*v)/(u+v))) ∧
    (g ≤ T/P → g * ((d*u+f*v)/(u+v)) ≤ T) := by
  have hM : 0 ≤ (d*u+f*v)/(u+v) := by positivity
  have hMP : (d*u+f*v)/(u+v) ≤ P := by
    apply (div_le_iff₀ huv).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hdP) hu,
      mul_nonneg (sub_nonneg.mpr hfP) hv]
  refine ⟨fun hg => mul_nonneg hg hM, ?_⟩
  intro hg
  by_cases hg0 : 0 ≤ g
  · have h1 := mul_le_mul_of_nonneg_left hMP hg0
    have h2 := (le_div_iff₀ hP).mp hg
    nlinarith
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hg0) hM) hT

lemma two_coordinate_null_identity (a b d f c x y : ℝ)
    (hnull : d*x^2 + 2*c*x*y - f*y^2 = 0) :
    a^2*d*x^2 + 2*a*b*c*x*y - b^2*f*y^2 =
      (a-b)*(a*d*x^2+b*f*y^2) := by
  linear_combination a*b*hnull

lemma positive_negative_part_totals {ι : Type*} [Fintype ι] (d : ι → ℝ)
    (htrace : ∑ i, d i = 0) :
    (∑ i, max (d i) 0) = ∑ i, max (-d i) 0 := by
  have hpoint (i : ι) : max (d i) 0 - max (-d i) 0 = d i := by
    by_cases hi : 0 ≤ d i
    · rw [max_eq_left hi, max_eq_right (by linarith)]
      ring
    · rw [max_eq_right (le_of_not_ge hi), max_eq_left (by linarith)]
      ring
  have hsum : (∑ i, max (d i) 0) - (∑ i, max (-d i) 0) = 0 := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [hpoint]
    exact htrace
  linarith

lemma positive_part_le_total {ι : Type*} [Fintype ι] (d : ι → ℝ) (i : ι) :
    max (d i) 0 ≤ ∑ j, max (d j) 0 := by
  exact Finset.single_le_sum (fun j _ => le_max_right (d j) 0) (Finset.mem_univ i)

end OMA.GyroWeightedPairsPreparation

namespace OMA.GyroQuadraticPathPreparation
lemma positive_quadratic_root {d b c : ℝ} (hd : 0 < d) (hc : c < 0) :
    0 < (-b + Real.sqrt (b^2-d*c))/d ∧
    d*((-b + Real.sqrt (b^2-d*c))/d)^2 +
      2*b*((-b + Real.sqrt (b^2-d*c))/d) + c = 0 := by
  have hdisc : 0 < b^2-d*c := by nlinarith [mul_neg_of_pos_of_neg hd hc, sq_nonneg b]
  have hs := Real.sq_sqrt (le_of_lt hdisc)
  have hspos := Real.sqrt_nonneg (b^2-d*c)
  have hsb : b < Real.sqrt (b^2-d*c) := by
    by_contra h
    have hle : Real.sqrt (b^2-d*c) ≤ b := le_of_not_gt h
    have hb : 0 ≤ b := le_trans hspos hle
    nlinarith [mul_neg_of_pos_of_neg hd hc]
  refine ⟨div_pos (by linarith) hd, ?_⟩
  have hd0 : d ≠ 0 := ne_of_gt hd
  field_simp
  nlinarith [hs]

lemma continuousOn_positive_quadratic_root {α : Type*} [TopologicalSpace α]
    {s : Set α} {b c : α → ℝ} (hb : ContinuousOn b s) (hc : ContinuousOn c s) (d : ℝ) :
    ContinuousOn (fun t => (-b t + Real.sqrt ((b t)^2-d*c t))/d) s := by
  fun_prop

lemma exists_continuousOn_positive_quadratic_root {α : Type*} [TopologicalSpace α]
    {s : Set α} {b c : α → ℝ} (hb : ContinuousOn b s) (hc : ContinuousOn c s)
    (d : ℝ) (hd : 0 < d) (hcneg : ∀ t ∈ s, c t < 0) :
    ∃ x : α → ℝ, ContinuousOn x s ∧ ∀ t ∈ s,
      0 < x t ∧ d*(x t)^2 + 2*b t*x t + c t = 0 := by
  refine ⟨fun t => (-b t + Real.sqrt ((b t)^2-d*c t))/d,
    continuousOn_positive_quadratic_root hb hc d, ?_⟩
  intro t ht
  exact positive_quadratic_root hd (hcneg t ht)
lemma negative_quadratic_segment {f g h t : ℝ}
    (hf : 0 < f) (hg : 0 < g) (hh : h ≤ 0) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    -f*(1-t)^2 + 2*h*(1-t)*t - g*t^2 < 0 := by
  have ht0 := ht.1
  have ht1 := ht.2
  have hcross : 2*h*(1-t)*t ≤ 0 := by
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)) ht0
  have hf0 : 0 ≤ f*(1-t)^2 := mul_nonneg (le_of_lt hf) (sq_nonneg _)
  have hg0 : 0 ≤ g*t^2 := mul_nonneg (le_of_lt hg) (sq_nonneg _)
  by_cases hz : t = 0
  · subst t
    simp
    linarith
  · have hgs : 0 < g*t^2 := mul_pos hg (sq_pos_of_ne_zero hz)
    linarith

lemma exists_sign_nonpositive (h : ℝ) : ∃ σ : ℝ, σ^2 = 1 ∧ σ*h ≤ 0 := by
  by_cases hh : h ≤ 0
  · exact ⟨1, by norm_num, by simpa using hh⟩
  · exact ⟨-1, by norm_num, by linarith⟩

lemma exists_three_coordinate_null_path (d f g h e₀ e₁ : ℝ)
    (hd : 0 < d) (hf : 0 < f) (hg : 0 < g) (hh : h ≤ 0) :
    ∃ x : ℝ → ℝ, ContinuousOn x (Set.Icc 0 1) ∧
      ∀ t ∈ Set.Icc (0:ℝ) 1, 0 < x t ∧
        d*(x t)^2 + 2*(e₀*(1-t)+e₁*t)*x t -
          f*(1-t)^2 + 2*h*(1-t)*t - g*t^2 = 0 := by
  obtain ⟨x,hx,hroot⟩ := exists_continuousOn_positive_quadratic_root
    (s := Set.Icc (0:ℝ) 1) (b := fun t => e₀*(1-t)+e₁*t)
    (c := fun t => -f*(1-t)^2+2*h*(1-t)*t-g*t^2)
    (by fun_prop) (by fun_prop) d hd
    (fun t ht => negative_quadratic_segment hf hg hh ht)
  refine ⟨x,hx,?_⟩
  intro t ht
  obtain ⟨hpos,heq⟩ := hroot t ht
  exact ⟨hpos,by nlinarith [heq]⟩

lemma positive_quadratic_root_unique {d b c x y : ℝ}
    (hd : 0 < d) (hc : c < 0) (hx : 0 < x) (hy : 0 < y)
    (hrootx : d*x^2+2*b*x+c = 0) (hrooty : d*y^2+2*b*y+c = 0) : x = y := by
  have hfactor : (x-y)*(d*(x+y)+2*b) = 0 := by nlinarith [hrootx,hrooty]
  rcases mul_eq_zero.mp hfactor with hxy | hsum
  · linarith
  · have hxypos : 0 < d*x*y := mul_pos (mul_pos hd hx) hy
    nlinarith [hrootx,hsum]

lemma continuous_path_hits_trace_interval {q : ℝ → ℝ} {T : ℝ}
    (hq : ContinuousOn q (Set.Icc 0 1)) (hT : 0 ≤ T)
    (hstart : 0 ≤ q 0) (hend : q 1 ≤ T) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, q t ∈ Set.Icc 0 T := by
  by_cases h0 : q 0 ≤ T
  · exact ⟨0,by simp, hstart,h0⟩
  by_cases h1 : 0 ≤ q 1
  · exact ⟨1,by simp,h1,hend⟩
  have hbetween : (0:ℝ) ∈ Set.Icc (q 1) (q 0) := ⟨le_of_not_ge h1,hstart⟩
  obtain ⟨t,ht,heq⟩ := intermediate_value_Icc' (by norm_num : (0:ℝ) ≤ 1) hq hbetween
  exact ⟨t,ht,by simpa [heq] using hT⟩

end OMA.GyroQuadraticPathPreparation
namespace OMA.GyroGeometryPreparation
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
noncomputable def quad (D : Matrix ι ι ℝ) (v : ι→ℝ) : ℝ := v ⬝ᵥ (D *ᵥ v)
noncomputable def weightedRatio (D : Matrix ι ι ℝ) (r : ι→ℝ) (v : ι→ℝ) : ℝ :=
    quad D (Matrix.diagonal r *ᵥ v) / quad (Matrix.diagonal r) v

lemma quad_two (D : Matrix ι ι ℝ) (hD : D.transpose=D) (i j : ι) (x y : ℝ) :
    quad D ((Pi.single i x : ι→ℝ)+Pi.single j y)=D i i*x^2+2*D i j*x*y+D j j*y^2 := by
  have hji : D j i=D i j := congrArg (fun M : Matrix ι ι ℝ => M i j) hD
  simp only [quad,mulVec_add,add_dotProduct,dotProduct_add,single_dotProduct,
    mulVec_single,Pi.smul_apply,MulOpposite.smul_eq_mul_unop,MulOpposite.unop_op,Matrix.col_apply]
  rw [hji]
  ring
lemma quad_three (D : Matrix ι ι ℝ) (hD : D.transpose=D) (i j l : ι) (x y z : ℝ) :
    quad D ((Pi.single i x : ι→ℝ)+Pi.single j y+Pi.single l z)=
      D i i*x^2+2*D i j*x*y+2*D i l*x*z+D j j*y^2+2*D j l*y*z+D l l*z^2 := by
  have hji : D j i=D i j := congrArg (fun M : Matrix ι ι ℝ => M i j) hD
  have hli : D l i=D i l := congrArg (fun M : Matrix ι ι ℝ => M i l) hD
  have hlj : D l j=D j l := congrArg (fun M : Matrix ι ι ℝ => M j l) hD
  simp only [quad,mulVec_add,add_dotProduct,dotProduct_add,single_dotProduct,
    mulVec_single,Pi.smul_apply,MulOpposite.smul_eq_mul_unop,MulOpposite.unop_op,Matrix.col_apply]
  rw [hji,hli,hlj]
  ring
lemma quad_diagonal (r : ι→ℝ) (v : ι→ℝ) : quad (Matrix.diagonal r) v=∑i,r i*(v i)^2 := by
  simp only [quad,dotProduct,Matrix.mulVec_diagonal]
  apply Finset.sum_congr rfl
  intro i hi
  ring
lemma quad_diagonal_pos (r : ι→ℝ) (hr : ∀i,0<r i) (v : ι→ℝ) (hv : v≠0) :
    0<quad (Matrix.diagonal r) v := by
  rw [quad_diagonal]
  have hex : ∃i,v i≠0 := by by_contra h;push_neg at h;exact hv (funext h)
  obtain ⟨i,hi⟩ := hex
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hr j).le (sq_nonneg _))
    ⟨i,Finset.mem_univ _,mul_pos (hr i) (sq_pos_of_ne_zero hi)⟩
lemma continuous_quad (D : Matrix ι ι ℝ) : Continuous (quad D) := by
  unfold quad dotProduct Matrix.mulVec
  fun_prop
lemma continuousOn_weightedRatio (D : Matrix ι ι ℝ) (r : ι→ℝ) (hr : ∀i,0<r i) :
    ContinuousOn (weightedRatio D r) {v : ι→ℝ | v≠0} := by
  apply ContinuousOn.div
  · exact ((continuous_quad D).comp (by fun_prop : Continuous fun v : ι→ℝ => Matrix.diagonal r *ᵥ v)).continuousOn
  · exact (continuous_quad (Matrix.diagonal r)).continuousOn
  · intro v hv
    exact (quad_diagonal_pos r hr v hv).ne'
end OMA.GyroGeometryPreparation

namespace OMA.GyroGeometryPreparation
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
lemma quad_neg (D : Matrix ι ι ℝ) (v : ι→ℝ) : quad (-D) v= -quad D v := by
  simp [quad,Matrix.neg_mulVec,dotProduct_neg]
lemma quad_single (D : Matrix ι ι ℝ) (i : ι) (x : ℝ) :
    quad D ((Pi.single i x : ι→ℝ))=D i i*x^2 := by
  simp only [quad,single_dotProduct,Matrix.mulVec_single,Pi.smul_apply,
    MulOpposite.smul_eq_mul_unop,MulOpposite.unop_op,Matrix.col_apply]
  ring
lemma two_coordinate_denominator (r : ι→ℝ) (i j : ι) (hij : i≠j) (x y : ℝ) :
    quad (Matrix.diagonal r) ((Pi.single i x : ι→ℝ)+Pi.single j y)=r i*x^2+r j*y^2 := by
  rw [quad_two _ (Matrix.diagonal_transpose r)]
  simp [Matrix.diagonal_apply,hij]
lemma two_coordinate_ratio (D : Matrix ι ι ℝ) (hD : D.transpose=D)
    (r : ι→ℝ) (i j : ι) (hij : i≠j) (x y : ℝ)
    (hnull : quad D ((Pi.single i x : ι→ℝ)+Pi.single j y)=0) :
    weightedRatio D r ((Pi.single i x : ι→ℝ)+Pi.single j y)=
      (r i-r j)*((D i i*(r i*x^2)+(-D j j)*(r j*y^2))/(r i*x^2+r j*y^2)) := by
  have hquad : D i i*x^2+2*D i j*x*y-(-D j j)*y^2=0 := by
    rw [quad_two D hD] at hnull
    linear_combination hnull
  have hident := OMA.GyroWeightedPairsPreparation.two_coordinate_null_identity
    (r i) (r j) (D i i) (-D j j) (D i j) x y hquad
  unfold weightedRatio
  rw [Matrix.mulVec_add,Matrix.diagonal_mulVec_single,Matrix.diagonal_mulVec_single,
    quad_two D hD,two_coordinate_denominator r i j hij]
  have hnum : D i i*(r i*x)^2+2*D i j*(r i*x)*(r j*y)+D j j*(r j*y)^2=
      (r i-r j)*(D i i*(r i*x^2)+(-D j j)*(r j*y^2)) := by
    linear_combination hident
  rw [hnum,mul_div_assoc]
lemma opposite_pair_ratio_bounds (D : Matrix ι ι ℝ) (hD : D.transpose=D)
    (r : ι→ℝ) (hr : ∀i,0<r i) (P T : ℝ) (hP : 0<P) (hT : 0≤T)
    (i j : ι) (hi : 0<D i i) (hj : D j j<0) (hiP : D i i≤P) (hjP : -D j j≤P)
    (x y : ℝ) (hv : (Pi.single i x : ι→ℝ)+Pi.single j y≠0)
    (hnull : quad D ((Pi.single i x : ι→ℝ)+Pi.single j y)=0) :
    (0≤r i-r j → 0≤weightedRatio D r ((Pi.single i x : ι→ℝ)+Pi.single j y)) ∧
    (r i-r j≤T/P → weightedRatio D r ((Pi.single i x : ι→ℝ)+Pi.single j y)≤T) := by
  have hij : i≠j := by intro h;subst j;linarith
  rw [two_coordinate_ratio D hD r i j hij x y hnull]
  have hden : 0<r i*x^2+r j*y^2 := by
    rw [← two_coordinate_denominator r i j hij]
    exact quad_diagonal_pos r hr _ hv
  exact OMA.GyroWeightedPairsPreparation.pair_ratio_bounds hi.le (by linarith) hiP hjP
    (mul_nonneg (hr i).le (sq_nonneg x)) (mul_nonneg (hr j).le (sq_nonneg y)) hden hP hT

lemma exists_opposite_pair_null (D : Matrix ι ι ℝ) (hD : D.transpose=D)
    (i j : ι) (hi : 0<D i i) (hj : D j j<0) :
    ∃x : ℝ,0<x ∧ (Pi.single i x : ι→ℝ)+Pi.single j 1≠0 ∧
      quad D ((Pi.single i x : ι→ℝ)+Pi.single j 1)=0 := by
  have hij : i≠j := by intro h;subst j;linarith
  obtain ⟨hx,hroot⟩ := OMA.GyroQuadraticPathPreparation.positive_quadratic_root
    (b := D i j) hi hj
  refine ⟨_,hx,?_,?_⟩
  · intro hz
    have hh := congrFun hz i
    simp only [Pi.add_apply,Pi.single_eq_same,Pi.zero_apply,Pi.single_eq_of_ne hij] at hh
    linarith
  · rw [quad_two D hD]
    simpa only [one_pow,mul_one] using hroot
end OMA.GyroGeometryPreparation

namespace OMA.GyroGeometryPreparation
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
lemma exists_shared_positive_null_path (D : Matrix ι ι ℝ) (hD : D.transpose=D)
    (i j l : ι) (hi : 0<D i i) (hj : D j j<0) (hl : D l l<0) :
    ∃γ : ℝ→(ι→ℝ),ContinuousOn γ (Set.Icc 0 1) ∧
      (∀t∈Set.Icc (0 : ℝ) 1,γ t≠0 ∧ quad D (γ t)=0) ∧
      (∃x y : ℝ,γ 0=(Pi.single i x : ι→ℝ)+Pi.single j y) ∧
      (∃x y : ℝ,γ 1=(Pi.single i x : ι→ℝ)+Pi.single l y) := by
  classical
  have hij : i≠j := by intro h;subst j;linarith
  have hil : i≠l := by intro h;subst l;linarith
  by_cases hjl : j=l
  · subst l
    obtain ⟨x,hx,hv,hnull⟩ := exists_opposite_pair_null D hD i j hi hj
    exact ⟨fun _ => (Pi.single i x : ι→ℝ)+Pi.single j 1,continuousOn_const,
      fun _ _ => ⟨hv,hnull⟩,⟨x,1,rfl⟩,⟨x,1,rfl⟩⟩
  obtain ⟨σ,hσ,hσcross⟩ := OMA.GyroQuadraticPathPreparation.exists_sign_nonpositive (D j l)
  obtain ⟨x,hx,hroot⟩ := OMA.GyroQuadraticPathPreparation.exists_three_coordinate_null_path
    (D i i) (-D j j) (-D l l) (σ*D j l) (D i j) (σ*D i l)
    hi (by linarith) (by linarith) hσcross
  let γ : ℝ→(ι→ℝ) := fun t => Pi.single i (x t)+Pi.single j (1-t)+Pi.single l (σ*t)
  have hγcont : ContinuousOn γ (Set.Icc 0 1) := by
    apply continuousOn_pi.mpr
    intro a
    simp only [γ,Pi.add_apply,Pi.single_apply]
    split_ifs <;> fun_prop
  have hγprop : ∀t∈Set.Icc (0 : ℝ) 1,γ t≠0 ∧ quad D (γ t)=0 := by
    intro t ht
    obtain ⟨hxt,hnull⟩ := hroot t ht
    constructor
    · intro hz
      have hh := congrFun hz i
      simp [γ,Pi.single_apply,hij,hil] at hh
      linarith
    · dsimp [γ]
      rw [quad_three D hD]
      have hsq : (σ*t)^2=t^2 := by rw [mul_pow,hσ,one_mul]
      rw [hsq]
      linear_combination hnull
  refine ⟨γ,hγcont,hγprop,⟨x 0,1,?_⟩,⟨x 1,σ,?_⟩⟩ <;> simp [γ]

lemma exists_shared_negative_null_path (D : Matrix ι ι ℝ) (hD : D.transpose=D)
    (i j l : ι) (hi : D i i<0) (hj : 0<D j j) (hl : 0<D l l) :
    ∃γ : ℝ→(ι→ℝ),ContinuousOn γ (Set.Icc 0 1) ∧
      (∀t∈Set.Icc (0 : ℝ) 1,γ t≠0 ∧ quad D (γ t)=0) ∧
      (∃x y : ℝ,γ 0=(Pi.single i x : ι→ℝ)+Pi.single j y) ∧
      (∃x y : ℝ,γ 1=(Pi.single i x : ι→ℝ)+Pi.single l y) := by
  have hneg : (-D).transpose= -D := by rw [Matrix.transpose_neg,hD]
  obtain ⟨γ,hγ,hprop,hstart,hend⟩ := exists_shared_positive_null_path (-D) hneg i j l
    (by simpa only [Matrix.neg_apply] using neg_pos.mpr hi)
    (by simpa only [Matrix.neg_apply] using neg_neg_of_pos hj)
    (by simpa only [Matrix.neg_apply] using neg_neg_of_pos hl)
  refine ⟨γ,hγ,?_,hstart,hend⟩
  intro t ht
  obtain ⟨hne,hq⟩ := hprop t ht
  exact ⟨hne,neg_eq_zero.mp ((quad_neg D (γ t)).symm.trans hq)⟩
end OMA.GyroGeometryPreparation

namespace OMA.GyroGeometryPreparation
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
lemma null_path_hits_ratio_interval (D : Matrix ι ι ℝ) (hD : D.transpose=D)
    (r : ι→ℝ) (hr : ∀i,0<r i) (P T : ℝ) (hP : 0<P) (hT : 0≤T)
    (i j k l : ι) (hi : 0<D i i) (hj : D j j<0) (hk : 0<D k k) (hl : D l l<0)
    (hiP : D i i≤P) (hjP : -D j j≤P) (hkP : D k k≤P) (hlP : -D l l≤P)
    (hgood : 0≤r i-r j) (hbad : r k-r l≤T/P)
    (γ : ℝ→(ι→ℝ)) (hγ : ContinuousOn γ (Set.Icc 0 1))
    (hprop : ∀t∈Set.Icc (0 : ℝ) 1,γ t≠0 ∧ quad D (γ t)=0)
    (hstart : ∃x y : ℝ,γ 0=(Pi.single i x : ι→ℝ)+Pi.single j y)
    (hend : ∃x y : ℝ,γ 1=(Pi.single k x : ι→ℝ)+Pi.single l y) :
    ∃v : ι→ℝ,v≠0 ∧ quad D v=0 ∧ weightedRatio D r v∈Set.Icc 0 T := by
  have hq : ContinuousOn (fun t => weightedRatio D r (γ t)) (Set.Icc 0 1) :=
    (continuousOn_weightedRatio D r hr).comp hγ (fun t ht => (hprop t ht).1)
  have hstartq : 0≤weightedRatio D r (γ 0) := by
    obtain ⟨x,y,hxy⟩ := hstart
    have hpr := hprop 0 (by simp)
    rw [hxy] at hpr ⊢
    exact (opposite_pair_ratio_bounds D hD r hr P T hP hT i j hi hj hiP hjP x y hpr.1 hpr.2).1 hgood
  have hendq : weightedRatio D r (γ 1)≤T := by
    obtain ⟨x,y,hxy⟩ := hend
    have hpr := hprop 1 (by simp)
    rw [hxy] at hpr ⊢
    exact (opposite_pair_ratio_bounds D hD r hr P T hP hT k l hk hl hkP hlP x y hpr.1 hpr.2).2 hbad
  obtain ⟨t,ht,hqt⟩ := OMA.GyroQuadraticPathPreparation.continuous_path_hits_trace_interval hq hT hstartq hendq
  exact ⟨γ t,(hprop t ht).1,(hprop t ht).2,hqt⟩

lemma exists_zero_trace_direction_diagonal [Nonempty ι]
    (D : Matrix ι ι ℝ) (hD : D.transpose=D) (r : ι→ℝ) (hr : ∀i,0<r i)
    (htrace : ∑i,D i i=0) (hT : 0≤∑i,r i*D i i) :
    ∃v : ι→ℝ,v≠0 ∧ quad D v=0 ∧
      weightedRatio D r v∈Set.Icc 0 (∑i,r i*D i i) := by
  classical
  let T : ℝ := ∑i,r i*D i i
  by_cases hzero : ∃i,D i i=0
  · obtain ⟨i,hi⟩ := hzero
    refine ⟨Pi.single i 1,?_,?_,?_⟩
    · intro hz
      have hh := congrFun hz i
      simpa using hh
    · rw [quad_single,hi,zero_mul]
    · simp only [weightedRatio,Matrix.diagonal_mulVec_single,quad_single,hi,zero_mul,zero_div]
      exact ⟨le_rfl,hT⟩
  let p : ι→ℝ := fun i => max (D i i) 0
  let m : ι→ℝ := fun i => max (-D i i) 0
  let P : ℝ := ∑i,p i
  have hp : ∀i,0≤p i := fun i => le_max_right _ _
  have hm : ∀i,0 ≤ m i := fun i => le_max_right _ _
  have hpm : ∑i,p i=∑i,m i := OMA.GyroWeightedPairsPreparation.positive_negative_part_totals _ htrace
  have hP : 0<P := by
    have hPnon : 0≤P := Finset.sum_nonneg (fun i _ => hp i)
    by_contra h
    have hPzero : P=0 := by linarith
    have hMzero : (∑i,m i)=0 := by rw [← hpm];exact hPzero
    let i : ι := Classical.arbitrary ι
    have hpi := OMA.GyroWeightedPairsPreparation.positive_part_le_total (fun i => D i i) i
    have hmi := OMA.GyroWeightedPairsPreparation.positive_part_le_total (fun i => -D i i) i
    have hdle : D i i≤0 := by
      calc D i i≤p i := le_max_left _ _
           _≤P := hpi
           _=0 := hPzero
    have hndle : -D i i≤0 := by
      calc -D i i≤ m i := le_max_left _ _
           _≤∑j,m j := hmi
           _=0 := hMzero
    exact hzero ⟨i,by linarith⟩
  have hpn (i : ι) : p i-m i=D i i := by
    dsimp [p,m]
    by_cases hi : 0≤D i i
    · rw [max_eq_left hi,max_eq_right (by linarith)];ring
    · rw [max_eq_right (le_of_not_ge hi),max_eq_left (by linarith)];ring
  have hweighted : (∑i,p i*r i)-(∑i,m i*r i)=T := by
    rw [← Finset.sum_sub_distrib]
    dsimp [T]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← sub_mul,hpn i,mul_comm]
  obtain ⟨⟨i,j,hpi,hmj,hgood⟩,⟨k,l,hpk,hml,hbad⟩⟩ :=
    OMA.GyroWeightedPairsPreparation.pair_gaps_bracket p m r P T hp hm hP rfl hpm.symm hweighted hT
  have hi : 0<D i i := by
    dsimp [p] at hpi
    exact (lt_max_iff.mp hpi).resolve_right (lt_irrefl _)
  have hj : D j j<0 := by
    have hh : 0< -D j j := (lt_max_iff.mp hmj).resolve_right (lt_irrefl _)
    linarith
  have hk : 0<D k k := by
    dsimp [p] at hpk
    exact (lt_max_iff.mp hpk).resolve_right (lt_irrefl _)
  have hl : D l l<0 := by
    have hh : 0< -D l l := (lt_max_iff.mp hml).resolve_right (lt_irrefl _)
    linarith
  have hposbound (a : ι) : D a a≤P :=
    (le_max_left _ _).trans (OMA.GyroWeightedPairsPreparation.positive_part_le_total (fun i => D i i) a)
  have hnegbound (a : ι) : -D a a≤P := by
    have hh := (le_max_left (-D a a) 0).trans
      (OMA.GyroWeightedPairsPreparation.positive_part_le_total (fun i => -D i i) a)
    exact hh.trans_eq hpm.symm
  by_cases hmid : r i-r l≤T/P
  · obtain ⟨γ,hγ,hprop,hstart,hend⟩ := exists_shared_positive_null_path D hD i j l hi hj hl
    exact null_path_hits_ratio_interval D hD r hr P T hP hT i j i l hi hj hi hl
      (hposbound _) (hnegbound _) (hposbound _) (hnegbound _) hgood hmid γ hγ hprop hstart hend
  · have hmidgood : 0≤r i-r l := by
      have hTP : 0≤T/P := div_nonneg hT hP.le
      linarith
    obtain ⟨γ,hγ,hprop,hstart,hend⟩ := exists_shared_negative_null_path D hD l i k hl hi hk
    have hstart' : ∃x y : ℝ,γ 0=(Pi.single i x : ι→ℝ)+Pi.single l y := by
      obtain ⟨x,y,hxy⟩ := hstart
      exact ⟨y,x,hxy.trans (add_comm _ _)⟩
    have hend' : ∃x y : ℝ,γ 1=(Pi.single k x : ι→ℝ)+Pi.single l y := by
      obtain ⟨x,y,hxy⟩ := hend
      exact ⟨y,x,hxy.trans (add_comm _ _)⟩
    exact null_path_hits_ratio_interval D hD r hr P T hP hT i l k l hi hl hk hl
      (hposbound _) (hnegbound _) (hposbound _) (hnegbound _) hmidgood hbad γ hγ hprop hstart' hend'
end OMA.GyroGeometryPreparation

namespace OMA.GyroGeometryPreparation
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
lemma quad_congruence (D U : Matrix ι ι ℝ) (v : ι→ℝ) :
    quad (U.transpose*D*U) v=quad D (U *ᵥ v) := by
  unfold quad
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,Matrix.dotProduct_transpose_mulVec,dotProduct_comm]
lemma trace_orthogonal_congruence (U : Matrix ι ι ℝ) (hU : U*U.transpose=1)
    (D : Matrix ι ι ℝ) : Matrix.trace (U.transpose*D*U)=Matrix.trace D := by
  rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,hU,Matrix.one_mul]
lemma exists_zero_trace_direction [Nonempty ι]
    (D R : Matrix ι ι ℝ) (hD : D.transpose=D) (hR : R.PosDef)
    (htrace : Matrix.trace D=0) (hT : 0≤Matrix.trace (R*D)) :
    ∃v : ι→ℝ,v≠0 ∧ quad D v=0 ∧
      quad D (R *ᵥ v)/quad R v∈Set.Icc 0 (Matrix.trace (R*D)) := by
  classical
  let V := hR.isHermitian.eigenvectorUnitary
  let U : Matrix ι ι ℝ := V
  let r : ι→ℝ := hR.isHermitian.eigenvalues
  have hU : U.transpose*U=1 := by
    simpa only [U,Unitary.coe_star,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial]
      using Unitary.coe_star_mul_self V
  have hUU : U*U.transpose=1 := by
    simpa only [U,Unitary.coe_star,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial]
      using Unitary.coe_mul_star_self V
  have hdiag : R=U*Matrix.diagonal r*U.transpose := by
    simpa only [Unitary.conjStarAlgAut_apply,U,V,r,Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial,RCLike.ofReal_real_eq_id,Function.id_comp] using hR.isHermitian.spectral_theorem
  have hr : ∀i,0<r i := hR.eigenvalues_pos
  have hconj : U.transpose*R*U=Matrix.diagonal r := by
    rw [hdiag]
    calc
      U.transpose*(U*Matrix.diagonal r*U.transpose)*U=
          (U.transpose*U)*Matrix.diagonal r*(U.transpose*U) := by noncomm_ring
      _=Matrix.diagonal r := by rw [hU,Matrix.one_mul,Matrix.mul_one]
  have hRU : R*U=U*Matrix.diagonal r := by
    rw [hdiag]
    calc
      (U*Matrix.diagonal r*U.transpose)*U=U*Matrix.diagonal r*(U.transpose*U) := by noncomm_ring
      _=U*Matrix.diagonal r := by rw [hU,Matrix.mul_one]
  let D' := U.transpose*D*U
  have hD' : D'.transpose=D' := by
    dsimp [D']
    rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,hD]
    noncomm_ring
  have htrace' : ∑i,D' i i=0 := by
    change Matrix.trace D'=0
    exact (trace_orthogonal_congruence U hUU D).trans htrace
  have hT' : (∑i,r i*D' i i)=Matrix.trace (R*D) := by
    have he : (U.transpose*R*U)*(U.transpose*D*U)=U.transpose*(R*D)*U := by
      calc
        (U.transpose*R*U)*(U.transpose*D*U)=U.transpose*R*(U*U.transpose)*D*U := by noncomm_ring
        _=U.transpose*(R*D)*U := by rw [hUU];noncomm_ring
    rw [hconj] at he
    have hh := congrArg Matrix.trace he
    rw [trace_orthogonal_congruence U hUU] at hh
    simpa only [D',Matrix.trace,Matrix.diag,Matrix.diagonal_mul] using hh
  obtain ⟨v,hv,hnull,hq⟩ := exists_zero_trace_direction_diagonal D' hD' r hr htrace'
    (by rw [hT'];exact hT)
  refine ⟨U *ᵥ v,?_,?_,?_⟩
  · intro hz
    apply hv
    have hh := congrArg (fun w => U.transpose *ᵥ w) hz
    rwa [Matrix.mulVec_mulVec,hU,Matrix.one_mulVec,Matrix.mulVec_zero] at hh
  · exact (quad_congruence D U v).symm.trans hnull
  · have hnum : quad D (R *ᵥ (U *ᵥ v))=quad D' (Matrix.diagonal r *ᵥ v) := by
      rw [Matrix.mulVec_mulVec,hRU,← Matrix.mulVec_mulVec]
      exact (quad_congruence D U _).symm
    have hden : quad R (U *ᵥ v)=quad (Matrix.diagonal r) v := by
      rw [← quad_congruence R U v,hconj]
    rw [hnum,hden]
    simpa only [weightedRatio,hT'] using hq
end OMA.GyroGeometryPreparation

namespace OMA.GyroGeometryPreparation
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
lemma quad_smul (D : Matrix ι ι ℝ) (c : ℝ) (v : ι→ℝ) :
    quad D (c • v)=c^2*quad D v := by
  unfold quad
  rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct]
  simp only [smul_eq_mul]
  ring
lemma exists_unit_zero_trace_direction [Nonempty ι]
    (D R : Matrix ι ι ℝ) (hD : D.transpose=D) (hR : R.PosDef)
    (htrace : Matrix.trace D=0) (hT : 0≤Matrix.trace (R*D)) :
    ∃u : ι→ℝ,u ⬝ᵥ u=1 ∧ quad D u=0 ∧
      quad D (R *ᵥ u)/quad R u∈Set.Icc 0 (Matrix.trace (R*D)) := by
  obtain ⟨v,hv,hd,hq⟩ := exists_zero_trace_direction D R hD hR htrace hT
  have hvp : 0<v ⬝ᵥ v := by
    simpa only [star_trivial] using (dotProduct_self_star_pos_iff (v := v)).mpr hv
  let c := (Real.sqrt (v ⬝ᵥ v))⁻¹
  have hs : 0<Real.sqrt (v ⬝ᵥ v) := Real.sqrt_pos.2 hvp
  have hc : c≠0 := inv_ne_zero hs.ne'
  refine ⟨c • v,?_,?_,?_⟩
  · rw [smul_dotProduct, dotProduct_smul]
    simp only [smul_eq_mul, c]
    have hsq := Real.sq_sqrt hvp.le
    field_simp
    nlinarith
  · rw [quad_smul,hd,mul_zero]
  · rwa [Matrix.mulVec_smul,quad_smul,quad_smul,mul_div_mul_left _ _ (pow_ne_zero 2 hc)]
end OMA.GyroGeometryPreparation
namespace OMA.GyroComplementPreparation
open Matrix
lemma exists_orthogonal_with_first {n : ℕ} (u : Fin (n+1) → ℝ)
    (hu : u ⬝ᵥ u=1) :
    ∃ U : Matrix (Fin (n+1)) (Fin (n+1)) ℝ,
      U.transpose*U=1 ∧ U*U.transpose=1 ∧ ∀ i,U i 0=u i := by
  classical
  let v : Fin (n+1) → EuclideanSpace ℝ (Fin (n+1)) := fun _ => WithLp.toLp 2 u
  have hv : Orthonormal ℝ (({0} : Set (Fin (n+1))).domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi : i.val=0 := Set.mem_singleton_iff.mp i.property
    have hj : j.val=0 := Set.mem_singleton_iff.mp j.property
    have hij : i=j := Subtype.ext (hi.trans hj.symm)
    simp only [hij, ↓reduceIte, Set.domRestrict_apply, v]
    simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct] using hu
  obtain ⟨b,hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (ι := Fin (n+1)) (by simp) hv
  let U := (EuclideanSpace.basisFun (Fin (n+1)) ℝ).toBasis.toMatrix b
  refine ⟨U,?_,?_,?_⟩
  · simpa only [U,Matrix.conjTranspose_eq_transpose_of_trivial] using
      (EuclideanSpace.basisFun (Fin (n+1)) ℝ).toMatrix_orthonormalBasis_conjTranspose_mul_self b
  · simpa only [U,Matrix.conjTranspose_eq_transpose_of_trivial] using
      (EuclideanSpace.basisFun (Fin (n+1)) ℝ).toMatrix_orthonormalBasis_self_mul_conjTranspose b
  · intro i
    change (EuclideanSpace.basisFun (Fin (n+1)) ℝ).toBasis.repr (b 0) i=u i
    rw [hb 0 (by simp)]
    rfl
lemma exists_orthogonal_complement {n : ℕ} (u : Fin (n+1) → ℝ)
    (hu : u ⬝ᵥ u=1) :
    ∃ W : Matrix (Fin (n+1)) (Fin n) ℝ,
      W.transpose*W=1 ∧ W.transpose *ᵥ u=0 ∧
      W*W.transpose + vecMulVec u u=1 := by
  classical
  obtain ⟨U,hUt,hU,huU⟩ := exists_orthogonal_with_first u hu
  let W : Matrix (Fin (n+1)) (Fin n) ℝ := fun i j => U i j.succ
  refine ⟨W,?_,?_,?_⟩
  · ext i j
    have hh := congrArg (fun M => M i.succ j.succ) hUt
    change (∑ k, U k i.succ * U k j.succ) = (if i=j then 1 else 0)
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      Fin.succ_inj] using hh
  · ext i
    have hh := congrArg (fun M => M i.succ 0) hUt
    change (∑ k, U k i.succ * u k)=0
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      Fin.succ_ne_zero, ↓reduceIte, huU] using hh
  · ext i j
    have hh := congrArg (fun M => M i j) hU
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ, huU] at hh
    change (∑ k : Fin n, U i k.succ*U j k.succ)+u i*u j=(1 : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) i j
    simpa only [add_comm] using hh
lemma mulVec_injective_of_orthonormal_columns
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (W : Matrix ι κ ℝ) (hW : W.transpose*W=1) :
    Function.Injective W.mulVec := by
  intro v w h
  have hh := congrArg (fun z => W.transpose *ᵥ z) h
  simpa only [Matrix.mulVec_mulVec,hW,Matrix.one_mulVec] using hh
lemma posDef_compression {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (K : Matrix ι ι ℝ) (hK : K.PosDef)
    (W : Matrix ι κ ℝ) (hW : W.transpose*W=1) :
    (W.transpose*K*W).PosDef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hK.conjTranspose_mul_mul_same (mulVec_injective_of_orthonormal_columns W hW)
lemma trace_complement {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (D : Matrix ι ι ℝ) (W : Matrix ι κ ℝ) (u : ι→ℝ)
    (hcomplete : W*W.transpose+vecMulVec u u=1) :
    Matrix.trace (W.transpose*D*W)=Matrix.trace D-u ⬝ᵥ (D *ᵥ u) := by
  have hh : Matrix.trace ((W*W.transpose+vecMulVec u u)*D)=Matrix.trace D := by
    rw [hcomplete,Matrix.one_mul]
  rw [Matrix.add_mul,Matrix.trace_add] at hh
  have hcyc : Matrix.trace (W*W.transpose*D)=Matrix.trace (W.transpose*D*W) := by
    simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm W (W.transpose*D)
  rw [hcyc] at hh
  have hvec : Matrix.trace (vecMulVec u u*D)=u ⬝ᵥ (D *ᵥ u) := by
    simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,vecMulVec_apply,Matrix.mulVec,dotProduct]
    rw [Finset.sum_comm]
    congr 1
    funext i
    rw [Finset.mul_sum]
    congr 1
    funext j
    ring
  rw [hvec] at hh
  linarith
end OMA.GyroComplementPreparation
namespace OMA.GyroSchurPreparation
open Matrix
lemma complementary_inverse_compression
    {ι κ ν : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    (K R : Matrix ι ι ℝ) (U : Matrix ι κ ℝ) (W : Matrix ι ν ℝ)
    (Ainv : Matrix κ κ ℝ) (Cinv : Matrix ν ν ℝ)
    (hRK : R*K = 1) (hUW : U.transpose*W = 0)
    (hcomplete : W*W.transpose+U*U.transpose = 1)
    (hA : Ainv*(U.transpose*R*U) = 1)
    (hC : (W.transpose*K*W)*Cinv = 1) :
    W*Cinv*W.transpose = R-R*U*Ainv*U.transpose*R := by
  let B := R-R*U*Ainv*U.transpose*R
  have hBU : B*U = 0 := by
    dsimp [B]
    rw [Matrix.sub_mul]
    have heq : R*U*Ainv*U.transpose*R*U = R*U*(Ainv*(U.transpose*R*U)) := by
      simp only [Matrix.mul_assoc]
    rw [heq,hA,Matrix.mul_one,sub_self]
  have hBKW : B*K*W = W := by
    dsimp [B]
    rw [Matrix.sub_mul,Matrix.sub_mul]
    have heq : R*U*Ainv*U.transpose*R*K*W = R*U*Ainv*(U.transpose*(R*K)*W) := by
      simp only [Matrix.mul_assoc]
    rw [heq,hRK,Matrix.one_mul,Matrix.mul_one,hUW,Matrix.mul_zero,sub_zero]
  have hBWW : B*W*W.transpose = B := by
    have heq : B*(W*W.transpose+U*U.transpose) = B := by rw [hcomplete,Matrix.mul_one]
    simpa only [Matrix.mul_add,← Matrix.mul_assoc,hBU,Matrix.zero_mul,add_zero] using heq
  have hBWC : (B*W)*(W.transpose*K*W) = W := by
    calc
      _ = (B*W*W.transpose)*K*W := by simp only [Matrix.mul_assoc]
      _ = W := by rw [hBWW,hBKW]
  have hBW : B*W = W*Cinv := by
    calc
      _ = B*W*((W.transpose*K*W)*Cinv) := by rw [hC,Matrix.mul_one]
      _ = W*Cinv := by rw [← Matrix.mul_assoc,hBWC]
  calc
    _ = B*W*W.transpose := by rw [hBW]
    _ = B := hBWW
    _ = _ := rfl

lemma complementary_inverse_trace
    {ι κ ν : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    (K R D : Matrix ι ι ℝ) (U : Matrix ι κ ℝ) (W : Matrix ι ν ℝ)
    (Ainv : Matrix κ κ ℝ) (Cinv : Matrix ν ν ℝ)
    (hRK : R*K = 1) (hUW : U.transpose*W = 0)
    (hcomplete : W*W.transpose+U*U.transpose = 1)
    (hA : Ainv*(U.transpose*R*U) = 1)
    (hC : (W.transpose*K*W)*Cinv = 1) :
    Matrix.trace (Cinv*(W.transpose*D*W)) = Matrix.trace (R*D) -
      Matrix.trace (Ainv*(U.transpose*R*D*R*U)) := by
  have h := complementary_inverse_compression K R U W Ainv Cinv hRK hUW hcomplete hA hC
  calc
    _ = Matrix.trace ((W*Cinv*W.transpose)*D) := by
      simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (Cinv*W.transpose*D) W
    _ = Matrix.trace ((R-R*U*Ainv*U.transpose*R)*D) := by rw [h]
    _ = Matrix.trace (R*D) - Matrix.trace ((R*U*Ainv*U.transpose*R)*D) := by
      rw [Matrix.sub_mul,Matrix.trace_sub]
    _ = _ := by
      congr 1
      simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (R*U) (Ainv*U.transpose*R*D)
lemma inverse_compression
    {ι κ ν : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    (K : Matrix ι ι ℝ) (U : Matrix ι κ ℝ) (W : Matrix ι ν ℝ)
    (hUW : U.transpose*W = 0) (hcomplete : W*W.transpose+U*U.transpose = 1)
    (hK : IsUnit K.det) (hA : IsUnit (U.transpose*K⁻¹*U).det)
    (hC : IsUnit (W.transpose*K*W).det) :
    W*(W.transpose*K*W)⁻¹*W.transpose =
      K⁻¹-K⁻¹*U*(U.transpose*K⁻¹*U)⁻¹*U.transpose*K⁻¹ := by
  exact complementary_inverse_compression K K⁻¹ U W _ _
    (Matrix.nonsing_inv_mul K hK) hUW hcomplete
    (Matrix.nonsing_inv_mul _ hA) (Matrix.mul_nonsing_inv _ hC)

lemma complementary_inverse_trace_one
    {ι ν : Type*} [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
    (K R D : Matrix ι ι ℝ) (U : Matrix ι (Fin 1) ℝ) (W : Matrix ι ν ℝ)
    (Cinv : Matrix ν ν ℝ) (a : ℝ)
    (hRK : R*K = 1) (hUW : U.transpose*W = 0)
    (hcomplete : W*W.transpose+U*U.transpose = 1)
    (ha : (U.transpose*R*U) 0 0 = a) (ha0 : a ≠ 0)
    (hC : (W.transpose*K*W)*Cinv = 1) :
    Matrix.trace (Cinv*(W.transpose*D*W)) = Matrix.trace (R*D) -
      (U.transpose*R*D*R*U) 0 0 / a := by
  let Ainv : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => a⁻¹
  have hA : Ainv*(U.transpose*R*U) = 1 := by
    ext i j
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst i; subst j
    change (∑ k : Fin 1, a⁻¹*(U.transpose*R*U) k 0) = 1
    simp only [Fin.sum_univ_one]
    rw [ha,inv_mul_cancel₀ ha0]
  have ht := complementary_inverse_trace K R D U W Ainv Cinv hRK hUW hcomplete hA hC
  have hentry (M : Matrix (Fin 1) (Fin 1) ℝ) : (Ainv*M) 0 0 = a⁻¹*M 0 0 := by
    change (∑ k : Fin 1, a⁻¹*M k 0) = _
    simp only [Fin.sum_univ_one]
  rw [Matrix.trace_fin_one,hentry] at ht
  simpa only [div_eq_mul_inv,mul_comm] using ht

end OMA.GyroSchurPreparation

namespace OMA.GyroGeometryPreparation
open Matrix
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
def oneColumn (u : ι→ℝ) : Matrix ι (Fin 1) ℝ := Matrix.of fun i _ => u i
lemma column_sandwich (A : Matrix ι ι ℝ) (u v : ι→ℝ) :
    ((oneColumn u).transpose*A*(oneColumn v)) 0 0
      =u ⬝ᵥ (A *ᵥ v) := by
  simp only [oneColumn,Matrix.of_apply,Matrix.mul_apply,Matrix.transpose_apply,Matrix.mulVec,dotProduct]
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  funext i
  congr 1
  funext j
  ring
lemma weighted_trace_complement (K D : Matrix ι ι ℝ) (hK : K.PosDef)
    (u : ι→ℝ) (hu : u ⬝ᵥ u=1) (W : Matrix ι κ ℝ)
    (hW : W.transpose*W=1) (horth : W.transpose *ᵥ u=0)
    (hcomplete : W*W.transpose+vecMulVec u u=1) :
    Matrix.trace ((W.transpose*K*W)⁻¹*(W.transpose*D*W)) =
      Matrix.trace (K⁻¹*D)-quad D (K⁻¹ *ᵥ u)/quad K⁻¹ u := by
  let U : Matrix ι (Fin 1) ℝ := oneColumn u
  have hu0 : u≠0 := by intro hz; simpa [hz] using hu
  have ha : 0<quad K⁻¹ u := by
    simpa only [quad,star_trivial] using hK.inv.dotProduct_mulVec_pos hu0
  have hUW : U.transpose*W=0 := by
    ext i j
    have hh := congrFun horth j
    change (∑ l, u l*W l j)=0
    simpa only [Matrix.mulVec, dotProduct,Matrix.transpose_apply,Pi.zero_apply,mul_comm] using hh
  have hcomplete' : W*W.transpose+U*U.transpose=1 := by
    convert hcomplete using 1
    ext i j
    simp only [U,oneColumn,Matrix.of_apply,Matrix.add_apply,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_one,
      vecMulVec_apply]
  have hC := OMA.GyroComplementPreparation.posDef_compression K hK W hW
  have ht := OMA.GyroSchurPreparation.complementary_inverse_trace_one
    K K⁻¹ D U W (W.transpose*K*W)⁻¹ (quad K⁻¹ u)
    (Matrix.nonsing_inv_mul K (isUnit_iff_ne_zero.mpr hK.det_pos.ne'))
    hUW hcomplete' (column_sandwich K⁻¹ u u) ha.ne'
    (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hC.det_pos.ne'))
  have hR : (K⁻¹).transpose=K⁻¹ := by
    simpa only [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial] using hK.inv.isHermitian
  have hnum : (U.transpose*K⁻¹*D*K⁻¹*U) 0 0=quad D (K⁻¹ *ᵥ u) := by
    calc
      _=((oneColumn u).transpose*(K⁻¹*D*K⁻¹)*(oneColumn u)) 0 0 := by
        simp only [U,Matrix.mul_assoc]
      _=quad ((K⁻¹).transpose*D*K⁻¹) u := by rw [column_sandwich,hR];rfl
      _=quad D (K⁻¹ *ᵥ u) := quad_congruence _ _ _
  rwa [hnum] at ht
end OMA.GyroGeometryPreparation

namespace OMA.GyroGeometryPreparation
open Matrix
lemma exists_zero_trace_compression {n : ℕ}
    (K D : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (hK : K.PosDef)
    (hD : D.transpose=D) (htr : Matrix.trace D=0)
    (hT : 0≤Matrix.trace (K⁻¹*D)) :
    ∃u : Fin (n+1)→ℝ,∃W : Matrix (Fin (n+1)) (Fin n) ℝ,
      u ⬝ᵥ u=1 ∧ W.transpose*W=1 ∧ W.transpose *ᵥ u=0 ∧
      W*W.transpose+vecMulVec u u=1 ∧
      Matrix.trace (W.transpose*D*W)=0 ∧
      Matrix.trace ((W.transpose*K*W)⁻¹*(W.transpose*D*W))∈
        Set.Icc 0 (Matrix.trace (K⁻¹*D)) := by
  obtain ⟨u,hu,hnull,hq⟩ := exists_unit_zero_trace_direction D K⁻¹ hD hK.inv htr hT
  obtain ⟨W,hW,horth,hcomplete⟩ :=
    OMA.GyroComplementPreparation.exists_orthogonal_complement u hu
  refine ⟨u,W,hu,hW,horth,hcomplete,?_,?_⟩
  · rw [OMA.GyroComplementPreparation.trace_complement D W u hcomplete,htr]
    change 0-quad D u=0
    rw [hnull,sub_zero]
  · rw [weighted_trace_complement K D hK u hu W hW horth hcomplete]
    exact ⟨sub_nonneg.mpr hq.2,sub_le_self _ hq.1⟩
end OMA.GyroGeometryPreparation

namespace OMA.GyroGeometryPreparation
open Matrix
lemma exists_zero_trace_codim_two_compression {n : ℕ}
    (K D : Matrix (Fin (n+2)) (Fin (n+2)) ℝ) (hK : K.PosDef)
    (hD : D.transpose=D) (htr : Matrix.trace D=0)
    (hT : 0≤Matrix.trace (K⁻¹*D)) :
    ∃W : Matrix (Fin (n+2)) (Fin n) ℝ,
      W.transpose*W=1 ∧ Matrix.trace (W.transpose*D*W)=0 ∧
      Matrix.trace ((W.transpose*K*W)⁻¹*(W.transpose*D*W))∈
        Set.Icc 0 (Matrix.trace (K⁻¹*D)) := by
  obtain ⟨u,A,hu,hA,huA,hcomplete,hDtr,hT1⟩ :=
    exists_zero_trace_compression K D hK hD htr hT
  have hK1 := OMA.GyroComplementPreparation.posDef_compression K hK A hA
  have hD1 : (A.transpose*D*A).transpose=A.transpose*D*A := by
    rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,hD]
    simp only [Matrix.mul_assoc]
  obtain ⟨v,B,hv,hB,hvB,hcomplete2,hDtr2,hT2⟩ :=
    exists_zero_trace_compression (A.transpose*K*A) (A.transpose*D*A) hK1 hD1 hDtr hT1.1
  refine ⟨A*B,?_,?_,?_⟩
  · rw [Matrix.transpose_mul]
    calc
      B.transpose*A.transpose*(A*B)=B.transpose*(A.transpose*A)*B := by simp only [Matrix.mul_assoc]
      _=1 := by rw [hA,Matrix.mul_one,hB]
  · simpa only [Matrix.transpose_mul,Matrix.mul_assoc] using hDtr2
  · have ht : Matrix.trace (((A*B).transpose*K*(A*B))⁻¹*((A*B).transpose*D*(A*B)))∈
        Set.Icc 0 (Matrix.trace ((A.transpose*K*A)⁻¹*(A.transpose*D*A))) := by
      simpa only [Matrix.transpose_mul,Matrix.mul_assoc] using hT2
    exact ⟨ht.1,ht.2.trans hT1.2⟩
end OMA.GyroGeometryPreparation
namespace OMA.GyroFramePreparation
open Matrix
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
def pairColumns (u v : ι→ℝ) : Matrix ι (Fin 2) ℝ :=
  Matrix.of fun i j => if j=0 then u i else v i
lemma pairColumns_mul_transpose (u v : ι→ℝ) :
    pairColumns u v*(pairColumns u v).transpose=vecMulVec u u+vecMulVec v v := by
  ext i j
  simp [Matrix.mul_apply,Fin.sum_univ_two,pairColumns,vecMulVec_apply]
lemma pairColumns_transpose_mul (u v : ι→ℝ)
    (hu : u ⬝ᵥ u=1) (hv : v ⬝ᵥ v=1) (huv : u ⬝ᵥ v=0) :
    (pairColumns u v).transpose*pairColumns u v=1 := by
  ext i j
  fin_cases i <;> fin_cases j
  · simpa [pairColumns,Matrix.mul_apply,dotProduct] using hu
  · simpa [pairColumns,Matrix.mul_apply,dotProduct] using huv
  · simpa [pairColumns,Matrix.mul_apply,dotProduct,mul_comm] using huv
  · simpa [pairColumns,Matrix.mul_apply,dotProduct] using hv
lemma conjugate_vecMulVec (A : Matrix ι κ ℝ) (v : κ→ℝ) :
    A*vecMulVec v v*A.transpose=vecMulVec (A *ᵥ v) (A *ᵥ v) := by
  ext i j
  simp only [Matrix.mul_apply,Matrix.transpose_apply,vecMulVec_apply,Matrix.mulVec,dotProduct]
  simp only [Finset.sum_mul,Finset.mul_sum]
  congr 1
  funext a
  congr 1
  funext b
  ring
lemma compose_complement_frame
    {ν : Type*} [Fintype ν] [DecidableEq ι] [DecidableEq κ] [DecidableEq ν]
    (A : Matrix ι κ ℝ) (B : Matrix κ ν ℝ) (u : ι→ℝ) (v : κ→ℝ)
    (hu : u ⬝ᵥ u=1) (hv : v ⬝ᵥ v=1)
    (hA : A.transpose*A=1) (hB : B.transpose*B=1)
    (hAu : A.transpose *ᵥ u=0) (hBv : B.transpose *ᵥ v=0)
    (hcompleteA : A*A.transpose+vecMulVec u u=1)
    (hcompleteB : B*B.transpose+vecMulVec v v=1) :
    let U := pairColumns u (A *ᵥ v)
    let W := A*B
    U.transpose*U=1 ∧ W.transpose*W=1 ∧ U.transpose*W=0 ∧
      W*W.transpose+U*U.transpose=1 := by
  dsimp only
  have hw : (A *ᵥ v) ⬝ᵥ (A *ᵥ v)=1 := by
    have hh := Matrix.dotProduct_transpose_mulVec A v (A *ᵥ v)
    rw [Matrix.mulVec_mulVec,hA,Matrix.one_mulVec,hv] at hh
    exact hh.symm
  have huw : u ⬝ᵥ (A *ᵥ v)=0 := by
    have hh := Matrix.dotProduct_transpose_mulVec A v u
    rw [hAu,dotProduct_zero] at hh
    simpa only [dotProduct_comm] using hh.symm
  refine ⟨pairColumns_transpose_mul u _ hu hw huw,?_,?_,?_⟩
  · rw [Matrix.transpose_mul]
    calc
      B.transpose*A.transpose*(A*B)=B.transpose*(A.transpose*A)*B := by simp only [Matrix.mul_assoc]
      _=1 := by rw [hA,Matrix.mul_one,hB]
  · have hWu : (A*B).transpose *ᵥ u=0 := by
      rw [Matrix.transpose_mul,← Matrix.mulVec_mulVec,hAu,Matrix.mulVec_zero]
    have hWw : (A*B).transpose *ᵥ (A *ᵥ v)=0 := by
      rw [Matrix.transpose_mul,← Matrix.mulVec_mulVec (A *ᵥ v) B.transpose A.transpose,
        Matrix.mulVec_mulVec v A.transpose A,hA,Matrix.one_mulVec,hBv]
    ext i j
    fin_cases i
    · have hh := congrFun hWu j
      change (∑ k, u k*(A*B) k j)=0
      simpa only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,mul_comm,Pi.zero_apply] using hh
    · have hh := congrFun hWw j
      change (∑ k, (A *ᵥ v) k*(A*B) k j)=0
      simpa only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,mul_comm,Pi.zero_apply] using hh
  · rw [pairColumns_mul_transpose,← conjugate_vecMulVec]
    calc
      (A*B)*(A*B).transpose+(vecMulVec u u+A*vecMulVec v v*A.transpose)=
          A*(B*B.transpose+vecMulVec v v)*A.transpose+vecMulVec u u := by
            simp only [Matrix.transpose_mul,Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc]
            abel
      _=1 := by rw [hcompleteB,Matrix.mul_one,hcompleteA]
end OMA.GyroFramePreparation

namespace OMA.GyroGeometryPreparation
open Matrix
lemma trace_complementary_compressions
    {ι κ ν : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype ν]
    (D : Matrix ι ι ℝ) (U : Matrix ι κ ℝ) (W : Matrix ι ν ℝ)
    (hcomplete : W*W.transpose+U*U.transpose=1) :
    Matrix.trace (W.transpose*D*W)+Matrix.trace (U.transpose*D*U)=Matrix.trace D := by
  have hh := congrArg (fun M => Matrix.trace (M*D)) hcomplete
  simp only [Matrix.add_mul,Matrix.trace_add,Matrix.one_mul] at hh
  have hW := Matrix.trace_mul_comm W (W.transpose*D)
  have hU := Matrix.trace_mul_comm U (U.transpose*D)
  calc
    _=Matrix.trace (W*(W.transpose*D))+Matrix.trace (U*(U.transpose*D)) := by
      simpa only [Matrix.mul_assoc] using congrArg₂ (fun a b : ℝ => a+b) hW.symm hU.symm
    _=Matrix.trace D := by simpa only [Matrix.mul_assoc] using hh
lemma exists_zero_trace_two_plane {n : ℕ}
    (K D : Matrix (Fin (n+2)) (Fin (n+2)) ℝ) (hK : K.PosDef)
    (hD : D.transpose=D) (htr : Matrix.trace D=0)
    (hT : 0≤Matrix.trace (K⁻¹*D)) :
    ∃U : Matrix (Fin (n+2)) (Fin 2) ℝ,∃W : Matrix (Fin (n+2)) (Fin n) ℝ,
      U.transpose*U=1 ∧ W.transpose*W=1 ∧ U.transpose*W=0 ∧
      W*W.transpose+U*U.transpose=1 ∧
      Matrix.trace (U.transpose*D*U)=0 ∧ Matrix.trace (W.transpose*D*W)=0 ∧
      Matrix.trace ((W.transpose*K*W)⁻¹*(W.transpose*D*W))∈
        Set.Icc 0 (Matrix.trace (K⁻¹*D)) ∧
      Matrix.trace ((U.transpose*K⁻¹*U)⁻¹*(U.transpose*K⁻¹*D*K⁻¹*U))∈
        Set.Icc 0 (Matrix.trace (K⁻¹*D)) := by
  obtain ⟨u,A,hu,hA,huA,hcomplete,hDtr,hT1⟩ :=
    exists_zero_trace_compression K D hK hD htr hT
  have hK1 := OMA.GyroComplementPreparation.posDef_compression K hK A hA
  have hD1 : (A.transpose*D*A).transpose=A.transpose*D*A := by
    rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,hD]
    simp only [Matrix.mul_assoc]
  obtain ⟨v,B,hv,hB,hvB,hcomplete2,hDtr2,hT2⟩ :=
    exists_zero_trace_compression (A.transpose*K*A) (A.transpose*D*A) hK1 hD1 hDtr hT1.1
  let U := OMA.GyroFramePreparation.pairColumns u (A *ᵥ v)
  let W := A*B
  obtain ⟨hUU,hWW,hUW,hcomp⟩ := OMA.GyroFramePreparation.compose_complement_frame
    A B u v hu hv hA hB huA hvB hcomplete hcomplete2
  have hWtr : Matrix.trace (W.transpose*D*W)=0 := by
    simpa only [W,Matrix.transpose_mul,Matrix.mul_assoc] using hDtr2
  have hWT : Matrix.trace ((W.transpose*K*W)⁻¹*(W.transpose*D*W))∈
      Set.Icc 0 (Matrix.trace (K⁻¹*D)) := by
    have ht : Matrix.trace ((W.transpose*K*W)⁻¹*(W.transpose*D*W))∈
        Set.Icc 0 (Matrix.trace ((A.transpose*K*A)⁻¹*(A.transpose*D*A))) := by
      simpa only [W,Matrix.transpose_mul,Matrix.mul_assoc] using hT2
    exact ⟨ht.1,ht.2.trans hT1.2⟩
  refine ⟨U,W,hUU,hWW,hUW,hcomp,?_,hWtr,hWT,?_⟩
  · have hh := trace_complementary_compressions D U W hcomp
    rw [hWtr,htr,zero_add] at hh
    exact hh
  · have hKU := OMA.GyroComplementPreparation.posDef_compression K⁻¹ hK.inv U hUU
    have hKW := OMA.GyroComplementPreparation.posDef_compression K hK W hWW
    have ht := OMA.GyroSchurPreparation.complementary_inverse_trace K K⁻¹ D U W
      (U.transpose*K⁻¹*U)⁻¹ (W.transpose*K*W)⁻¹
      (Matrix.nonsing_inv_mul K (isUnit_iff_ne_zero.mpr hK.det_pos.ne')) hUW hcomp
      (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hKU.det_pos.ne'))
      (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hKW.det_pos.ne'))
    constructor <;> linarith [hWT.1,hWT.2]
end OMA.GyroGeometryPreparation
namespace OMA.GyroPositiveTracePreparation
open Matrix
lemma trace_mul_pos {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A B : Matrix ι ι ℝ) (hA : A.PosDef) (hB : B.PosDef) :
    0<Matrix.trace (A*B) := by
  classical
  let V := hA.isHermitian.eigenvectorUnitary
  let U : Matrix ι ι ℝ := V
  let r := hA.isHermitian.eigenvalues
  have hUt : U.transpose*U=1 := by
    simpa only [U,Unitary.coe_star,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial]
      using Unitary.coe_star_mul_self V
  have hUU : U*U.transpose=1 := by
    simpa only [U,Unitary.coe_star,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial]
      using Unitary.coe_mul_star_self V
  have hdiag : A=U*Matrix.diagonal r*U.transpose := by
    simpa only [Unitary.conjStarAlgAut_apply,U,V,r,Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial,RCLike.ofReal_real_eq_id,Function.id_comp] using hA.isHermitian.spectral_theorem
  have hinj : Function.Injective U.mulVec := by
    intro v w h
    have hh := congrArg (fun z => U.transpose *ᵥ z) h
    simpa only [Matrix.mulVec_mulVec,hUt,Matrix.one_mulVec] using hh
  have hB' : (U.transpose*B*U).PosDef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hB.conjTranspose_mul_mul_same hinj
  have heq : Matrix.trace (A*B)=Matrix.trace (Matrix.diagonal r*(U.transpose*B*U)) := by
    rw [hdiag]
    simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm U (Matrix.diagonal r*U.transpose*B)
  rw [heq]
  simpa only [Matrix.trace,Matrix.diag,Matrix.diagonal_mul] using
    (Finset.sum_pos (s := Finset.univ) (f := fun i => r i*(U.transpose*B*U) i i)
      (fun i _ => mul_pos (hA.eigenvalues_pos i) hB'.diag_pos) Finset.univ_nonempty)
lemma trace_mul_add_smul_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B C : Matrix ι ι ℝ) (t : ℝ)
    (hAB : 0≤Matrix.trace (A*B)) (hAC : 0<Matrix.trace (A*C)) (ht : 0<t) :
    0<Matrix.trace (A*(B+t • C)) := by
  rw [Matrix.mul_add,Matrix.mul_smul,Matrix.trace_add,Matrix.trace_smul]
  exact add_pos_of_nonneg_of_pos hAB (mul_pos ht hAC)
lemma compressed_square_posDef {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (R : Matrix ι ι ℝ) (hR : R.PosDef) (U : Matrix ι κ ℝ)
    (hU : U.transpose*U=1) : (U.transpose*R*R*U).PosDef := by
  have hRinj := Matrix.mulVec_injective_of_isUnit hR.isUnit
  have hUinj : Function.Injective U.mulVec := by
    intro v w h
    have hh := congrArg (fun z => U.transpose *ᵥ z) h
    simpa only [Matrix.mulVec_mulVec,hU,Matrix.one_mulVec] using hh
  have hRUinj : Function.Injective (R*U).mulVec := by
    intro v w h
    apply hUinj
    apply hRinj
    simpa only [Matrix.mulVec_mulVec] using h
  have hRs : R.transpose=R := by
    simpa only [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial] using hR.isHermitian
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial,Matrix.transpose_mul,hRs,
    Matrix.mul_assoc] using Matrix.PosDef.conjTranspose_mul_self (R*U) hRUinj
lemma compression_shift {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (D : Matrix ι ι ℝ) (U : Matrix ι κ ℝ) (t : ℝ) :
    U.transpose*(D+t • (1 : Matrix ι ι ℝ))*U=
      U.transpose*D*U+t • (U.transpose*U) := by
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_one,Matrix.one_mul]
lemma weighted_compression_shift {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (R D : Matrix ι ι ℝ) (U : Matrix ι κ ℝ) (t : ℝ) :
    U.transpose*R*(D+t • (1 : Matrix ι ι ℝ))*R*U=
      U.transpose*R*D*R*U+t • (U.transpose*R*R*U) := by
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_one,Matrix.one_mul]
lemma trace_weighted_shift_pos {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (D : Matrix ι ι ℝ) (A : Matrix κ κ ℝ) (hA : A.PosDef)
    (U : Matrix ι κ ℝ) (hU : U.transpose*U=1) (t : ℝ) (ht : 0<t)
    (hbase : 0≤Matrix.trace (A*(U.transpose*D*U))) :
    0<Matrix.trace (A*(U.transpose*(D+t • (1 : Matrix ι ι ℝ))*U)) := by
  rw [compression_shift,hU]
  apply trace_mul_add_smul_pos _ _ _ _ hbase _ ht
  simpa only [Matrix.mul_one] using hA.trace_pos
lemma fast_trace_shift_pos {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (R D : Matrix ι ι ℝ) (hR : R.PosDef)
    (U : Matrix ι κ ℝ) (hU : U.transpose*U=1) (t : ℝ) (ht : 0<t)
    (hbase : 0≤Matrix.trace ((U.transpose*R*U)⁻¹*(U.transpose*R*D*R*U))) :
    0<Matrix.trace ((U.transpose*R*U)⁻¹*
      (U.transpose*R*(D+t • (1 : Matrix ι ι ℝ))*R*U)) := by
  have hUinj : Function.Injective U.mulVec := by
    intro v w h
    have hh := congrArg (fun z => U.transpose *ᵥ z) h
    simpa only [Matrix.mulVec_mulVec,hU,Matrix.one_mulVec] using hh
  have hF : (U.transpose*R*U).PosDef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hR.conjTranspose_mul_mul_same hUinj
  rw [weighted_compression_shift]
  exact trace_mul_add_smul_pos _ _ _ _ hbase
    (trace_mul_pos _ _ hF.inv (compressed_square_posDef R hR U hU)) ht
end OMA.GyroPositiveTracePreparation

namespace OMA.GyroGeometryPreparation
open Matrix
lemma exists_strict_two_plane_of_shift {n : ℕ} (hn : 0<n)
    (K D D₀ : Matrix (Fin (n+2)) (Fin (n+2)) ℝ) (hK : K.PosDef)
    (t : ℝ) (ht : 0<t) (hshift : D=D₀+t • (1 : Matrix (Fin (n+2)) (Fin (n+2)) ℝ))
    (hD₀ : D₀.transpose=D₀) (htr : Matrix.trace D₀=0)
    (hT : 0≤Matrix.trace (K⁻¹*D₀)) :
    ∃U : Matrix (Fin (n+2)) (Fin 2) ℝ,∃W : Matrix (Fin (n+2)) (Fin n) ℝ,
      U.transpose*U=1 ∧ W.transpose*W=1 ∧ U.transpose*W=0 ∧
      W*W.transpose+U*U.transpose=1 ∧
      0<Matrix.trace (U.transpose*D*U) ∧ 0<Matrix.trace (W.transpose*D*W) ∧
      0<Matrix.trace ((W.transpose*K*W)⁻¹*(W.transpose*D*W)) ∧
      0<Matrix.trace ((U.transpose*K⁻¹*U)⁻¹*(U.transpose*K⁻¹*D*K⁻¹*U)) := by
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  obtain ⟨U,W,hU,hW,hUW,hcomplete,htrU,htrW,hTW,hTU⟩ :=
    exists_zero_trace_two_plane K D₀ hK hD₀ htr hT
  refine ⟨U,W,hU,hW,hUW,hcomplete,?_,?_,?_,?_⟩
  · rw [hshift]
    simpa only [Matrix.one_mul] using
      OMA.GyroPositiveTracePreparation.trace_weighted_shift_pos D₀ 1 Matrix.PosDef.one U hU t ht
        (by simpa only [Matrix.one_mul,htrU] using (le_refl (0 : ℝ)))
  · rw [hshift]
    simpa only [Matrix.one_mul] using
      OMA.GyroPositiveTracePreparation.trace_weighted_shift_pos D₀ 1 Matrix.PosDef.one W hW t ht
        (by simpa only [Matrix.one_mul,htrW] using (le_refl (0 : ℝ)))
  · rw [hshift]
    exact OMA.GyroPositiveTracePreparation.trace_weighted_shift_pos D₀ _
      (OMA.GyroComplementPreparation.posDef_compression K hK W hW).inv W hW t ht hTW.1
  · rw [hshift]
    exact OMA.GyroPositiveTracePreparation.fast_trace_shift_pos K⁻¹ D₀ hK.inv U hU t ht hTU.1
end OMA.GyroGeometryPreparation

namespace OMA.GyroGeometryPreparation
open Matrix
lemma posDef_compressed_sandwich {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (R S : Matrix ι ι ℝ) (hR : R.PosDef) (hS : S.PosDef)
    (U : Matrix ι κ ℝ) (hU : U.transpose*U=1) :
    (U.transpose*R*S*R*U).PosDef := by
  have hRinj := Matrix.mulVec_injective_of_isUnit hR.isUnit
  have hUinj := OMA.GyroComplementPreparation.mulVec_injective_of_orthonormal_columns U hU
  have hRUinj : Function.Injective (R*U).mulVec := by
    intro v w h
    apply hUinj
    apply hRinj
    simpa only [Matrix.mulVec_mulVec] using h
  have hRs : R.transpose=R := by
    simpa only [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial] using hR.isHermitian
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial,Matrix.transpose_mul,hRs,
    Matrix.mul_assoc] using hS.conjTranspose_mul_mul_same hRUinj
lemma exists_strict_two_plane_of_posDef_shift {n : ℕ} (hn : 0<n)
    (K D D₀ S : Matrix (Fin (n+2)) (Fin (n+2)) ℝ) (hK : K.PosDef)
    (hS : S.PosDef) (hshift : D=D₀+S)
    (hD₀ : D₀.transpose=D₀) (htr : Matrix.trace D₀=0)
    (hT : 0≤Matrix.trace (K⁻¹*D₀)) :
    ∃U : Matrix (Fin (n+2)) (Fin 2) ℝ,∃W : Matrix (Fin (n+2)) (Fin n) ℝ,
      U.transpose*U=1 ∧ W.transpose*W=1 ∧ U.transpose*W=0 ∧
      W*W.transpose+U*U.transpose=1 ∧
      0<Matrix.trace (U.transpose*D*U) ∧ 0<Matrix.trace (W.transpose*D*W) ∧
      0<Matrix.trace ((W.transpose*K*W)⁻¹*(W.transpose*D*W)) ∧
      0<Matrix.trace ((U.transpose*K⁻¹*U)⁻¹*(U.transpose*K⁻¹*D*K⁻¹*U)) := by
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  obtain ⟨U,W,hU,hW,hUW,hcomplete,htrU,htrW,hTW,hTU⟩ :=
    exists_zero_trace_two_plane K D₀ hK hD₀ htr hT
  have hSU := OMA.GyroComplementPreparation.posDef_compression S hS U hU
  have hSW := OMA.GyroComplementPreparation.posDef_compression S hS W hW
  have hFU := OMA.GyroComplementPreparation.posDef_compression K⁻¹ hK.inv U hU
  have hCW := OMA.GyroComplementPreparation.posDef_compression K hK W hW
  have hSE := posDef_compressed_sandwich K⁻¹ S hK.inv hS U hU
  refine ⟨U,W,hU,hW,hUW,hcomplete,?_,?_,?_,?_⟩
  · rw [hshift,Matrix.mul_add,Matrix.add_mul,Matrix.trace_add,htrU,zero_add]
    exact hSU.trace_pos
  · rw [hshift,Matrix.mul_add,Matrix.add_mul,Matrix.trace_add,htrW,zero_add]
    exact hSW.trace_pos
  · rw [hshift,Matrix.mul_add,Matrix.add_mul,Matrix.mul_add,Matrix.trace_add]
    exact add_pos_of_nonneg_of_pos hTW.1 (OMA.GyroPositiveTracePreparation.trace_mul_pos _ _ hCW.inv hSW)
  · simp only [hshift,Matrix.mul_add,Matrix.add_mul,Matrix.trace_add]
    exact add_pos_of_nonneg_of_pos hTU.1 (OMA.GyroPositiveTracePreparation.trace_mul_pos _ _ hFU.inv hSE)
end OMA.GyroGeometryPreparation

namespace OMA.GyroMinNormalizationPreparation
open Matrix
lemma min_normalization (a b c d : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) :
    let t := min (a/c) (b/d)
    0<t ∧ 0≤a-t*c ∧ 0≤b-t*d ∧ (a-t*c=0 ∨ b-t*d=0) := by
  dsimp only
  refine ⟨lt_min (div_pos ha hc) (div_pos hb hd),?_,?_,?_⟩
  · exact sub_nonneg.mpr ((le_div_iff₀ hc).mp (min_le_left _ _))
  · exact sub_nonneg.mpr ((le_div_iff₀ hd).mp (min_le_right _ _))
  · rcases le_total (a/c) (b/d) with h|h
    · left
      rw [min_eq_left h,div_mul_cancel₀ _ hc.ne',sub_self]
    · right
      rw [min_eq_right h,div_mul_cancel₀ _ hd.ne',sub_self]
lemma matrix_min_normalization {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (R D : Matrix ι ι ℝ) (hR : R.PosDef) (hD : D.transpose=D)
    (htrace : 0<D.trace) (hweighted : 0<(R*D).trace) :
    ∃t : ℝ,∃D₀ : Matrix ι ι ℝ,0<t ∧ D=D₀+t • (1 : Matrix ι ι ℝ) ∧
      D₀.transpose=D₀ ∧ 0≤D₀.trace ∧ 0≤(R*D₀).trace ∧
      (D₀.trace=0 ∨ (R*D₀).trace=0) := by
  let t := min (D.trace/(Fintype.card ι : ℝ)) ((R*D).trace/R.trace)
  let D₀ := D-t • (1 : Matrix ι ι ℝ)
  have hcard : 0<(Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hs := min_normalization D.trace (R*D).trace (Fintype.card ι : ℝ) R.trace
    htrace hweighted hcard hR.trace_pos
  change 0<t ∧ _ at hs
  have he₀ : D₀.trace=D.trace-t*(Fintype.card ι : ℝ) := by
    simp only [D₀,Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_one,smul_eq_mul]
  have he₁ : (R*D₀).trace=(R*D).trace-t*R.trace := by
    simp only [D₀,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,
      Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul]
  refine ⟨t,D₀,hs.1,?_,?_,?_,?_,?_⟩
  · dsimp only [D₀]; abel
  · simp only [D₀,Matrix.transpose_sub,Matrix.transpose_smul,hD,Matrix.transpose_one]
  · rw [he₀]; exact hs.2.1
  · rw [he₁]; exact hs.2.2.1
  · rw [he₀,he₁]; exact hs.2.2.2
lemma exchanged_traces {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K Q R D : Matrix ι ι ℝ) (hQ : Q*Q=R) (hInv : K*Q*Q=1)
    (hz : (R*D).trace=0) (hn : 0≤D.trace) :
    (Q*D*Q).trace=0 ∧ 0≤(K*(Q*D*Q)).trace := by
  constructor
  · rw [OMA.GyroExchangePreparation.trace_congruence,hQ,hz]
  · rw [OMA.GyroExchangePreparation.trace_inverse_congruence K Q D
      (OMA.GyroExchangePreparation.square_inverse_other K Q hInv)]
    exact hn
end OMA.GyroMinNormalizationPreparation

namespace OMA.GyroSquareRootPreparation
open Matrix
lemma exists_posDef_square_root {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Matrix ι ι ℝ) (hR : R.PosDef) :
    ∃Q : Matrix ι ι ℝ,Q.PosDef ∧ Q*Q=R := by
  classical
  let V := hR.isHermitian.eigenvectorUnitary
  let U : Matrix ι ι ℝ := V
  let r := hR.isHermitian.eigenvalues
  let q : ι→ℝ := fun i => Real.sqrt (r i)
  have hUt : U.transpose*U=1 := by
    simpa only [U,Unitary.coe_star,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial]
      using Unitary.coe_star_mul_self V
  have hUU : U*U.transpose=1 := by
    simpa only [U,Unitary.coe_star,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial]
      using Unitary.coe_mul_star_self V
  have hdiag : R=U*Matrix.diagonal r*U.transpose := by
    simpa only [Unitary.conjStarAlgAut_apply,U,V,r,Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial,RCLike.ofReal_real_eq_id,Function.id_comp] using hR.isHermitian.spectral_theorem
  have hq : ∀i,0<q i := fun i => Real.sqrt_pos.mpr (hR.eigenvalues_pos i)
  have hinj : Function.Injective U.transpose.mulVec := by
    intro v w h
    have hh := congrArg (fun z => U *ᵥ z) h
    simpa only [Matrix.mulVec_mulVec,hUU,Matrix.one_mulVec] using hh
  have hQ : (U*Matrix.diagonal q*U.transpose).PosDef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial,Matrix.transpose_transpose] using
      (Matrix.PosDef.diagonal hq).conjTranspose_mul_mul_same hinj
  refine ⟨U*Matrix.diagonal q*U.transpose,hQ,?_⟩
  have hsq : Matrix.diagonal q*Matrix.diagonal q=Matrix.diagonal r := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact Real.mul_self_sqrt (hR.eigenvalues_pos i).le
  calc
    _=U*Matrix.diagonal q*(U.transpose*U)*Matrix.diagonal q*U.transpose := by simp only [Matrix.mul_assoc]
    _=U*(Matrix.diagonal q*Matrix.diagonal q)*U.transpose := by rw [hUt];simp only [Matrix.mul_one,Matrix.mul_assoc]
    _=R := by rw [hsq,←hdiag]
end OMA.GyroSquareRootPreparation

namespace OMA.GyroModalPreparation
open Matrix
lemma modal_skew_step_of_posDef_shift {n : ℕ} (hn : 0<n)
    (ih : ∀K D : Matrix (Fin n) (Fin n) ℝ,K.PosDef→D.transpose=D→
      0<Matrix.trace D→0<Matrix.trace (K⁻¹*D)→
      ∃G : Matrix (Fin n) (Fin n) ℝ,G.transpose= -G ∧ modalPositive K D G)
    (K D D₀ S : Matrix (Fin (n+2)) (Fin (n+2)) ℝ)
    (hK : K.PosDef) (hD : D.transpose=D) (hS : S.PosDef) (hshift : D=D₀+S)
    (hD₀ : D₀.transpose=D₀) (htr : Matrix.trace D₀=0) (hT : 0≤Matrix.trace (K⁻¹*D₀)) :
    ∃G : Matrix (Fin (n+2)) (Fin (n+2)) ℝ,G.transpose= -G ∧ modalPositive K D G := by
  obtain ⟨U,W,hU,hW,hUW,hcomplete,hfast,hslow,hslowK,hfastK⟩ :=
    OMA.GyroGeometryPreparation.exists_strict_two_plane_of_posDef_shift hn K D D₀ S hK hS hshift hD₀ htr hT
  have hK₁ := OMA.GyroComplementPreparation.posDef_compression K hK W hW
  have hD₁ : (W.transpose*D*W).transpose=W.transpose*D*W := by
    rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,hD]
    simp only [Matrix.mul_assoc]
  obtain ⟨H,hH,hmodal⟩ := ih (W.transpose*K*W) (W.transpose*D*W) hK₁ hD₁ hslow hslowK
  exact exists_modal_skew_from_frame K hK U W hU hW hUW hcomplete D hD hfast hfastK H hH hmodal
lemma modal_skew_induction_step {n : ℕ} (hn : 0<n)
    (ih : ∀K D : Matrix (Fin n) (Fin n) ℝ,K.PosDef→D.transpose=D→
      0<Matrix.trace D→0<Matrix.trace (K⁻¹*D)→
      ∃G : Matrix (Fin n) (Fin n) ℝ,G.transpose= -G ∧ modalPositive K D G)
    (K D : Matrix (Fin (n+2)) (Fin (n+2)) ℝ)
    (hK : K.PosDef) (hD : D.transpose=D)
    (htr : 0<Matrix.trace D) (hT : 0<Matrix.trace (K⁻¹*D)) :
    ∃G : Matrix (Fin (n+2)) (Fin (n+2)) ℝ,G.transpose= -G ∧ modalPositive K D G := by
  obtain ⟨t,D₀,ht,hshift,hD₀,htr₀,hT₀,hzero⟩ :=
    OMA.GyroMinNormalizationPreparation.matrix_min_normalization K⁻¹ D hK.inv hD htr hT
  rcases hzero with hzero|hzero
  · exact modal_skew_step_of_posDef_shift hn ih K D D₀ (t • 1) hK hD
      (Matrix.PosDef.one.smul ht) hshift hD₀ hzero hT₀
  · obtain ⟨Q,hQ,hQQ⟩ := OMA.GyroSquareRootPreparation.exists_posDef_square_root K⁻¹ hK.inv
    have hQs : Q.transpose=Q := by
      simpa only [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial] using hQ.isHermitian
    have hKunit := isUnit_iff_ne_zero.mpr hK.det_pos.ne'
    have hKQQ : K*Q*Q=1 := by rw [Matrix.mul_assoc,hQQ,Matrix.mul_nonsing_inv K hKunit]
    have htrace := OMA.GyroMinNormalizationPreparation.exchanged_traces K Q K⁻¹ D₀ hQQ hKQQ hzero htr₀
    have hnewshift : Q*D*Q=Q*D₀*Q+t • K⁻¹ := by
      rw [hshift,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,hQQ]
    have hDnew : (Q*D*Q).transpose=Q*D*Q := by
      rw [Matrix.transpose_mul,Matrix.transpose_mul,hQs,hD]
      simp only [Matrix.mul_assoc]
    have hD₀new : (Q*D₀*Q).transpose=Q*D₀*Q := by
      rw [Matrix.transpose_mul,Matrix.transpose_mul,hQs,hD₀]
      simp only [Matrix.mul_assoc]
    have hweighted : 0≤Matrix.trace ((K⁻¹)⁻¹*(Q*D₀*Q)) := by
      rw [Matrix.nonsing_inv_nonsing_inv K hKunit]
      exact htrace.2
    apply exists_modal_skew_exchange_back K D Q hK hQ hQQ
    exact modal_skew_step_of_posDef_shift hn ih K⁻¹ (Q*D*Q) (Q*D₀*Q) (t • K⁻¹)
      hK.inv hDnew (hK.inv.smul ht) hnewshift hD₀new htrace.1 hweighted
lemma exists_modal_skew : ∀n : ℕ,∀K D : Matrix (Fin n) (Fin n) ℝ,
    K.PosDef→D.transpose=D→0<Matrix.trace D→0<Matrix.trace (K⁻¹*D)→
      ∃G : Matrix (Fin n) (Fin n) ℝ,G.transpose= -G ∧ modalPositive K D G := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero =>
    intro K D hK hD htr hT
    have hz : Matrix.trace D=0 := by simp [Matrix.trace]
    linarith
  | one =>
    intro K D hK hD htr hT
    exact exists_modal_skew_one K D htr
  | more n ih ih₁ =>
    intro K D hK hD htr hT
    by_cases hn : n=0
    · subst n
      exact exists_modal_skew_two K D hK hD htr hT
    · exact modal_skew_induction_step (Nat.pos_of_ne_zero hn) ih K D hK hD htr hT
end OMA.GyroModalPreparation

open Filter Set Metric Topology
namespace OMA.ModalStabilityPreparation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

lemma eventually_modal_positive (C : E →L[ℂ] E) (Φ : E→ℝ) (hΦ : Continuous Φ)
    (hC : ∀(ζ : ℂ) (v : E),‖v‖=1 → C v=ζ • v → 0<Φ v) :
    ∀ᶠ B : E →L[ℂ] E in 𝓝 C,∀(ζ : ℂ) (v : E),‖v‖=1 → B v=ζ • v → 0<Φ v := by
  classical
  let R : ℝ := ‖C‖+1
  let K : Set (E × ℂ) := sphere 0 1 ×ˢ closedBall 0 R
  have hK : IsCompact K := (isCompact_sphere 0 1).prod (isCompact_closedBall 0 R)
  let F : Set ((E →L[ℂ] E) × (E × ℂ)) := {y | y.1 y.2.1=y.2.2 • y.2.1 ∧ Φ y.2.1≤0}
  have hF : IsClosed F := (isClosed_eq (by fun_prop) (by fun_prop)).inter
    (isClosed_le (hΦ.comp (continuous_fst.comp continuous_snd)) continuous_const)
  let bad := (closedBall C 1 ×ˢ K) ∩ F
  have hbad : IsCompact bad := ((isCompact_closedBall C 1).prod hK).inter_right hF
  have hCnot : C∉Prod.fst '' bad := by
    rintro ⟨⟨B,v,ζ⟩,⟨⟨hB,hv,hζ⟩,he,hvbad⟩,rfl⟩
    have hvnorm : ‖v‖=1 := by simpa only [mem_sphere_zero_iff_norm] using hv
    exact (not_lt_of_ge hvbad) (hC ζ v hvnorm he)
  have hevent : ∀ᶠ B in 𝓝 C,B∉Prod.fst '' bad :=
    (hbad.image continuous_fst).isClosed.isOpen_compl.mem_nhds hCnot
  filter_upwards [hevent,closedBall_mem_nhds C (by norm_num : (0 : ℝ)<1)] with B hBnot hB ζ v hvnorm he
  by_contra hpos
  have hBnorm : ‖B‖≤R := by
    have hBdist : ‖B-C‖≤1 := by simpa only [mem_closedBall,dist_eq_norm] using hB
    dsimp [R]
    linarith [norm_le_norm_sub_add B C]
  have hζ : ζ∈closedBall (0 : ℂ) R := by
    rw [mem_closedBall_zero_iff]
    have hζnorm : ‖ζ‖=‖B v‖ := by rw [he,norm_smul,hvnorm,mul_one]
    rw [hζnorm]
    exact (B.le_opNorm v).trans (by simpa only [hvnorm,mul_one] using hBnorm)
  apply hBnot
  refine ⟨(B,v,ζ),⟨⟨hB,?_,hζ⟩,he,le_of_not_gt hpos⟩,rfl⟩
  simpa only [mem_sphere_zero_iff_norm] using hvnorm
end OMA.ModalStabilityPreparation

namespace OMA.ModalStabilityPreparation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
lemma eventually_positive_eigenvalue_realpart (C A : E →L[ℂ] E) (Φ m : E→ℝ)
    (hΦ : Continuous Φ) (hm : ∀v : E,‖v‖=1 → 0 < m v)
    (hC : ∀(ζ : ℂ) (v : E),‖v‖=1 → C v=ζ • v → 0<Φ v)
    (henergy : ∀(ε : ℝ) (ζ : ℂ) (v : E),‖v‖=1 →
      C v+(ε : ℂ) • A v=ζ • v → ζ.re*m v=ε*Φ v) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,∀(ζ : ℂ) (v : E),‖v‖=1 →
      C v+(ε : ℂ) • A v=ζ • v → 0<ζ.re := by
  have ht : Tendsto (fun ε : ℝ => C+(ε : ℂ) • A) (𝓝 0) (𝓝 C) := by
    have hc : Continuous (fun ε : ℝ => C+(ε : ℂ) • A) := by fun_prop
    simpa only [Complex.ofReal_zero,zero_smul,add_zero] using hc.tendsto 0
  have hevent := ht.eventually (eventually_modal_positive C Φ hΦ hC)
  filter_upwards [hevent.filter_mono nhdsWithin_le_nhds,
    (show ∀ᶠ ε : ℝ in 𝓝[>] 0,0<ε from self_mem_nhdsWithin)] with ε hevent hε ζ v hv he
  have hp := hevent ζ v hv (by simpa only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply] using he)
  have hh := henergy ε ζ v hv he
  have hmv := hm v hv
  exact (mul_pos_iff_of_pos_right hmv).mp (hh.symm ▸ mul_pos hε hp)
end OMA.ModalStabilityPreparation

namespace OMA.GyroStabilityPreparation
open Matrix Filter Set Topology
lemma star_quadratic {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (v : ι→ℂ) :
    star (star v ⬝ᵥ (A*ᵥv))=star v ⬝ᵥ (A.conjTranspose*ᵥv) := by
  rw [← star_dotProduct]
  rw [star_mulVec,← dotProduct_mulVec]
lemma quadratic_split {ι : Type*} [Fintype ι] (D : Matrix ι ι ℝ) (v : ι→ℂ) :
    OMA.GyroModalPreparation.quadratic D v=
      (fun i => (v i).re) ⬝ᵥ (D*ᵥ(fun i => (v i).re))+
      (fun i => (v i).im) ⬝ᵥ (D*ᵥ(fun i => (v i).im)) := by
  simp only [OMA.GyroModalPreparation.quadratic,dotProduct,Matrix.mulVec,
    Complex.re_sum,Complex.im_sum,Complex.mul_re,Complex.mul_im,Matrix.map_apply,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,zero_add,
    Pi.star_apply,Complex.star_def,Complex.conj_re,Complex.conj_im,sub_neg_eq_add]
  simp only [zero_mul,mul_zero,sub_zero,add_zero,zero_add,neg_mul,sub_neg_eq_add]
  rw [Finset.sum_add_distrib]
lemma quadratic_pos {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (hM : M.PosDef)
    (v : ι→ℂ) (hv : v≠0) : 0<OMA.GyroModalPreparation.quadratic M v := by
  rw [quadratic_split]
  have hr := hM.posSemidef.dotProduct_mulVec_nonneg (fun i => (v i).re)
  have hi := hM.posSemidef.dotProduct_mulVec_nonneg (fun i => (v i).im)
  simp only [star_trivial] at hr hi
  by_cases hz : (fun i => (v i).re)=0
  · have hn : (fun i => (v i).im)≠0 := by
      intro h
      apply hv
      ext i
      apply Complex.ext
      · exact congrFun hz i
      · exact congrFun h i
    have hp := hM.dotProduct_mulVec_pos hn
    simpa only [star_trivial] using add_pos_of_nonneg_of_pos hr hp
  · have hp := hM.dotProduct_mulVec_pos hz
    simpa only [star_trivial] using add_pos_of_pos_of_nonneg hp hi
lemma hermitian_quadratic_im {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℂ) (hM : M.conjTranspose=M) (v : ι→ℂ) :
    (star v ⬝ᵥ (M*ᵥv)).im=0 := by
  apply Complex.conj_eq_iff_im.mp
  change star (star v ⬝ᵥ (M*ᵥv))=star v ⬝ᵥ (M*ᵥv)
  rw [star_quadratic,hM]
lemma skew_quadratic_re {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℂ) (hM : M.conjTranspose= -M) (v : ι→ℂ) :
    (star v ⬝ᵥ (M*ᵥv)).re=0 := by
  have h := star_quadratic M v
  rw [hM,Matrix.neg_mulVec,dotProduct_neg] at h
  have hr := congrArg Complex.re h
  simp only [Complex.star_def,Complex.conj_re,Complex.neg_re] at hr
  linarith
lemma weighted_energy {ι : Type*} [Fintype ι]
    (M C A : Matrix ι ι ℂ) (hM : M.conjTranspose=M)
    (hC : (M*C).conjTranspose= -(M*C)) (ε : ℝ) (z : ℂ) (v : ι→ℂ)
    (he : C*ᵥv+(ε : ℂ) • (A*ᵥv)=z • v) :
    z.re*(star v ⬝ᵥ (M*ᵥv)).re=ε*(star v ⬝ᵥ ((M*A)*ᵥv)).re := by
  have h := congrArg (fun w => (star v ⬝ᵥ (M*ᵥw)).re) he
  simp only [Matrix.mulVec_add,Matrix.mulVec_smul,dotProduct_add,dotProduct_smul,
    Matrix.mulVec_mulVec,smul_eq_mul,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,hermitian_quadratic_im M hM v,
    mul_zero,skew_quadratic_re (M*C) hC v,zero_add] at h
  exact h.symm
lemma eventually_positive_matrix_eigenvalues {ι : Type*} [Fintype ι]
    (M C A : Matrix ι ι ℂ) (hM : M.conjTranspose=M)
    (hC : (M*C).conjTranspose= -(M*C))
    (hm : ∀v : ι→ℂ,‖v‖=1 → 0<(star v ⬝ᵥ (M*ᵥv)).re)
    (hmodal : ∀(z : ℂ) (v : ι→ℂ),‖v‖=1 → C*ᵥv=z • v →
      0<(star v ⬝ᵥ ((M*A)*ᵥv)).re) :
    ∀ᶠε : ℝ in 𝓝[>] 0,∀(z : ℂ) (v : ι→ℂ),‖v‖=1 →
      C*ᵥv+(ε : ℂ) • (A*ᵥv)=z • v → 0<z.re := by
  let Φ : (ι→ℂ)→ℝ := fun v => (star v ⬝ᵥ ((M*A)*ᵥv)).re
  let m : (ι→ℂ)→ℝ := fun v => (star v ⬝ᵥ (M*ᵥv)).re
  have hΦ : Continuous Φ := by
    unfold Φ Matrix.mulVec dotProduct
    fun_prop
  apply OMA.ModalStabilityPreparation.eventually_positive_eigenvalue_realpart
    (OMA.GyroModalPreparation.operator C) (OMA.GyroModalPreparation.operator A)
    Φ m hΦ hm hmodal
  intro ε z v hv he
  exact weighted_energy M C A hM hC ε z v he
lemma reciprocal_realpart_sign (z : ℂ) :
    0<(-(z+z⁻¹)).re → z.re<0 := by
  intro h
  simp only [Complex.neg_re,Complex.add_re,Complex.inv_re] at h
  have hn := Complex.normSq_nonneg z
  by_contra hz
  have hz : 0≤z.re := le_of_not_gt hz
  have hi : 0≤z.re/z.normSq := div_nonneg hz hn
  linarith
lemma unit_normalization {ι : Type*} [Fintype ι] (v : ι→ℂ) (hv : v≠0) :
    ‖((‖v‖ : ℂ)⁻¹) • v‖=1 := by
  have hn : ‖v‖≠0 := norm_ne_zero_iff.mpr hv
  simp only [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg v),inv_mul_cancel₀ hn]
lemma eventually_positive_matrix_eigenvalues_nonzero {ι : Type*} [Fintype ι]
    (M C A : Matrix ι ι ℂ) (hM : M.conjTranspose=M)
    (hC : (M*C).conjTranspose= -(M*C))
    (hm : ∀v : ι→ℂ,v≠0 → 0<(star v ⬝ᵥ (M*ᵥv)).re)
    (hmodal : ∀(z : ℂ) (v : ι→ℂ),v≠0 → C*ᵥv=z • v →
      0<(star v ⬝ᵥ ((M*A)*ᵥv)).re) :
    ∀ᶠε : ℝ in 𝓝[>] 0,∀(z : ℂ) (v : ι→ℂ),v≠0 →
      C*ᵥv+(ε : ℂ) • (A*ᵥv)=z • v → 0<z.re := by
  have hn (v : ι→ℂ) (hv : ‖v‖=1) : v≠0 := by
    intro hz
    simp only [hz,norm_zero] at hv
    norm_num at hv
  have hevent := eventually_positive_matrix_eigenvalues M C A hM hC
    (fun v hv => hm v (hn v hv)) (fun z v hv he => hmodal z v (hn v hv) he)
  filter_upwards [hevent] with ε hε z v hv he
  apply hε z (((‖v‖ : ℂ)⁻¹) • v) (unit_normalization v hv)
  calc
    C*ᵥ(((‖v‖ : ℂ)⁻¹) • v)+(ε : ℂ) • (A*ᵥ(((‖v‖ : ℂ)⁻¹) • v))=
        ((‖v‖ : ℂ)⁻¹) • (C*ᵥv+(ε : ℂ) • (A*ᵥv)) := by
      simp only [Matrix.mulVec_smul,smul_add,smul_smul,mul_comm]
    _=z • (((‖v‖ : ℂ)⁻¹) • v) := by rw [he];simp only [smul_smul,mul_comm]
lemma exists_positive_scaled_matrix {ι : Type*} [Fintype ι]
    (M C A : Matrix ι ι ℂ) (hM : M.conjTranspose=M)
    (hC : (M*C).conjTranspose= -(M*C))
    (hm : ∀v : ι→ℂ,v≠0 → 0<(star v ⬝ᵥ (M*ᵥv)).re)
    (hmodal : ∀(z : ℂ) (v : ι→ℂ),v≠0 → C*ᵥv=z • v →
      0<(star v ⬝ᵥ ((M*A)*ᵥv)).re) :
    ∃α : ℝ,0<α ∧ ∀(z : ℂ) (v : ι→ℂ),v≠0 →
      (((α : ℂ) • C+A)*ᵥv)=z • v → 0<z.re := by
  have hevent := eventually_positive_matrix_eigenvalues_nonzero M C A hM hC hm hmodal
  obtain ⟨ε,he,hε⟩ := (hevent.and (show ∀ᶠε : ℝ in 𝓝[>] 0,0<ε from self_mem_nhdsWithin)).exists
  refine ⟨ε⁻¹,inv_pos.mpr hε,?_⟩
  intro z v hv heig
  have hεc : (ε : ℂ)≠0 := by exact_mod_cast hε.ne'
  have hp : 0<((ε : ℂ)*z).re := by
    apply he _ v hv
    have hh := congrArg (fun w => (ε : ℂ) • w) heig
    simpa only [Matrix.add_mulVec,Matrix.smul_mulVec,smul_add,smul_smul,
      Complex.ofReal_inv,mul_inv_cancel₀ hεc,one_smul] using hh
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hp
  exact (mul_pos_iff_of_pos_left hε).mp hp
end OMA.GyroStabilityPreparation

namespace OMA.GyroPencilBlockPreparation
open Matrix
lemma pencil_block_eigenvector {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R K B : Matrix ι ι ℂ) (hRK : R*K=1) (z : ℂ) (hz : z≠0) (u : ι→ℂ)
    (he : (z^2 • (1 : Matrix ι ι ℂ)+z • B+K)*ᵥu=0) :
    (Matrix.fromBlocks (R*B) (R-1) (K-1) B)*ᵥ Sum.elim u (z • u)=
      (-(z+z⁻¹)) • Sum.elim u (z • u) := by
  have hBu : B*ᵥu= -z • u-z⁻¹ • (K*ᵥu) := by
    ext i
    have hh := congrFun he i
    simp only [Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
      Pi.add_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul] at hh
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    apply (mul_left_cancel₀ hz)
    calc
      z*(B*ᵥu) i= -(z^2*u i)-(K*ᵥu) i := by linear_combination hh
      _=z*(-z*u i-z⁻¹*(K*ᵥu) i) := by field_simp <;> ring
  have hRBu : R*ᵥ(B*ᵥu)= -z • (R*ᵥu)-z⁻¹ • u := by
    rw [hBu,Matrix.mulVec_sub,Matrix.mulVec_smul,Matrix.mulVec_smul,
      Matrix.mulVec_mulVec,hRK,Matrix.one_mulVec]
  rw [Matrix.fromBlocks_mulVec]
  simp only [Function.comp_def,Sum.elim_inl,Sum.elim_inr]
  simp only [Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.mulVec_smul]
  funext j
  cases j with
  | inl i =>
    have hh := congrFun hRBu i
    simp only [Matrix.mulVec_mulVec] at hh
    simp only [Function.comp_def,Sum.elim_inl,Matrix.sub_mulVec,Matrix.one_mulVec,
      Matrix.mulVec_smul,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hh
    linear_combination hh
  | inr i =>
    have hh := congrFun hBu i
    simp only [Function.comp_def,Sum.elim_inr,Matrix.sub_mulVec,Matrix.one_mulVec,
      Matrix.mulVec_smul,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hh
    calc
      _= -(z^2*u i)-u i := by rw [hh];field_simp;ring
      _= _ := by field_simp <;> ring
lemma scaled_block_identity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R K D G : Matrix ι ι ℂ) (α : ℂ) :
    α • (Matrix.fromBlocks (R*G) 0 0 G)+Matrix.fromBlocks (R*D) (R-1) (K-1) D=
      Matrix.fromBlocks (R*(D+α • G)) (R-1) (K-1) (D+α • G) := by
  rw [Matrix.fromBlocks_smul,Matrix.fromBlocks_add]
  simp only [smul_zero,zero_add,Matrix.mul_add,Matrix.mul_smul,add_comm]
lemma pencil_stable_of_block {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R K B : Matrix ι ι ℂ) (hRK : R*K=1)
    (hblock : ∀(ζ : ℂ) (w : ι⊕ι→ℂ),w≠0 →
      (Matrix.fromBlocks (R*B) (R-1) (K-1) B)*ᵥw=ζ • w → 0<ζ.re) :
    ∀z : ℂ,(z^2 • (1 : Matrix ι ι ℂ)+z • B+K).det=0 → z.re<0 := by
  intro z hzdet
  obtain ⟨u,hunz,hu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hzdet
  have hz : z≠0 := by
    intro hz
    subst z
    simp only [zero_pow (by omega : 2≠0),zero_smul,zero_add] at hu
    apply hunz
    have hh := congrArg (fun x => R*ᵥx) hu
    simpa only [Matrix.mulVec_mulVec,hRK,Matrix.one_mulVec,Matrix.mulVec_zero] using hh
  have hw : Sum.elim u (z • u)≠0 := by
    intro hh
    apply hunz
    exact congrArg (fun w => fun i => w (Sum.inl i)) hh
  exact OMA.GyroStabilityPreparation.reciprocal_realpart_sign z
    (hblock _ _ hw (pencil_block_eigenvector R K B hRK z hz u hu))
end OMA.GyroPencilBlockPreparation

namespace OMA.GyroBlockPreparation
open Matrix
noncomputable def realMap {ι κ : Type*} (A : Matrix ι κ ℝ) : Matrix ι κ ℂ :=
  A.map (fun r => (r : ℂ))
lemma realMap_mul {ι κ ν : Type*} [Fintype κ] (A : Matrix ι κ ℝ) (B : Matrix κ ν ℝ) :
    realMap (A*B)=realMap A*realMap B := by
  change (A*B).map Complex.ofRealHom=A.map Complex.ofRealHom*B.map Complex.ofRealHom
  exact Matrix.map_mul
lemma realMap_add {ι κ : Type*} (A B : Matrix ι κ ℝ) : realMap (A+B)=realMap A+realMap B := by
  ext i j;simp [realMap]
@[simp] lemma realMap_zero {ι κ : Type*} : realMap (0 : Matrix ι κ ℝ)=0 := by
  ext i j;simp [realMap]
@[simp] lemma realMap_one {ι : Type*} [DecidableEq ι] : realMap (1 : Matrix ι ι ℝ)=1 := by
  ext i j;by_cases h : i=j <;> simp [realMap,Matrix.one_apply,h]
lemma realMap_conjTranspose {ι κ : Type*} (A : Matrix ι κ ℝ) :
    (realMap A).conjTranspose=realMap A.transpose := by
  ext i j;simp [realMap,Matrix.conjTranspose_apply]
lemma realMap_neg {ι κ : Type*} (A : Matrix ι κ ℝ) : realMap (-A)= -realMap A := by
  ext i j;simp [realMap]
lemma realMap_fromBlocks {ι κ : Type*} (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (C : Matrix κ ι ℝ) (D : Matrix κ κ ℝ) :
    realMap (fromBlocks A B C D)=fromBlocks (realMap A) (realMap B) (realMap C) (realMap D) :=
  Matrix.fromBlocks_map _ _ _ _ _
noncomputable def metric {ι : Type*} [DecidableEq ι] (K : Matrix ι ι ℝ) :=
  realMap (fromBlocks K 0 0 (1 : Matrix ι ι ℝ))
noncomputable def skewBlock {ι : Type*} [Fintype ι] [DecidableEq ι] (K G : Matrix ι ι ℝ) :=
  realMap (fromBlocks (K⁻¹*G) 0 0 G)
noncomputable def perturbation {ι : Type*} [Fintype ι] [DecidableEq ι] (K D : Matrix ι ι ℝ) :=
  realMap (fromBlocks (K⁻¹*D) (K⁻¹-1) (K-1) D)
lemma block_diag_quadratic {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) (w : ι⊕κ→ℂ) :
    (star w ⬝ᵥ (fromBlocks A 0 0 B *ᵥ w)).re=
      (star (w ∘ Sum.inl) ⬝ᵥ (A *ᵥ (w ∘ Sum.inl))).re+
      (star (w ∘ Sum.inr) ⬝ᵥ (B *ᵥ (w ∘ Sum.inr))).re := by
  rw [Matrix.fromBlocks_mulVec]
  simp only [Matrix.zero_mulVec,add_zero,zero_add]
  have hs : star w=Sum.elim (star (w ∘ Sum.inl)) (star (w ∘ Sum.inr)) := by
    ext i;cases i <;> rfl
  rw [hs,sumElim_dotProduct_sumElim,Complex.add_re]
lemma metric_hermitian {ι : Type*} [DecidableEq ι] (K : Matrix ι ι ℝ)
    (hK : K.transpose=K) : (metric K).conjTranspose=metric K := by
  rw [metric,realMap_conjTranspose,Matrix.fromBlocks_transpose,hK,Matrix.transpose_zero,Matrix.transpose_one]
lemma metric_skewBlock {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K G : Matrix ι ι ℝ) (hK : K.PosDef) :
    metric K*skewBlock K G=realMap (fromBlocks G 0 0 G) := by
  rw [metric,skewBlock,←realMap_mul,Matrix.fromBlocks_multiply]
  congr 1
  simp only [Matrix.mul_zero,Matrix.zero_mul,zero_add,add_zero,Matrix.one_mul]
  rw [←Matrix.mul_assoc,Matrix.mul_nonsing_inv K (isUnit_iff_ne_zero.mpr hK.det_pos.ne'),Matrix.one_mul]
lemma metric_skew_hermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K G : Matrix ι ι ℝ) (hK : K.PosDef) (hG : G.transpose= -G) :
    (metric K*skewBlock K G).conjTranspose= -(metric K*skewBlock K G) := by
  rw [metric_skewBlock K G hK,realMap_conjTranspose,Matrix.fromBlocks_transpose,hG,Matrix.transpose_zero]
  rw [←realMap_neg]
  congr 1
  ext (i|i) (j|j) <;> simp
lemma metric_perturbation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K D : Matrix ι ι ℝ) (hK : K.PosDef) :
    metric K*perturbation K D=realMap (fromBlocks D (1-K) (K-1) D) := by
  rw [metric,perturbation,←realMap_mul,Matrix.fromBlocks_multiply]
  congr 1
  have hKR := Matrix.mul_nonsing_inv K (isUnit_iff_ne_zero.mpr hK.det_pos.ne')
  simp only [Matrix.mul_zero,Matrix.zero_mul,zero_add,add_zero,Matrix.one_mul]
  rw [Matrix.mul_sub,Matrix.mul_one,hKR,←Matrix.mul_assoc,hKR,Matrix.one_mul]
lemma metric_perturbation_quadratic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K D : Matrix ι ι ℝ) (hK : K.PosDef) (w : ι⊕ι→ℂ) :
    (star w ⬝ᵥ ((metric K*perturbation K D) *ᵥ w)).re=
      OMA.GyroModalPreparation.quadratic D (w ∘ Sum.inl)+
      OMA.GyroModalPreparation.quadratic D (w ∘ Sum.inr) := by
  have hKs : K.transpose=K := by
    simpa only [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial] using hK.isHermitian
  let X : Matrix (ι⊕ι) (ι⊕ι) ℝ := fromBlocks 0 (1-K) (K-1) 0
  have hXs : X.transpose= -X := by
    dsimp only [X]
    rw [Matrix.fromBlocks_transpose,Matrix.transpose_zero,Matrix.transpose_sub,
      Matrix.transpose_sub,Matrix.transpose_one,hKs]
    ext (i|i) (j|j) <;> simp [Matrix.sub_apply] <;> ring
  have hXc : (realMap X).conjTranspose= -realMap X := by
    rw [realMap_conjTranspose,hXs,realMap_neg]
  have hdecomp : fromBlocks D (1-K) (K-1) D=fromBlocks D 0 0 D+X := by
    ext (i|i) (j|j) <;> simp [X]
  rw [metric_perturbation K D hK,hdecomp,realMap_add,Matrix.add_mulVec,dotProduct_add,
    Complex.add_re,OMA.GyroStabilityPreparation.skew_quadratic_re _ hXc,add_zero,
    realMap_fromBlocks,realMap_zero,block_diag_quadratic]
  rfl
lemma quadratic_nonneg {ι : Type*} [Fintype ι]
    (K : Matrix ι ι ℝ) (hK : K.PosDef) (v : ι→ℂ) :
    0≤OMA.GyroModalPreparation.quadratic K v := by
  by_cases hv : v=0
  · simp [hv,OMA.GyroModalPreparation.quadratic]
  · exact (OMA.GyroStabilityPreparation.quadratic_pos K hK v hv).le
lemma metric_positive {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℝ) (hK : K.PosDef) (w : ι⊕ι→ℂ) (hw : w≠0) :
    0<(star w ⬝ᵥ (metric K *ᵥ w)).re := by
  rw [metric,realMap_fromBlocks,realMap_zero,block_diag_quadratic]
  change 0<OMA.GyroModalPreparation.quadratic K (w ∘ Sum.inl)+
    OMA.GyroModalPreparation.quadratic (1 : Matrix ι ι ℝ) (w ∘ Sum.inr)
  by_cases hu : w ∘ Sum.inl=0
  · have hv : w ∘ Sum.inr≠0 := by
      intro hz
      apply hw
      ext (i|i)
      · exact congrFun hu i
      · exact congrFun hz i
    simp only [hu,OMA.GyroModalPreparation.quadratic,Matrix.mulVec_zero,dotProduct_zero,
      Complex.zero_re,zero_add]
    exact OMA.GyroStabilityPreparation.quadratic_pos _ Matrix.PosDef.one _ hv
  · exact add_pos_of_pos_of_nonneg
      (OMA.GyroStabilityPreparation.quadratic_pos K hK _ hu)
      (quadratic_nonneg _ Matrix.PosDef.one _)
lemma block_modal_positive {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K D G : Matrix ι ι ℝ) (hK : K.PosDef)
    (hordinary : ∀(z : ℂ) (v : ι→ℂ),v≠0→ realMap G *ᵥ v=z • v→
      0<OMA.GyroModalPreparation.quadratic D v)
    (hgeneralized : ∀(z : ℂ) (v : ι→ℂ),v≠0→ realMap G *ᵥ v=z • (realMap K *ᵥ v)→
      0<OMA.GyroModalPreparation.quadratic D v)
    (z : ℂ) (w : ι⊕ι→ℂ) (hw : w≠0) (heig : skewBlock K G *ᵥ w=z • w) :
    0<(star w ⬝ᵥ ((metric K*perturbation K D) *ᵥ w)).re := by
  rw [metric_perturbation_quadratic K D hK]
  have hKR := Matrix.mul_nonsing_inv K (isUnit_iff_ne_zero.mpr hK.det_pos.ne')
  rw [skewBlock,realMap_fromBlocks,realMap_zero,Matrix.fromBlocks_mulVec,
    Matrix.zero_mulVec,Matrix.zero_mulVec,add_zero,zero_add] at heig
  have hleft : realMap (K⁻¹*G) *ᵥ (w ∘ Sum.inl)=z • (w ∘ Sum.inl) := by
    ext i
    simpa only [Function.comp_apply,Sum.elim_inl,Pi.smul_apply] using congrFun heig (Sum.inl i)
  have hright : realMap G *ᵥ (w ∘ Sum.inr)=z • (w ∘ Sum.inr) := by
    ext i
    simpa only [Function.comp_apply,Sum.elim_inr,Pi.smul_apply] using congrFun heig (Sum.inr i)
  have hleftG : realMap G *ᵥ (w ∘ Sum.inl)=z • (realMap K *ᵥ (w ∘ Sum.inl)) := by
    have hh := congrArg (fun f => realMap K *ᵥ f) hleft
    rw [Matrix.mulVec_smul,Matrix.mulVec_mulVec,←realMap_mul,←Matrix.mul_assoc,hKR,Matrix.one_mul] at hh
    exact hh
  by_cases hu : w ∘ Sum.inl=0
  · have hv : w ∘ Sum.inr≠0 := by
      intro hz
      apply hw
      ext (i|i)
      · exact congrFun hu i
      · exact congrFun hz i
    simp only [hu,OMA.GyroModalPreparation.quadratic,Matrix.mulVec_zero,dotProduct_zero,
      Complex.zero_re,zero_add]
    exact hordinary z _ hv hright
  · have hvnonneg : 0≤OMA.GyroModalPreparation.quadratic D (w ∘ Sum.inr) := by
      by_cases hv : w ∘ Sum.inr=0
      · simp [hv,OMA.GyroModalPreparation.quadratic]
      · exact (hordinary z _ hv hright).le
    exact add_pos_of_pos_of_nonneg (hgeneralized z _ hu hleftG) hvnonneg
end OMA.GyroBlockPreparation

namespace OMA.GyroFinalPreparation
open Matrix OMA.GyroBlockPreparation
lemma realMap_sub {ι κ : Type*} (A B : Matrix ι κ ℝ) :
    realMap (A-B)=realMap A-realMap B := by ext i j;simp [realMap]
lemma realMap_smul {ι κ : Type*} (a : ℝ) (A : Matrix ι κ ℝ) :
    realMap (a • A)=(a : ℂ) • realMap A := by ext i j;simp [realMap]
lemma stable_of_modal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K D G : Matrix ι ι ℝ) (hK : K.PosDef) (hG : G.transpose= -G)
    (hordinary : ∀(z : ℂ) (v : ι→ℂ),v≠0 → realMap G*ᵥv=z • v →
      0<OMA.GyroModalPreparation.quadratic D v)
    (hgeneralized : ∀(z : ℂ) (v : ι→ℂ),v≠0 → realMap G*ᵥv=z • (realMap K*ᵥv) →
      0<OMA.GyroModalPreparation.quadratic D v) :
    ∃α : ℝ,0<α ∧ ∀z : ℂ,
      (z^2 • (1 : Matrix ι ι ℂ)+z • realMap (D+α • G)+realMap K).det=0 → z.re<0 := by
  have hKs : K.transpose=K := by
    simpa only [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial] using hK.isHermitian
  obtain ⟨α,hα,hs⟩ := OMA.GyroStabilityPreparation.exists_positive_scaled_matrix
    (metric K) (skewBlock K G) (perturbation K D)
    (metric_hermitian K hKs) (metric_skew_hermitian K G hK hG)
    (metric_positive K hK) (block_modal_positive K D G hK hordinary hgeneralized)
  refine ⟨α,hα,?_⟩
  have hRK : realMap K⁻¹*realMap K=1 := by
    rw [← realMap_mul,Matrix.nonsing_inv_mul K (isUnit_iff_ne_zero.mpr hK.det_pos.ne'),realMap_one]
  have hblocks : ((α : ℂ) • skewBlock K G+perturbation K D)=
      Matrix.fromBlocks (realMap K⁻¹*realMap (D+α • G)) (realMap K⁻¹-1)
        (realMap K-1) (realMap (D+α • G)) := by
    simp only [skewBlock,perturbation,realMap_fromBlocks,realMap_mul,realMap_zero,
      realMap_sub,realMap_one]
    rw [OMA.GyroPencilBlockPreparation.scaled_block_identity]
    rw [realMap_add,realMap_smul]
  apply OMA.GyroPencilBlockPreparation.pencil_stable_of_block
    (realMap K⁻¹) (realMap K) (realMap (D+α • G)) hRK
  intro z w hw he
  apply hs z w hw
  rw [hblocks]
  exact he
end OMA.GyroFinalPreparation

theorem OMA.solution : type_of% @OMA.S_mo_457206.main := by
  classical
  intro n hn k hk hkinj D hD hindef htr hweighted
  let K : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal k
  have hK : K.PosDef := Matrix.PosDef.diagonal hk
  have hinv : K⁻¹=Matrix.diagonal (fun i => (k i)⁻¹) := by
    apply Matrix.inv_eq_left_inv
    simp only [K,Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one using 1
    congr 1
    ext i
    exact inv_mul_cancel₀ (hk i).ne'
  have hT : 0<Matrix.trace (K⁻¹*D) := by
    rw [hinv]
    simpa only [Matrix.trace,Matrix.diag,Matrix.diagonal_mul,div_eq_mul_inv,mul_comm] using hweighted
  obtain ⟨G,hG,hmodal⟩ := OMA.GyroModalPreparation.exists_modal_skew n K D hK hD htr hT
  obtain ⟨α,hα,hstable⟩ := OMA.GyroFinalPreparation.stable_of_modal K D G hK hG
    hmodal.1 hmodal.2
  refine ⟨α • G,?_,?_⟩
  · rw [Matrix.transpose_smul,hG,smul_neg]
  · intro z hz
    apply hstable z
    simpa only [OMA.GyroBlockPreparation.realMap,K,
      Matrix.diagonal_map (by norm_num : ((0 : ℝ) : ℂ)=0)] using hz
