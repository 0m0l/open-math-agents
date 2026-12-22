import OMAReductions.R_oeis_a003185_R2_H2_R1
import Mathlib

/- Adapted from the merged proofs/oeis-a003185.R2.H2.lean, Apache-2.0.
The squared norm handles arbitrary integral exponents at every cusp. -/

namespace Level96
open Complex UpperHalfPlane ModularForm Function Filter
open scoped Topology

noncomputable section


def etaProduct (v : List (ℕ × ℤ)) (z : ℍ) : ℂ :=
  (v.map fun (e : ℕ × ℤ) => ModularForm.eta (e.1 * (z:ℂ)) ^ e.2).prod

def euler (q : ℂ) := ∏' n : ℕ, (1 - q^(n+1))
end
end Level96
namespace Level96
open Complex UpperHalfPlane Filter Function ModularForm Matrix Matrix.SpecialLinearGroup CongruenceSubgroup SlashInvariantForm
open scoped Topology MatrixGroups ModularForm

/-- Triangular factorization of diag(m,1) times an integral unimodular matrix. -/
theorem triangular_scale (m : ℕ) (hm : 0 < m) (a b c t : ℤ) (det : a*t-b*c=1) :
    let g := Int.gcd m c
    ∃ h : ℕ, 0 < h ∧ m=g*h ∧ ∃ A B C E s : ℤ,
      A*E-B*C=1 ∧ A*g=m*a ∧ C*g=c ∧ A*s+B*h=m*b ∧ C*s+E*h=t := by
  dsimp only
  let g := Int.gcd m c
  have gp : 0 < g := by
    by_contra! hz
    have dz := Int.gcd_dvd_left (m:ℤ) c
    change (g:ℤ) ∣ m at dz
    rw [show g=0 by omega] at dz
    simp_all
  have gm : g ∣ m := by exact_mod_cast Int.gcd_dvd_left (m:ℤ) c
  obtain ⟨h,eh⟩ := gm
  have ehz : (m:ℤ)=g*(h:ℤ) := by exact_mod_cast eh
  have hp : 0 < h := Nat.pos_of_ne_zero (by rintro rfl; simp_all)
  obtain ⟨C,ec⟩ := Int.gcd_dvd_right (m:ℤ) c
  change c = (g:ℤ)*C at ec
  let u := Int.gcdA m c
  let v := Int.gcdB m c
  have bez : (g:ℤ) = m*u+c*v := Int.gcd_eq_gcd_ab _ _
  let A : ℤ := h*a
  let E : ℤ := u*t
  let B : ℤ := u*m*b-v
  have ea : A*(g:ℤ)=m*a := by dsimp [A]; rw [ehz]; ring
  have eC : C*(g:ℤ)=c := by rw [ec,mul_comm]
  have det' : A*E-B*C=1 := by
    apply mul_right_cancel₀ (show (g:ℤ)≠0 by positivity)
    calc (A*E-B*C)*(g:ℤ) = (m*a)*E-B*c := by rw [←ea,←eC]; ring
         _ = (1:ℤ)*g := by dsimp [B,E]; linear_combination (m:ℤ)*u*det - bez
  have hbot : A*t-C*(m*b)=(h:ℤ) := by
    apply mul_right_cancel₀ (show (g:ℤ)≠0 by positivity)
    calc (A*t-C*(m*b))*(g:ℤ) = (m*a)*t-c*(m*b) := by rw [←ea,←eC]; ring
         _ = (h:ℤ)*g := by linear_combination (m:ℤ)*det + ehz
  refine ⟨h,hp,eh,A,B,C,E,E*(m*b)-B*t,det',ea,eC,?_,?_⟩
  · linear_combination (m*b)*det' - B*hbot
  · linear_combination t*det' - E*hbot

end Level96

namespace Level96
open Complex UpperHalfPlane Filter Function ModularForm Matrix Matrix.SpecialLinearGroup CongruenceSubgroup SlashInvariantForm
open scoped Topology MatrixGroups ModularForm
noncomputable section

def autom (γ : SL(2,ℤ)) (z : ℍ) : ℂ := (γ 1 0:ℂ)*z+(γ 1 1:ℂ)
lemma autom_ne (γ : SL(2,ℤ)) (z : ℍ) : autom γ z ≠ 0 := by
  simpa [autom,denom] using denom_ne_zero (γ : GL (Fin 2) ℝ) z

lemma eta_norm_action (γ : SL(2,ℤ)) (w : ℍ) :
    ‖ModularForm.eta ((γ • w : ℍ):ℂ)‖^2 = ‖autom γ w‖ * ‖ModularForm.eta w‖^2 := by
  have inv : (ModularForm.discriminant ∣[(12:ℤ)] γ) = ModularForm.discriminant := by
    rw [SL_slash]
    exact slash_action_eqn CuspForm.discriminant _ ⟨γ,rfl⟩
  have tr := (slash_action_eq'_iff 12 _ γ w).mp (congrFun inv w)
  apply (pow_left_inj₀ (by positivity) (by positivity) (by decide : 12 ≠ 0)).mp
  have H := congrArg norm tr
  simpa only [discriminant,norm_pow,norm_mul, zpow_ofNat, mul_pow,←pow_mul, autom] using H

def upperTri (g h : ℕ) (s : ℤ) (hg : 0 < g) (hh : 0 < h) (z : ℍ) : ℍ :=
  ⟨((g:ℂ)*z+s)/h,by
    have := z.im_pos
    simp [Complex.div_natCast_im]; positivity⟩

lemma upperTri_im (g h : ℕ) (s : ℤ) (hg : 0<g) (hh : 0<h) (z : ℍ) :
    (upperTri g h s hg hh z).im = g*z.im/h := by simp [upperTri,Complex.div_natCast_im]

lemma scale_action (m : ℕ) (hm : 0 < m) (γ : SL(2,ℤ)) :
    let g := Int.gcd m (γ 1 0)
    ∃ (h : ℕ) (s : ℤ) (hg : 0 < g) (hh : 0 < h), m = g*h ∧
      ∀ z : ℍ, ‖ModularForm.eta ((m:ℂ)*((γ • z : ℍ):ℂ))‖^2 =
        ‖autom γ z‖ / h * ‖ModularForm.eta (upperTri g h s hg hh z)‖^2 := by
  let g := Int.gcd m (γ 1 0)
  have det := γ.property
  rw [Matrix.det_fin_two] at det
  obtain ⟨h,hh,hmul,A,B,C,E,s,det',u,v,w,y⟩ :=
    triangular_scale m hm _ _ _ _ det
  change A*(g:ℤ)=_ at u
  change C*(g:ℤ)=_ at v
  have hg : 0<g := by by_contra! hn; change m=g*h at hmul; simp_all
  let M : SL(2,ℤ) := ⟨!![A,B;C,E],by simpa [Matrix.det_fin_two] using det'⟩
  refine ⟨h,s,hg,hh,hmul,fun z => ?_⟩
  let x := upperTri g h s hg hh z
  have hx : (x:ℂ) = ((g:ℂ)*z+s)/h := rfl
  have h0 : (h:ℂ)≠0 := by exact_mod_cast hh.ne'
  have uc : (A:ℂ)*g=m*(γ 0 0:ℂ) := by exact_mod_cast u
  have vc : (C:ℂ)*g=(γ 1 0:ℂ) := by exact_mod_cast v
  have wc : (A:ℂ)*s+B*(h:ℂ)=m*(γ 0 1:ℂ) := by exact_mod_cast w
  have yc : (C:ℂ)*s+E*(h:ℂ)=(γ 1 1:ℂ) := by exact_mod_cast y
  have den : autom M x = autom γ z / h := by
    change (C:ℂ)*x+E = _; rw [hx,autom]
    field_simp
    linear_combination (z:ℂ)*vc + yc
  have num : (A:ℂ)*x+B = m*((γ 0 0:ℂ)*z+(γ 0 1:ℂ))/h := by
    rw [hx]; field_simp
    linear_combination (z:ℂ)*uc + wc
  have mob (P : SL(2,ℤ)) (t : ℍ) :
      ((P • t : ℍ):ℂ) = ((P 0 0:ℂ)*t+(P 0 1:ℂ))/autom P t := by
    rw [coe_specialLinearGroup_apply]; simp [autom]
  have arg : ((M • x : ℍ):ℂ) = (m:ℂ)*((γ • z : ℍ):ℂ) := by
    rw [mob,mob]
    change ((A:ℂ)*x+B)/autom M x=_
    rw [num,den]; field_simp [autom_ne γ z]
  rw [←arg,eta_norm_action,den,norm_div]
  simp only [Complex.norm_natCast]; rfl

end
end Level96

namespace Level96
open Complex UpperHalfPlane Filter Function ModularForm Matrix Matrix.SpecialLinearGroup CongruenceSubgroup SlashInvariantForm
open scoped Topology MatrixGroups ModularForm
noncomputable section

def radial (z : ℍ) := Real.exp (-Real.pi*z.im/(6*96))
def widthTerm (γ : SL(2,ℤ)) (m : ℕ) := (96/m)*(Int.gcd m (γ 1 0))^2
def residual (γ : SL(2,ℤ)) (m : ℕ) (z : ℍ) :=
  ‖ModularForm.eta ((m:ℂ)*((γ • z : ℍ):ℂ))‖^2 /
    (‖autom γ z‖ * radial z ^ widthTerm γ m)

lemma radial_pos (z : ℍ) : 0 < radial z := Real.exp_pos _
/-- The normalized factor at a cusp has limit gcd(m,c)/m. -/
theorem residual_limit (γ : SL(2,ℤ)) {m : ℕ} (hm : 0 < m) (hdiv : m ∣ 96) :
    Tendsto (residual γ m) atImInfty (𝓝 ((Int.gcd m (γ 1 0):ℝ)/m)) := by
  let g := Int.gcd m (γ 1 0)
  obtain ⟨h,s,hg,hh,mm,ev⟩ := scale_action m hm γ
  change m=g*h at mm
  let w := upperTri g h s hg hh
  have toInf : Tendsto w atImInfty atImInfty := by
    rw [atImInfty,tendsto_comap_iff]
    change Tendsto (fun z => (w z).im) atImInfty atTop
    have base : Tendsto UpperHalfPlane.im atImInfty atTop := tendsto_comap
    simpa only [w,upperTri_im,div_eq_mul_inv] using
      ((base.const_mul_atTop (by exact_mod_cast hg : (0:ℝ)<g)).atTop_mul_const
       (inv_pos.mpr (by exact_mod_cast hh : (0:ℝ)<h)))
  have eu : ContinuousAt euler (0:ℂ) :=
    (differentiableOn_tprod_one_sub_pow.analyticAt (Metric.ball_mem_nhds _ one_pos)).continuousAt
  have ht := (eu.tendsto.comp ((qParam_tendsto_atImInfty one_pos).comp toInf)).norm.pow 2
  have eu0 : euler 0 = 1 := by simp [euler]
  have ht' : Tendsto (fun z => ‖euler (Periodic.qParam 1 (w z))‖^2) atImInfty (𝓝 1) := by
    simpa [Function.comp_def,eu0] using ht
  have gn : (g:ℝ)≠0 := by exact_mod_cast (show 0 < g from hg).ne'
  have limval : (g:ℝ)/m = 1/h := by rw [mm]; push_cast; field_simp [gn]
  change Tendsto _ _ (𝓝 ((g:ℝ)/m))
  rw [limval]
  apply (ht'.div_const (h:ℝ)).congr'
  filter_upwards with z
  have ord : ((96/m:ℕ):ℝ) * m = 96 := by exact_mod_cast Nat.div_mul_cancel hdiv
  have mreal : (m:ℝ) = g*(h:ℝ) := by exact_mod_cast mm
  have mult : ((widthTerm γ m:ℕ):ℝ) * h = 96*g := by
    change (((96/m)*g^2 : ℕ):ℝ)*h=_
    push_cast
    calc ((96/m:ℕ):ℝ) * (g:ℝ)^2 * h = (((96/m:ℕ):ℝ)*m)*g := by rw [mreal]; ring
         _ = 96*g := by rw [ord]
  have expo : ‖Periodic.qParam 24 (w z)‖^2 = radial z ^ widthTerm γ m := by
    have him : ((w z):ℂ).im = g*z.im/h := upperTri_im _ _ _ _ _ _
    rw [Periodic.norm_qParam,radial,←Real.exp_nat_mul,←Real.exp_nat_mul,him,
      (eq_div_iff (by exact_mod_cast hh.ne' : (h:ℝ)≠0)).mpr mult]
    congr 1
    push_cast
    ring
  have eta : ‖ModularForm.eta (w z)‖^2 = radial z ^ widthTerm γ m *
      ‖euler (Periodic.qParam 1 (w z))‖^2 := by
    rw [←expo,ModularForm.eta,norm_mul,mul_pow]; rfl
  unfold residual
  rw [ev,show upperTri ((m:ℤ).gcd (γ 1 0)) h s hg hh z = w z from rfl,eta]
  field_simp [(norm_pos_iff.mpr (autom_ne γ z)).ne', (radial_pos z).ne']

end
end Level96
namespace Level96
open Complex UpperHalfPlane ModularForm Function Filter Matrix CongruenceSubgroup SlashInvariantForm
open scoped MatrixGroups ModularForm Topology
noncomputable section

def sumExp {A : Type*} [AddCommGroup A] (v : List (ℕ × ℤ)) (f : ℕ → A) : A :=
  (v.map (fun e => e.2 • f e.1)).sum
def productExp {K : Type*} [CommGroupWithZero K] (v : List (ℕ × ℤ)) (f : ℕ → K) : K :=
  (v.map (fun e => (f e.1)^e.2)).prod

lemma productExp_mul {K : Type*} [CommGroupWithZero K] (v : List (ℕ × ℤ)) (f g : ℕ → K) :
    productExp v (fun m => f m*g m) = productExp v f * productExp v g := by
  induction v with
  | nil => simp [productExp]
  | cons e v ih =>
    simp only [productExp,List.map_cons,List.prod_cons,mul_zpow] at ih ⊢
    rw [ih]; ac_rfl

lemma productExp_power {K : Type*} [Field K] (v : List (ℕ × ℤ)) (x : K) (hx : x≠0) (f : ℕ → ℤ) :
    productExp v (fun m => x^f m) = x^(sumExp v f) := by
  induction v with
  | nil => simp [productExp,sumExp]
  | cons e v ih =>
    simp only [productExp,sumExp,List.map_cons,List.prod_cons,List.sum_cons] at ih ⊢
    rw [ih,zpow_add₀ hx,←_root_.zpow_mul,zsmul_eq_mul,mul_comm (f e.1) e.2]
    simp

lemma productExp_const {K : Type*} [Field K] (v : List (ℕ × ℤ)) (x : K) (hx : x≠0) :
    productExp v (fun _ => x) = x^(sumExp v (fun _ => (1:ℤ))) := by
  simpa only [zpow_one] using productExp_power v x hx (fun _ => (1:ℤ))


end
end Level96
namespace Level96
open Complex UpperHalfPlane ModularForm Function Filter Matrix CongruenceSubgroup SlashInvariantForm
open scoped MatrixGroups ModularForm Topology
noncomputable section

lemma productExp_norm (v : List (ℕ × ℤ)) (f : ℕ → ℂ) :
    ‖productExp v f‖ = productExp v (fun m => ‖f m‖) := by
  induction v with
  | nil => simp [productExp]
  | cons e v ih => simpa only [productExp,List.map_cons,List.prod_cons,norm_mul,norm_zpow] using congrArg (‖f e.1‖ ^ e.2 * ·) ih

lemma radial_zero : Tendsto radial atImInfty (𝓝 0) := by
  have im : Tendsto (fun z : ℍ => z.im) atImInfty atTop := tendsto_comap
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (im.const_mul_atTop (show (0:ℝ) < Real.pi/(6*96) by positivity))
  apply h.congr
  intro z
  change Real.exp (-(Real.pi / (6*96) * z.im)) = Real.exp (-Real.pi*z.im/(6*96))
  congr 1
  ring

lemma residual_product (γ : SL(2,ℤ)) (v : List (ℕ × ℤ))
    (hd : ∀ e ∈ v, 0 < e.1 ∧ e.1 ∣ 96) :
    Tendsto (fun z => productExp v (fun m => residual γ m z)) atImInfty
      (𝓝 (productExp v (fun m => (Int.gcd m (γ 1 0):ℝ)/m))) := by
  induction v with
  | nil => exact tendsto_const_nhds
  | cons e v ih =>
    obtain ⟨hm,div⟩ := hd e List.mem_cons_self
    have nz : (Int.gcd e.1 (γ 1 0):ℝ)/e.1 ≠ 0 := by
      have hh := Nat.gcd_pos_of_pos_left (γ 1 0).natAbs hm
      change (Nat.gcd e.1 (γ 1 0).natAbs:ℝ)/e.1 ≠ 0
      positivity
    exact ((residual_limit γ hm div).zpow₀ e.2 (Or.inl nz)).mul
      (ih (fun t ht => hd t (List.mem_cons_of_mem _ ht)))


lemma general_cusp (v : List (ℕ × ℤ)) (γ : SL(2,ℤ))
    (hd : ∀ e ∈ v, 0 < e.1 ∧ e.1 ∣ 96)
    (weight : sumExp v (fun _ => (1:ℤ)) = 12)
    (pos : ∀ j : Fin 97, j.val ∣ 96 →
      0 < sumExp v (fun m => (((96/m)*j.val.gcd m ^ 2 : ℕ):ℤ))) :
    IsZeroAtImInfty (etaProduct v ∣[(6:ℤ)] γ) := by
  let W := sumExp v (fun m => (widthTerm γ m : ℤ))
  have hw : 0 < W := by
    let c := (γ 1 0).natAbs
    let j := Nat.gcd 96 c
    have jd : j ∣ 96 := Nat.gcd_dvd_left _ _
    have jle := Nat.le_of_dvd (by decide : 0 < 96) jd
    have h := pos ⟨j,by omega⟩ jd
    convert h using 1
    unfold W sumExp
    congr 1
    apply List.map_congr_left
    intro e he
    have eq : Nat.gcd j e.1 = Nat.gcd e.1 c := by
      dsimp [j]; rw [Nat.gcd_comm (Nat.gcd 96 c),←Nat.gcd_assoc,Nat.gcd_eq_left (hd e he).2]
    change e.2 • (((96/e.1)*(Nat.gcd e.1 c)^2:ℕ):ℤ) =
      e.2 • (((96/e.1)*(Nat.gcd j e.1)^2:ℕ):ℤ)
    rw [eq]
  have vanish : Tendsto (fun z => radial z ^ W) atImInfty (𝓝 0) := by
    have h := radial_zero.pow W.toNat
    rw [zero_pow (show W.toNat ≠ 0 by omega)] at h
    simpa only [← zpow_natCast, Int.toNat_of_nonneg hw.le] using h
  have normfac (z : ℍ) :
      ‖(etaProduct v ∣[(6:ℤ)] γ) z‖ ^ 2 =
      productExp v (fun m => residual γ m z) * radial z ^ W := by
    let J := ‖autom γ z‖
    let X := radial z
    have hj : J ≠ 0 := (norm_pos_iff.mpr (autom_ne _ _)).ne'
    have hx : X ≠ 0 := (radial_pos z).ne'
    have den : denom γ z = autom γ z := by simp [autom,denom]
    rw [SL_slash_apply,den,norm_mul,norm_zpow,mul_pow]
    change ‖productExp v (fun m => ModularForm.eta ((m:ℂ)*((γ • z:ℍ):ℂ)))‖^2 * (J^(-(6:ℤ)))^2 = _
    rw [productExp_norm]
    have square (L : List (ℕ × ℤ)) (f : ℕ → ℝ) :
        productExp L f ^ 2 = productExp L (fun m => (f m)^2) := by
      induction L with
      | nil => simp [productExp]
      | cons e l ih =>
        simp only [productExp,List.map_cons,List.prod_cons,mul_pow] at ih ⊢
        rw [ih,← zpow_natCast (f e.1 ^ e.2),← _root_.zpow_mul,
          ← zpow_natCast (f e.1),← _root_.zpow_mul,mul_comm e.2]
    rw [square]
    have each (m : ℕ) : ‖ModularForm.eta ((m:ℂ)*((γ • z:ℍ):ℂ))‖^2 =
        (residual γ m z * J) * X^(widthTerm γ m:ℤ) := by
      simp only [zpow_natCast,residual,J,X]
      field_simp [(radial_pos z).ne',autom_ne]
    simp_rw [each]
    rw [productExp_mul,productExp_mul,productExp_const _ _ hj,productExp_power _ _ hx,weight]
    change (productExp v _ * J^(12:ℤ) * X^W) * (J^(-(6:ℤ)))^2 = _
    simp only [_root_.zpow_neg,zpow_ofNat]
    field_simp
    ring
  have sq : Tendsto (fun z => ‖(etaProduct v ∣[(6:ℤ)] γ) z‖^2) atImInfty (𝓝 0) := by
    simp_rw [normfac]
    simpa only [mul_zero] using (residual_product γ v hd).mul vanish
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp sq

end
end Level96

open Level96 UpperHalfPlane CongruenceSubgroup
theorem OMA.solution : OMA.R_oeis_a003185_R2_H2_R1.H2 := by
  intro v
  dsimp only
  intro hd weight pos c hc _
  rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
  apply (OnePoint.isZeroAt_iff_forall_SL2Z hc).2
  intro γ _
  apply general_cusp v γ (fun e he => ⟨Nat.pos_of_dvd_of_pos (hd e he) (by decide),hd e he⟩)
  · simpa [sumExp,zsmul_eq_mul] using weight
  · intro j hj
    simpa [sumExp,zsmul_eq_mul,mul_comm] using pos j hj
