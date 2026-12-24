import OMAStatements.S_mo_406703
import Mathlib

-- Problem: Hilbert's fourth problem and a non-linear integral transform
-- Upstream: formal-conjectures statements/mo-406703.lean:0 (declaration OMA.S_mo_406703.main)
-- Credit: @mjkang-estrella
/-
Setting: `f > 0` even on the cylinder, `BB (A f z) (A f z) = 2π * transform f z` for every point `z` (`wp1_link`).
If the transform is constant, scale to `LL1`: every point `z` has the same energy 1. Steps of the proof:
pointwise algebra and rigidity for two points, the field equation and energy inequality for `V_h`,
normalised affine frames, decay of masses, a bootstrap of the local `L^p` bound `Hyp p` through `Stage`
(79/20, 91/20, 53/10), the sharp bound `∫ TT^2 ≤ C|h|^2`, and the conclusion that `f` does not depend on `p`.
The short aliases of Mathlib names at the top only serve to keep the file under the size limit.
-/

noncomputable section
namespace HF
open OMA.S_mo_406703 (transform)
alias al := abs_nonneg
alias an := measurable_const
alias aw := mul_le_mul_of_nonneg_left
alias ax := mul_le_mul_right
alias az := mem_closedBall_zero_iff
alias aA := measurableSet_closedBall
alias aC := mul_le_mul_of_nonneg_right
alias aI := abs_of_pos
alias aJ := norm_nonneg
alias aL := mul_assoc
alias aU := sq_nonneg
alias aV := mul_nonneg
alias aW := norm_pos_iff
alias a7 := continuous_const
alias ba := measurable_snd
alias bc := abs_mul
alias bh := measurable_fst
alias bm := abs_of_nonneg
alias bn := le_max_right
alias bp := le_max_left
alias bq := measurableSet_le
alias bt := continuous_snd
alias bu := add_le_add
alias bv := mul_le_of_le_one_left
alias bz := le_of_eq
alias bC := abs_real_inner_le_norm
alias bD := le_trans
alias bE := measurableSet_Ioi
alias bJ := le_rfl
alias bN := div_le_iff₀
alias bO := mul_left_comm
alias bP := mul_le_mul'
alias bQ := isClosed_le
alias bR := norm_smul
alias bS := mul_comm
alias bT := intervalIntegrable_iff_integrableOn_Ioc_of_le
alias bW := mul_one
alias bY := pow_le_pow_left₀
alias bZ := measurable_one
alias b8 := measurableSet_Icc
alias b9 := abs_le
alias ch := le_abs_self
alias cl := ofReal_norm
alias cn := measurableSet_Ioc
alias co := measurableSet_Ico
alias cx := le_div_iff₀
alias cA := inner_smul_left
alias cF := continuous_fst
alias cO := mul_pow
alias cQ := norm_add_le
alias cZ := contDiff_const
alias c6 := zero_le_one
alias db := div_mul_eq_mul_div
alias df := le_add_self
alias dh := one_mul
alias dj := measurable_id
alias dk := zero_le_two
alias dl := le_self_add
alias dm := add_sub_cancel_right
alias du := zero_le
alias dw := mul_le_mul
alias dB := continuous_iff_continuousAt
alias dC := abs_neg
alias dJ := real_inner_self_eq_norm_sq
alias dK := div_eq_mul_inv
open ENNReal renaming ofReal → aa, ofReal_mul → ad, ofReal_le_ofReal → af, mul_rpow_of_nonneg → ak, ofReal_rpow_of_nonneg → ao, ofReal_ne_top → au, ofReal_add → aR, coe_toNNReal → aZ, rpow_le_rpow → a8, rpow_natCast → bx, ofReal_pow → bG, rpow_mul → bV, rpow_add_of_nonneg → ci, ofReal_le_ofReal_iff → cy, ofReal_ofNat → cW, coe_rpow_of_nonneg → da, rpow_add_le_mul_rpow_add_rpow → dA
open Metric renaming closedBall → ac, closedBall_subset_closedBall → aG, isClosed_closedBall → be
open Set renaming indicator_of_mem → ag, indicator_of_notMem → ai, mem_ofPred_eq → dg
open MeasureTheory renaming lintegral_mono → ah, lintegral_const_mul' → aq, lintegral_const_mul → ay, lintegral_congr → aB, ofReal_integral_eq_lintegral_ofReal → aH, lintegral_add_left → aK, lintegral_indicator → aM, Integrable → aN, integral_const_mul → aO, ae_of_all → aX, setLIntegral_mono' → bb, lintegral_mono_set → bi, lintegral_mul_const → bl, lintegral_indicator_one → bw, lintegral_lintegral_swap → bA, setLIntegral_const → bB, ae_restrict_mem → bK, measure_mono → bU, setLIntegral_congr_fun → cG, integral_sub → cI, IntegrableOn → cK, setLIntegral_le_lintegral → c4, measure_closedBall_lt_top → c5, Measure → dr, integrable_const → dI
open Inner renaming inner → ap
open LinearMap renaming det → av
open intervalIntegral renaming continuous_parametric_intervalIntegral_of_continuous' → aD, integral_of_le → aS, integral_const_mul → bg, integral_add → cf, intervalIntegrable_rpow' → cC, integral_sub → c9, integral_nonneg → de, integral_add_adjacent_intervals → dq, norm_integral_le_of_norm_le → dF, integral_mono_on → dG
open MeasureTheory.MeasureSpace renaming volume → aE
open ContinuousLinearMap renaming adjoint → aF, adjoint_inner_right → dc
open Real renaming norm_eq_abs → aP, rpow_natCast → aQ, norm_of_nonneg → aY, rpow_le_rpow_of_exponent_le → a9, rpow_mul → bk, sin_sq_add_cos_sq → bH, pi_pos → bI, log → bL, rpow_add → bM, rpow_le_rpow_of_exponent_ge → bX, mul_rpow → ck, rpow_nonneg → cN, enorm_eq_ofReal_abs → c7, rpow_neg → di, rpow_one → dy, sqrt_nonneg → dz
open ProperSpace renaming isCompact_closedBall → bf
open Continuous renaming intervalIntegrable → bo
open Function renaming uncurry → bF
open Measurable renaming lintegral_prod_right' → cU
open CompactIccSpace renaming isCompact_Icc → dx
open Filter.Eventually renaming of_forall → dE
open Real MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
abbrev Pl:=EuclideanSpace ℝ (Fin 2)
def eV (t:ℝ):Pl:=!₂[cos t,sin t]
def nV (t:ℝ):Pl:=!₂[-sin t,cos t]
structure LL (f:ℝ→ ℝ→ ℝ):Prop where
 cont:Continuous (fun q:ℝ × ℝ=> f q.1 q.2)
 pos:∀ p t,0< f p t
 even:∀ p t,f (-p) (t+ π)= f p t
def A (f:ℝ→ ℝ→ ℝ) (z:Pl) (t:ℝ):ℝ:=f (ap ℝ z (nV t)) t
def P (w:ℝ→ ℝ) (t:ℝ):ℝ:=∫ s in (0:ℝ)..π,|sin (t- s)| * w s
def BB (u w:ℝ→ ℝ):ℝ:=∫ t in (0:ℝ)..π,u t* P w t
def M (f:ℝ→ ℝ→ ℝ) (z:Pl):ℝ:=∫ t in (0:ℝ)..π,A f z t
def F (f:ℝ→ ℝ→ ℝ) (z:Pl) (t:ℝ):ℝ:=P (A f z) t
structure LL1 (f:ℝ→ ℝ→ ℝ):Prop extends LL f where
 unit:∀ z,BB (A f z) (A f z)= 1
def del (f:ℝ→ ℝ→ ℝ) (h z:Pl):ℝ:=BB (A f z) (A f (z+ h))- 1
def mu (f:ℝ→ ℝ→ ℝ):dr (ℝ × ℝ):=
 ((aE:dr ℝ).prod (aE.restrict (Ico 0 π))).withDensity fun l=> aa (f l.1 l.2)
def Norm1 (f:ℝ→ ℝ→ ℝ):Prop:=
 ∀ v:Pl,‖v‖= 1→ aa (1/2)≤ mu f {l | |l.1| ≤ 1∧ 1/2≤ |ap ℝ (nV l.2) v|}
def Hyp (p:ℝ):Prop:=∃ K:ℝ,∀ f,LL1 f→ Norm1 f →
 ∫ z in ac (0:Pl) 1,(M f z)^ p≤ K
def QQ (U V:ℝ→ ℝ):ℝ:=∫ t in (0:ℝ)..π,(U t* V t- deriv U t* deriv V t)
def HalfLap (g:Pl→ ℝ) (z:Pl) (t:ℝ):ℝ:=
 (1/π)* ∫ s in Ioi (0:ℝ),(2* g z- g (z+ s• eV t)- g (z- s• eV t))/ s^ 2
def Admissible (r:ℝ) (Φ:Pl→ ℝ→ ℝ):Prop:=
 ∀ ε> 0,∃ g:Pl→ ℝ,ContDiff ℝ 2 g∧ tsupport g⊆ ac 0 r ∧
  ∀ z∈ ac (0:Pl) r,∀ t,|Φ z t- HalfLap g z t| ≤ ε
def chi (p:ℝ):ℝ:=let u:=max 0 (min 1 ((|p| - 4)/ 4));1- 10*u^3+ 15*u^4- 6*u^5
def Vh (f:ℝ→ ℝ→ ℝ) (h z:Pl):ℝ:=
 -(1/π)* ∫ t in (0:ℝ)..π,∫ p:ℝ,chi p* f p t *
  bL (|ap ℝ (z+ h) (nV t)- p| / |ap ℝ z (nV t)- p|)
def Err (η:Pl→ ℝ) (V:Pl→ ℝ) (z:Pl) (t:ℝ):ℝ:=
 (1/π)* ∫ s in Ioi (0:ℝ),((η z- η (z+ s• eV t))* V (z+ s• eV t)
  + (η z- η (z- s• eV t))* V (z- s• eV t))/ s^ 2
def angle (ν:Pl):ℝ:=Complex.arg ⟨ν 1,-ν 0⟩
def phi (f:ℝ→ ℝ→ ℝ) (p:ℝ) (ν:Pl):ℝ:=‖ν‖^ (-3:ℤ)* f (p/ ‖ν‖) (angle ν)
def pull (L:Pl ≃L[ℝ] Pl) (f:ℝ→ ℝ→ ℝ) (p t:ℝ):ℝ:=
 |av (L:Pl →ₗ[ℝ] Pl)| ^ (-(3/2):ℝ) *
  phi f p (aF (L.symm:Pl →L[ℝ] Pl) (nV t))
def Maj (V:Pl→ ℝ) (y:Pl) (t:ℝ):ENNReal:=
 open Classical in if ‖y‖≤ 4 then
  (∫⁻ s in Ioc (0:ℝ) 1,aa (|V (y+ s• eV t)- V (y- s• eV t)| / s))
   + ∫⁻ s:ℝ,aa (|V (y+ s• eV t)| * min 1 (s^ (-2:ℤ)))
 else ∫⁻ s:ℝ,if ‖y+ s• eV t‖≤ 5/2 then aa (|V (y+ s• eV t)| * s^ (-2:ℤ)) else 0
def TT (f:ℝ→ ℝ→ ℝ) (h y:Pl):ENNReal:=
 ∫⁻ t in Ico 0 π,aa (A f y t+ A f (y+ h) t)* Maj (Vh f h) y t
def Stage (α:ℝ):Prop:=∃ C:ℝ,∀ f,LL1 f→ Norm1 f→ ∀ h:Pl,h≠ 0→ ‖h‖≤ 1/8 →
 ∫⁻ y in ac (0:Pl) 3,TT f h y^ 2≤ aa (C* ‖h‖^ (2* α))
def Vc (g c:ℝ→ ℝ→ ℝ) (k x:Pl):ℝ:=-(1/π)* ∫ t in (0:ℝ)..π,∫ p:ℝ,c p t* g p t *
  bL (|ap ℝ (x+ k) (nV t)- p| / |ap ℝ x (nV t)- p|)
def Mc (g c:ℝ→ ℝ→ ℝ) (x:Pl):ℝ:=∫ t in (0:ℝ)..π,c (ap ℝ x (nV t)) t* A g x t
open Classical in
def mstar (f:ℝ→ ℝ→ ℝ) (L:Pl ≃L[ℝ] Pl) (x:Pl):ENNReal:=
 ∫⁻ t in Ico 0 π,if ∃ s:ℝ,‖L (x+ s• eV t)‖≤ 5 then aa (A (pull L f) x t) else 0
def La (e x:ℝ):ℝ:=-(1/(2*π))* bL (x^2+e^2)
def kk (x:ℝ):ℝ:=1/√|x|
lemma kk0 (x:ℝ):0≤ kk x:=by unfold kk;positivity
def qe (e s:ℝ):ℝ:=s/(s^2+e^2)
def pp (e u:ℝ):ℝ:=e/(u^2+e^2)
lemma logK {A B:ℝ} (hA:0< A) (hB:0< B):|bL A- bL B| ≤ 2* √|A-B| * (1/√A+1/√B):=by
 wlog h:B≤ A generalizing A B
 ·rw [abs_sub_comm,abs_sub_comm A,add_comm];exact this hB hA (not_le.1 h).le
 have a:=Real.sqrt_pos.2 hA;have b:=Real.sqrt_pos.2 hB
 have e:bL A- bL B= 2* bL (√A/√B):=by rw [Real.log_div a.ne' b.ne',Real.log_sqrt hA.le,Real.log_sqrt hB.le];ring
 have p:=Real.log_nonneg ((one_le_div b).2 (Real.sqrt_le_sqrt h))
 rw [e,bm (by linarith),bm (sub_nonneg.2 h)]
 have s:√A≤ √(A-B)+ √B:=by
  rw [Real.sqrt_le_left (by positivity)];nlinarith [Real.sq_sqrt (sub_nonneg.2 h),Real.sq_sqrt hB.le,aV (dz (A-B)) b.le]
 have l:=Real.log_le_sub_one_of_pos (div_pos a b)
 have:√A/√B≤ √(A-B)* (1/√B)+ 1:=by rw [bN b];field_simp;linarith
 nlinarith [show 0≤ √(A-B)* (1/√A) by positivity]
lemma sq_ge (a e:ℝ):|a| ≤ √(a^2+e^2):=Real.abs_le_sqrt (by nlinarith [aU e])
lemma KK {a b e e' α β:ℝ} (ha:0< α) (hb:0< β) (h1:α≤ √(a^2+e^2)) (h2:β≤ √(b^2+e'^2)) :
  |La e a- La e' b| ≤ √(|a-b|+|e-e'|)* (1/√α+ 1/√β):=by
 have n:∀ a e:ℝ,√(a^2+e^2)= ‖(⟨a,e⟩:ℂ)‖:=fun a e=> by rw [Complex.norm_def,Complex.normSq_mk];ring_nf
 have l:|√(a^2+e^2)- √(b^2+e'^2)| ≤ |a-b|+|e-e'|:=by
  rw [n,n];exact (abs_norm_sub_norm_le _ _).trans ((Complex.norm_le_abs_re_add_abs_im _).trans_eq (by simp))
 have q:∀ e x,La e x= -(1/π)* bL √(x^2+e^2):=fun e x=> by unfold La;rw [Real.log_sqrt (by positivity)];field_simp
 rw [q,q,← mul_sub,bc,dC,aI (by positivity)]
 have hp:1/π≤ 1/2:=by apply one_div_le_one_div_of_le<;>linarith [Real.pi_gt_three]
 calc
  _≤ 1/2* (2* √|√(a^2+e^2)- √(b^2+e'^2)| * (1/√√(a^2+e^2)+1/√√(b^2+e'^2))):=dw hp (logK (ha.trans_le h1) (hb.trans_le h2)) (al _) (by norm_num)
  _= √|√(a^2+e^2)- √(b^2+e'^2)| * (1/√√(a^2+e^2)+1/√√(b^2+e'^2)):=by ring
  _≤ _:=by gcongr
lemma K1 (e e':ℝ) {a b:ℝ} (ha:a≠ 0) (hb:b≠ 0):|La e a- La e' b| ≤ √(|a-b|+|e-e'|)* (kk a+ kk b):=
 KK (abs_pos.2 ha) (abs_pos.2 hb) (sq_ge _ _) (sq_ge _ _)
lemma sd {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ:E→ ℝ} {φ':E→ E →L[ℝ] ℝ} {C:ℝ}
  (h:∀ x,HasFDerivAt φ (φ' x) x) (hC:∀ x y,‖φ' x- φ' y‖≤ C* ‖x-y‖) (u k:E) :
  |2* φ u- φ (u+k)- φ (u-k)| ≤ 2* C* ‖k‖^2:=by
 have hG:∀ t,HasDerivAt (fun t:ℝ=> φ (u+ t•k)+ φ (u- t•k)) (φ' (u+t•k) k- φ' (u-t•k) k) t:=fun t=> by
  have d:HasDerivAt (fun t:ℝ=> t• k) k t:=by simpa using (hasDerivAt_id t).smul_const k
  exact (((h (u+t•k)).comp_hasDerivAt t (d.const_add u)).add ((h (u-t•k)).comp_hasDerivAt t (d.const_sub u))).congr_deriv (by simp [sub_eq_add_neg])
 have b:∀ t∈ Ico (0:ℝ) 1,‖φ' (u+t•k) k- φ' (u-t•k) k‖≤ 2* C* ‖k‖^2:=fun t ht=> by
  have hh:=hC (u+t•k) (u-t•k)
  rw [show u+t•k-(u-t•k)= (2*t)•k by module,bR,aP,bm (by linarith [ht.1])] at hh
  have C0:0≤ C* ‖k‖:=by have:=(aJ _).trans (hC k 0);simpa using this
  rw [← sub_apply]
  calc
   _≤ _:=ContinuousLinearMap.le_opNorm _ _
   _≤ C* (2*t*‖k‖)* ‖k‖:=by gcongr
   _≤ _:=by nlinarith [aV (aV C0 (aJ k)) (sub_nonneg.2 ht.2.le)]
 have:=norm_image_sub_le_of_norm_deriv_le_segment' (a:=0) (b:=1) (fun x _=> (hG x).hasDerivWithinAt) b 1 (by simp)
 simp only [one_smul,zero_smul,add_zero,sub_zero,bW,aP] at this
 rw [abs_sub_comm] at this;convert this using 2;ring
lemma sd1 {φ φ':ℝ→ ℝ} {C:ℝ} (h:∀ x,HasDerivAt φ (φ' x) x) (hC:∀ x y,|φ' x- φ' y| ≤ C* |x-y|) (u x:ℝ) :
  |2* φ u- φ (u+x)- φ (u-x)| ≤ 2* C* x^2:=by
 simpa using sd (φ':=fun x=> ContinuousLinearMap.toSpanSingleton ℝ (φ' x)) (fun x=> (h x).hasFDerivAt) (fun a b=> by
  rw [show ContinuousLinearMap.toSpanSingleton ℝ (φ' a)- ContinuousLinearMap.toSpanSingleton ℝ (φ' b)= ContinuousLinearMap.toSpanSingleton ℝ (φ' a- φ' b) by ext;simp,ContinuousLinearMap.norm_toSpanSingleton]
  exact hC a b) u x
lemma qe_c {e:ℝ} (he:0< e):Continuous (qe e):=by unfold qe;exact continuous_id.div (by fun_prop) fun u=> by positivity
lemma ppc {e:ℝ} (he:0< e):Continuous (pp e):=by unfold pp;exact a7.div (by fun_prop) fun u=> by positivity
lemma qe_neg (e s:ℝ):qe e (-s)= -qe e s:=by unfold qe;rw [neg_sq,neg_div]
lemma qe0 (s:ℝ):qe 0 s= 1/s:=by unfold qe;rcases eq_or_ne s 0 with rfl | h<;>[simp;field_simp];simp
lemma qe_b {e:ℝ} (he:0< e) (s:ℝ):|qe e s| ≤ 1/e:=by
 have h:0< s^2+e^2:=by positivity
 rw [qe,abs_div,aI h,div_le_div_iff₀ h he];nlinarith [aU (|s|-e),sq_abs s,al s]
lemma qe_s (e:ℝ) {s:ℝ} (hs:0< s):|qe e s| ≤ 1/s:=by
 have h:0< s^2+e^2:=by positivity
 rw [qe,abs_div,aI h,aI hs,div_le_div_iff₀ h hs];nlinarith [aU e]
lemma dLa {e:ℝ} (he:0< e) (x:ℝ):HasDerivAt (La e) (-(1/π)* qe e x) x:=by
 refine (((hasDerivAt_pow 2 x).add_const (e^2)).log (by positivity) |>.const_mul (-(1/(2*π)))).congr_deriv ?_
 unfold qe;push_cast;field_simp
lemma dat {e:ℝ} (he:0< e) (x:ℝ):HasDerivAt (fun x=> arctan (x/e)) (pp e x) x:=by
 refine ((hasDerivAt_id x).div_const e).arctan.congr_deriv ?_
 unfold pp;simp only [id];field_simp;ring
lemma La_cont {e:ℝ} (he:0< e):Continuous (La e):=dB.2 fun x=> (dLa he x).continuousAt
lemma qe_l {e:ℝ} (he:0< e) (x y:ℝ):|qe e x- qe e y| ≤ 1/e^2* |x-y|:=by
 have hx:0< x^2+e^2:=by positivity
 have hy:0< y^2+e^2:=by positivity
 rw [show qe e x- qe e y= (x-y)* ((e^2-x*y)/((x^2+e^2)*(y^2+e^2))) by unfold qe;field_simp;ring,bc,bS]
 refine aC ?_ (al _)
 rw [abs_div,aI (mul_pos hx hy),div_le_div_iff₀ (mul_pos hx hy) (by positivity),dh]
 have:|e^2-x*y| ≤ e^2+ (x^2+y^2)/2:=by rw [b9];constructor<;>nlinarith [aU (x+y),aU (x-y)]
 nlinarith [aC this (aU e),aV (aU e) (aU x),aV (aU e) (aU y),aU (x*y)]
lemma K4 {e:ℝ} (he:0< e) (u x:ℝ):|2* La e u- La e (u+x)- La e (u-x)| ≤ 2* (1/e^2)* x^2:=by
 refine sd1 (dLa he) (fun x y=> ?_) u x
 have h1:1/π≤ 1:=(div_le_one bI).2 (by linarith [Real.pi_gt_three])
 rw [← mul_sub,bc,dC,aI (by positivity)]
 exact (dw h1 (qe_l he x y) (al _) c6).trans_eq (dh _)
def bs (s:ℝ):ℝ:=if s≤ 1 then s^(-(3/4):ℝ) else s^(-(3/2):ℝ)
lemma bs_int:cK bs (Ioi 0):=by
 rw [← Ioc_union_Ioi_eq_Ioi c6]
 refine IntegrableOn.union ?_ ?_
 ·refine IntegrableOn.congr_fun ((bT c6).1 (cC (r:=-(3/4)) (by norm_num))) (fun s hs=> ?_) cn
  simp [bs,hs.2]
 ·refine IntegrableOn.congr_fun (integrableOn_Ioi_rpow_of_lt (a:=-(3/2)) (by norm_num) zero_lt_one) (fun s hs=> ?_) bE
  simp [bs,not_le.2 (mem_Ioi.1 hs)]
lemma ss1 {s:ℝ} (hs:0< s) (h:s≤ 1):s≤ √√s:=by
 rw [Real.le_sqrt' hs,Real.le_sqrt' (by positivity),← pow_mul];exact pow_le_of_le_one hs.le h (by norm_num)
lemma bs_bd {s x a b:ℝ} (hs:0< s) (ha:0≤ a) (hb:0≤ b) (h1:s≤ 1→ |x| ≤ a* (s* √√s)) (h2:1≤ s→ |x| ≤ b* √s) :
  |x/s^2| ≤ (a+b)* bs s:=by
 rw [abs_div,aI (by positivity:0< s^2),bN (by positivity),← aQ]
 rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← bk hs.le] at h1;rw [Real.sqrt_eq_rpow] at h2
 unfold bs;split_ifs with h<;>rw [aL,← bM hs]
 ·have e:s* s^(1/2*(1/2):ℝ)= s^(-(3/4)+((2:ℕ):ℝ)):=by nth_rw 1 [← dy s];rw [← bM hs];norm_num
  rw [e] at h1;refine (h1 h).trans ?_;gcongr;linarith
 ·rw [show (1/2:ℝ)= -(3/2)+((2:ℕ):ℝ) by norm_num] at h2;refine (h2 (not_le.1 h).le).trans ?_;gcongr;linarith
lemma bsI {g:ℝ→ ℝ} {C:ℝ} (m:Measurable g) (h:∀ s,0< s→ |g s| ≤ C* bs s):cK g (Ioi 0):=
 (bs_int.const_mul C).mono' m.aestronglyMeasurable ((bK bE).mono h)
lemma lam_bd {e:ℝ} (he:0< e) (u:ℝ) {α s:ℝ} (hα:|α| ≤ 1) (hs:0< s) :
  |(2* La e u- La e (u+α*s)- La e (u-α*s))/s^2| ≤ (2*(1/e^2)+ 2*(1/√e+1/√e))* bs s:=by
 have a1:|α*s| ≤ s:=by rw [bc,aI hs];exact bv hs.le hα
 refine bs_bd hs (by positivity) (by positivity) (fun h=> (K4 he u _).trans ?_) (fun _=> ?_)
 ·gcongr;rw [← sq_abs,sq];exact dw a1 (a1.trans (ss1 hs h)) (al _) hs.le
 ·have g:∀ x,e≤ √(x^2+e^2):=fun x=> Real.le_sqrt_of_sq_le (by nlinarith [aU x])
  have k:∀ v,|u-v| = |α*s| → |La e u- La e v| ≤ √s* (1/√e+1/√e):=fun v hv=> (KK he he (g u) (g v)).trans (by rw [hv,sub_self,abs_zero,add_zero];gcongr)
  have h1:=k (u+α*s) (by rw [← dC];congr 1;ring);have h2:=k (u-α*s) (by congr 1;ring)
  calc
   _= |(La e u- La e (u+α*s))+ (La e u- La e (u-α*s))|:=by congr 1;ring
   _≤ _:=(abs_add_le _ _).trans (by linarith)
def HH (e:ℝ) (u:ℝ→ ℝ) (x:ℝ):ℝ:=∫ s in Ioi (0:ℝ),(u (x+s)- u (x-s))* qe e s
lemma ibp {φ φ':ℝ→ ℝ} (hd:∀ x,HasDerivAt φ (φ' x) x) {c C x:ℝ} (h2:∀ s,|2* φ x- φ (x+s)- φ (x-s)| ≤ c* s^2)
  (h3:∀ s,0< s→ |(2* φ x- φ (x+s)- φ (x-s))/s^2| ≤ C* bs s) (iH:cK (fun s=> (φ' (x+s)- φ' (x-s))* qe 0 s) (Ioi 0)) :
  ∫ s in Ioi (0:ℝ),(2* φ x- φ (x+s)- φ (x-s))/s^2= -HH 0 φ' x:=by
 have cφ:Continuous φ:=dB.2 fun x=> (hd x).continuousAt
 have hi:cK (fun s=> (2* φ x- φ (x+s)- φ (x-s))/s^2) (Ioi 0):=bsI (Measurable.div (by fun_prop) (by fun_prop)) h3
 set lam:ℝ→ ℝ:=fun s=> 2* φ x- φ (x+s)- φ (x-s) with hl
 have hG:∀ s∈ Ioi (0:ℝ),HasDerivAt (fun s=> lam s/ s) (-((φ' (x+s)- φ' (x-s))* qe 0 s)- lam s/s^2) s:=fun s hs=> by
  have hs:0< s:=hs
  have d:HasDerivAt lam (-φ' (x+s)- -φ' (x-s)) s:=(((hd (x+s)).comp_const_add x s).const_sub (2*φ x)).sub ((hd (x-s)).comp_const_sub x s)
  refine (d.div (hasDerivAt_id s) hs.ne').congr_deriv ?_
  rw [qe0];simp only [id];field_simp;ring
 have hc0:ContinuousWithinAt (fun s=> lam s/ s) (Ici 0) 0:=by
  refine ContinuousAt.continuousWithinAt ?_
  rw [ContinuousAt,div_zero]
  refine squeeze_zero_norm (a:=fun s=> c* |s|) (fun s=> ?_) ?_
  ·rcases eq_or_ne s 0 with rfl | hs
   ·simp
   ·rw [norm_div,aP,aP,bN (abs_pos.2 hs),aL,abs_mul_abs_self,← sq];exact h2 s
  ·simpa using (by fun_prop:Continuous fun s:ℝ=> c* |s|).tendsto 0
 have hl:Tendsto (fun s=> lam s/ s) atTop (𝓝 0):=by
  have h0:=(tendsto_rpow_neg_atTop (y:=1/2) (by norm_num)).const_mul C;rw [mul_zero] at h0
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [eventually_gt_atTop 1] with s h1
  have hs:0< s:=by linarith
  have:=h3 s hs;rw [bs,if_neg (not_le.2 h1)] at this
  rw [show lam s/ s= s* (lam s/s^2) by field_simp,norm_mul,aY hs.le,show (-(1/2):ℝ)= 1+ -(3/2) by norm_num,bM hs,dy,bO]
  exact aw this hs.le
 have:=integral_Ioi_of_hasDerivAt_of_tendsto hc0 hG (iH.neg.sub hi) hl
 have e:=cI iH.neg hi
 simp only [Pi.neg_apply] at e
 rw [e,integral_neg,div_zero,sub_zero] at this
 unfold HH;linarith
lemma at1 {e:ℝ} (he:0< e):Tendsto (fun x=> arctan (x/e)) atTop (𝓝 (π/2)):=(tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp (tendsto_id.atTop_div_const he)
lemma La_lim (e a b:ℝ) {l:Filter ℝ} (hl:Tendsto (fun s:ℝ=> |s|) l atTop):Tendsto (fun s=> La e (s+a)- La e (s+b)) l (𝓝 0):=by
 have t:∀ a:ℝ,Tendsto (fun s:ℝ=> |s+ a|) l atTop:=fun a =>
  tendsto_atTop_mono (fun s=> by have:=abs_sub (s+a) a;rw [dm] at this;linarith) (tendsto_atTop_add_const_right _ (-|a|) hl)
 have k:∀ a:ℝ,Tendsto (fun s=> kk (s+a)) l (𝓝 0):=fun a=> by
  unfold kk;simp only [one_div];exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp (t a))
 have h0:=((k a).add (k b)).const_mul (√(|a-b|+|e-e|));rw [add_zero,mul_zero] at h0
 refine squeeze_zero_norm' ?_ h0
 filter_upwards [(t a).eventually_gt_atTop 0,(t b).eventually_gt_atTop 0] with s h1 h2
 simpa using K1 e e (abs_pos.1 h1) (abs_pos.1 h2)
lemma B31 {e:ℝ} (he:0< e) (u:ℝ):∫ s in Ioi (0:ℝ),(2* La e u- La e (u+s)- La e (u-s))/s^2= pp e u:=by
 have qc:=qe_c he
 have hu:0< u^2+e^2:=by positivity
 have i1:cK (fun s=> (qe e (u+s)- qe e (u-s))* qe 0 s) (Ioi 0):=by
  refine bsI (C:=2*(1/e^2)+ 2*(1+abs u*(1/e))) (by simp only [qe0];exact Measurable.mul (by fun_prop) (by fun_prop)) fun s hs=> ?_
  rw [show (qe e (u+s)- qe e (u-s))* qe 0 s= (qe e (u+s)- qe e (u-s))* s/s^2 by rw [qe0];field_simp]
  refine bs_bd hs (by positivity) (by positivity) (fun h=> ?_) (fun h=> ?_)<;>rw [bc,aI hs]
  ·have:=qe_l he (u+s) (u-s);rw [show u+s-(u-s)= 2*s by ring,aI (by linarith:0< 2*s)] at this
   calc
    _≤ 1/e^2*(2*s)*√√s:=dw this (ss1 hs h) hs.le (by positivity)
    _= _:=by ring
  ·have k:∀ v,s≤ |v| + |u| → |qe e v| * s≤ 1+ abs u*(1/e):=fun v hv=> by
    have:|qe e v| * |v| ≤ 1:=by rw [← bc,qe,db,bm (div_nonneg (mul_self_nonneg v) (by positivity)),div_le_one (by positivity)];nlinarith [aU e]
    nlinarith [qe_b he v,al (qe e v),al u,aw hv (al (qe e v)),aC (qe_b he v) (al u)]
   have a1:=k (u+s) (by linarith [ch (u+s),neg_abs_le u,ch u]);have a2:=k (u-s) (by linarith [neg_abs_le (u-s),ch u])
   have:1≤ √s:=by rwa [Real.one_le_sqrt]
   calc
    _≤ (|qe e (u+s)| + |qe e (u-s)|)* s:=by gcongr;exact abs_sub _ _
    _≤ 2*(1+abs u*(1/e))*1:=by linarith
    _≤ _:=by gcongr
 rw [ibp (dLa he) (fun s=> K4 he u s) (fun s hs=> by simpa using lam_bd he u (α:=1) (by simp) hs) ((i1.const_mul (-(1/π))).congr (aX _ fun s=> by ring))]
 have dH:∀ s∈ Ioi (0:ℝ),HasDerivAt (fun s=> (u^2+e^2)⁻¹* (u*π* (La e (s+u)- La e (s+-u))+ e* (arctan ((s+-u)/e)+ arctan ((s+u)/e)))) ((qe e (u+s)- qe e (u-s))* qe 0 s) s:=fun s hs=> by
  have hs:0< s:=hs
  refine ((((((dLa he (s+u)).comp_add_const s u).sub ((dLa he (s+-u)).comp_add_const s (-u))).const_mul (u*π)).add ((((dat he (s+-u)).comp_add_const s (-u)).add ((dat he (s+u)).comp_add_const s u)).const_mul e)).const_mul ((u^2+e^2)⁻¹)).congr_deriv ?_
  rw [qe0,show u-s= -(s+-u) by ring,qe_neg,add_comm u s];unfold qe pp
  have h1:0< (s+-u)^2+e^2:=by positivity
  have h2:0< (s+u)^2+e^2:=by positivity
  field_simp;ring
 have t:∀ a:ℝ,Tendsto (fun s:ℝ=> s+ a) atTop atTop:=fun a=> tendsto_atTop_add_const_right _ a tendsto_id
 have cL:=La_cont he
 have:=integral_Ioi_of_hasDerivAt_of_tendsto (by fun_prop:Continuous _).continuousWithinAt dH i1 ((((La_lim e u (-u) tendsto_abs_atTop_atTop).const_mul (u*π)).add ((((at1 he).comp (t (-u))).add ((at1 he).comp (t u))).const_mul e)).const_mul _)
 have e1:HH 0 (fun x=> -(1/π)* qe e x) u= -(1/π)* ∫ s in Ioi (0:ℝ),(qe e (u+s)- qe e (u-s))* qe 0 s:=by
  rw [HH,← aO];congr 1;ext s;ring
 rw [e1,this,show La e (0+-u)= La e (0+u) by simp [La],show (0+-u)/e= -((0+u)/e) by ring,arctan_neg];unfold pp;field_simp;ring
lemma B3 {e:ℝ} (he:0< e) (u α:ℝ) :
  ∫ s in Ioi (0:ℝ),(2* La e u- La e (u+α*s)- La e (u-α*s))/s^2= |α| * pp e u:=by
 rcases eq_or_ne α 0 with rfl | hα
 ·simp [show 2* La e u- La e u- La e u= 0 by ring]
 have h:=integral_comp_mul_left_Ioi (fun s=> (2* La e u- La e (u+s)- La e (u-s))/s^2) 0 (abs_pos.2 hα)
 rw [mul_zero,B31 he] at h
 have h2:∀ s:ℝ,(2* La e u- La e (u+α*s)- La e (u-α*s))/s^2= α^2* ((2* La e u- La e (u+abs α*s)- La e (u-abs α*s))/(abs α*s)^2):=fun s=> by
  rw [cO,sq_abs];rcases abs_choice α with h | h<;>rw [h]
  ·field_simp
  ·rw [show u+ -α*s= u-α*s by ring,show u- -α*s= u+α*s by ring];field_simp;ring
 simp_rw [h2];rw [aO,h,smul_eq_mul,← sq_abs α];have:=abs_pos.2 hα;field_simp
lemma nile {α:Type*} [MeasurableSpace α] {μ:dr α} {f g:α→ ℝ} (hg:aN g μ) (h:∀ᵐ x ∂μ,|f x| ≤ g x):|∫ x,f x ∂μ| ≤ ∫ x,g x ∂μ:=
 norm_integral_le_of_norm_le (f:=f) hg h
lemma pps {e:ℝ} (he:0< e) (g:ℝ→ ℝ):∫ x,g x* pp e x= ∫ y,g (e*y)* (1+y^2)⁻¹:=by
 have h:=Measure.integral_comp_mul_left (fun x=> g x* pp e x) e
 rw [aI (inv_pos.2 he),smul_eq_mul,eq_inv_mul_iff_mul_eq₀ he.ne',← aO] at h
 rw [← h];congr 1;ext y;unfold pp;field_simp;ring
lemma pp_i {e:ℝ} (he:0< e):aN (pp e):=by
 refine ((integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero he.ne')).const_mul e⁻¹).congr (aX _ fun x=> ?_)
 unfold pp;field_simp;ring
def Qc (e:ℝ) (u:ℝ→ ℝ) (x:ℝ):ℝ:=∫ y,u y* qe e (x-y)
lemma dom {v:ℝ→ ℝ} {L:ℝ} (hv:Continuous v) (hi:aN v) (hL:∀ a b,|v a- v b| ≤ L* |a-b|) (x:ℝ):∃ D:ℝ→ ℝ,cK D (Ioi 0)∧ (∀ s,0< s→ ∀ e,|(v (x+s)- v (x-s))* qe e s| ≤ D s)∧ ∫ s in Ioi (0:ℝ),D s≤ 2*L+ 2* ∫ y,|v y|:=by
 have L0:0≤ L:=by have:=(al _).trans (hL 1 0);simpa using this
 have i1:aN ((Ioc (0:ℝ) 1).indicator fun _=> 2*L):=(integrable_indicator_iff cn).2 (integrableOn_const (by simp))
 have i2:=hi.abs.comp_add_left x;have i3:=hi.abs.comp_sub_left x
 have n1:∀ s,0≤ (Ioc (0:ℝ) 1).indicator (fun _=> 2*L) s:=fun s=> indicator_nonneg (fun _ _=> by positivity) s
 refine ⟨fun s=> (Ioc (0:ℝ) 1).indicator (fun _=> 2*L) s+ (|v (x+s)| + |v (x-s)|),(i1.add (i2.add i3)).integrableOn,fun s hs e=> ?_,?_⟩
 ·rw [bc];refine (aw (qe_s e hs) (al _)).trans ?_
  rw [mul_one_div,bN hs];beta_reduce
  have p:=add_nonneg (al (v (x+s))) (al (v (x-s)))
  by_cases h:s≤ 1
  ·rw [ag (show s∈ Ioc (0:ℝ) 1 from ⟨hs,h⟩)]
   have:=hL (x+s) (x-s);rw [show x+s-(x-s)= 2*s by ring,aI (show (0:ℝ)< 2*s by linarith)] at this
   nlinarith [aV p hs.le]
  ·have:=abs_sub (v (x+s)) (v (x-s));nlinarith [n1 s]
 ·refine (setIntegral_le_integral (i1.add (i2.add i3)) (aX _ fun s=> add_nonneg (n1 s) (add_nonneg (al _) (al _)))).trans (bz ?_)
  rw [integral_add' i1 (i2.add i3),integral_add' i2 i3,integral_indicator cn,integral_add_left_eq_self (fun y=> |v y|),integral_sub_left_eq_self (fun y=> |v y|)]
  simp;ring
lemma HH_b {v:ℝ→ ℝ} {L:ℝ} (hv:Continuous v) (hi:aN v) (hL:∀ a b,|v a- v b| ≤ L* |a-b|) (e x:ℝ):|HH e v x| ≤ 2*L+ 2* ∫ y,|v y|:=by
 obtain ⟨D,h1,h2,h3⟩:=dom hv hi hL x
 exact (nile h1 ((bK bE).mono fun s hs=> h2 s hs e)).trans h3
lemma HH_m {v:ℝ→ ℝ} (hv:Continuous v) (e:ℝ):Measurable fun q:ℝ × ℝ=> (v (q.1+q.2)- v (q.1-q.2))* qe e q.2:=by unfold qe;exact Measurable.mul (by fun_prop) (Measurable.div (by fun_prop) (by fun_prop))
lemma HH_i {v:ℝ→ ℝ} {L:ℝ} (hv:Continuous v) (hi:aN v) (hL:∀ a b,|v a- v b| ≤ L* |a-b|) (e x:ℝ):cK (fun s=> (v (x+s)- v (x-s))* qe e s) (Ioi 0):=by
 obtain ⟨D,h1,h2,-⟩:=dom hv hi hL x
 exact h1.mono' ((HH_m hv e).comp (an (a:=x) |>.prodMk dj)).aestronglyMeasurable ((bK bE).mono fun s hs=> h2 s hs e)
lemma HH_c {v:ℝ→ ℝ} {L:ℝ} (hv:Continuous v) (hi:aN v) (hL:∀ a b,|v a- v b| ≤ L* |a-b|) (x:ℝ):Continuous fun e=> HH e v x:=by
 obtain ⟨D,h1,h2,-⟩:=dom hv hi hL x
 refine continuous_of_dominated (fun e=> (HH_i hv hi hL e x).1) (fun e=> (bK bE).mono fun s hs=> h2 s hs e) h1 ((bK bE).mono fun s hs=> ?_)
 have hs:0< s:=hs
 unfold qe;exact a7.mul (a7.div (by fun_prop) fun e=> by positivity)
lemma cR {W:ℝ × ℝ→ ℝ} {Φ:ℝ} (hW:Continuous W) (hΦ:∀ q,|W q| ≤ Φ):Continuous fun q:ℝ × ℝ × ℝ=> ∫ y,W (q.2.1,q.2.2-q.1*y)* (1+y^2)⁻¹:=by
 have c:Continuous fun x:ℝ=> (1+x^2)⁻¹:=Continuous.inv₀ (by fun_prop) fun x=> by positivity
 refine continuous_of_dominated (bound:=fun x=> Φ* (1+x^2)⁻¹) (fun q=> (by fun_prop:Continuous _).aestronglyMeasurable) (fun q=> aX _ fun x=> ?_) (integrable_inv_one_add_sq.const_mul Φ) (aX _ fun x=> by fun_prop)
 rw [norm_mul,aY (by positivity:0≤ (1+x^2)⁻¹)];gcongr;exact hΦ _
lemma Q_i {e:ℝ} (he:0< e) {v:ℝ→ ℝ} (hi:aN v) (x:ℝ):aN fun y=> v y* qe e (x-y):=
 hi.mul_bdd (c:=1/e) ((qe_c he).comp (by fun_prop)).aestronglyMeasurable (aX _ fun y=> qe_b he _)
lemma Q_rep {e:ℝ} (he:0< e) {v:ℝ→ ℝ} (hi:aN v) (x:ℝ):Qc e v x= -HH e v x:=by
 have b:∀ w:ℝ→ ℝ,aN w→ aN fun s=> w s* qe e s:=fun w hw=> hw.mul_bdd (c:=1/e) (qe_c he).aestronglyMeasurable (aX _ fun y=> qe_b he _)
 have i1:=b _ (hi.comp_add_left x);have i2:=b _ (hi.comp_sub_left x)
 have e1:Qc e v x= -∫ s,v (x+s)* qe e s:=by
  unfold Qc;rw [← integral_add_left_eq_self _ x,← integral_neg];congr 1;ext s
  rw [show x-(x+s)= -s by ring,qe_neg];ring
 have e2:∫ s in Iic (0:ℝ),v (x+s)* qe e s= -∫ s in Ioi (0:ℝ),v (x-s)* qe e s:=by
  have:=integral_comp_neg_Ioi (0:ℝ) fun s=> v (x+s)* qe e s
  rw [neg_zero] at this;rw [← this,← integral_neg];congr 1;ext s;rw [qe_neg];ring_nf
 rw [e1,← integral_add_compl bE i1,compl_Ioi,e2,HH]
 simp only [sub_mul];rw [cI i1.integrableOn i2.integrableOn];ring
lemma q2_i {e:ℝ} (he:0< e):aN fun s=> qe e s^ 2:=by
 refine ((pp_i he).const_mul (1/e)).mono' ((qe_c he).pow 2).aestronglyMeasurable (aX _ fun s=> ?_)
 have h:0< s^2+e^2:=by positivity
 rw [aY (aU _),qe,pp,div_pow,show 1/e*(e/(s^2+e^2))= (s^2+e^2)/(s^2+e^2)^2 by field_simp]
 gcongr;linarith [aU e]
lemma q_am (e a b:ℝ):|qe e a* qe e b| ≤ qe e a ^2+ qe e b ^2:=by
 rw [bc];nlinarith [aU (|qe e a| - |qe e b|),sq_abs (qe e a),sq_abs (qe e b),aU (qe e a),aU (qe e b)]
lemma q_conv {e:ℝ} (he:0< e) {a:ℝ} (ha:a≠ 0):∫ x,qe e x* qe e (x+-a)= π* pp (2*e) a:=by
 have hd:0< a^2+ 4*e^2:=by positivity
 let G:ℝ→ ℝ:=fun s=> π* ((a^2+ 2*e^2)/ (a* (a^2+ 4*e^2)))* (La e (s+0)- La e (s+-a))+ e/(a^2+ 4*e^2)* (arctan (s/e)+ arctan ((s+-a)/e))
 have hG:∀ s,HasDerivAt G (qe e s* qe e (s+-a)) s:=fun s=> by
  refine (((((dLa he (s+0)).comp_add_const s 0).sub ((dLa he (s+-a)).comp_add_const s (-a))).const_mul _).add (((dat he s).add ((dat he (s+-a)).comp_add_const s (-a))).const_mul _)).congr_deriv ?_
  have h1:0< s^2+e^2:=by positivity
  have h2:0< (s+-a)^2+e^2:=by positivity
  rw [add_zero];unfold qe pp;field_simp;ring
 have cq:=qe_c he
 have hint:aN fun s=> qe e s* qe e (s+-a):=((q2_i he).add ((q2_i he).comp_add_right (-a))).mono' (by fun_prop:Continuous _).aestronglyMeasurable (aX _ fun s=> q_am e _ _)
 have tb:Tendsto (fun x=> arctan (x/e)) atBot (𝓝 (-(π/2))):=(tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp (tendsto_id.atBot_div_const he)
 have top:=((La_lim e 0 (-a) tendsto_abs_atTop_atTop).const_mul (π* ((a^2+ 2*e^2)/ (a* (a^2+ 4*e^2))))).add (((at1 he).add ((at1 he).comp (tendsto_atTop_add_const_right _ (-a) tendsto_id))).const_mul (e/(a^2+ 4*e^2)))
 have bot:=((La_lim e 0 (-a) tendsto_abs_atBot_atTop).const_mul (π* ((a^2+ 2*e^2)/ (a* (a^2+ 4*e^2))))).add ((tb.add (tb.comp (tendsto_atBot_add_const_right _ (-a) tendsto_id))).const_mul (e/(a^2+ 4*e^2)))
 rw [integral_of_hasDerivAt_of_tendsto hG hint bot top];unfold pp;field_simp;ring
lemma Q_sq {e:ℝ} (he:0< e) {u:ℝ→ ℝ} (hu:Continuous u) (hi:aN u) :
  ∫ x,Qc e u x^ 2= π* ∫ y,u y* ∫ x,u (y+2*e*x)* (1+x^2)⁻¹:=by
 let K:ℝ→ ℝ × ℝ→ ℝ:=fun x p=> u p.1* u p.2* (qe e (x-p.1)* qe e (x-p.2))
 have qc:=qe_c he
 have hK:aN (bF K) (aE.prod (aE.prod aE)):=by
  have m:∀ w:ℝ × ℝ→ ℝ,Continuous w→ aN (fun x:ℝ × (ℝ × ℝ)=> |u x.2.1* u x.2.2| * qe e (x.1- w x.2)^2) (aE.prod (aE.prod aE)):=fun w hw=> by
   refine (integrable_prod_iff' (by fun_prop:Continuous _).aestronglyMeasurable).2 ⟨aX _ fun p=> ((q2_i he).comp_sub_right (w p)).const_mul |u p.1* u p.2|,?_⟩
   have:∀ p:ℝ × ℝ,∫ x,‖|u p.1* u p.2| * qe e (x- w p)^2‖= |u p.1* u p.2| * ∫ x,qe e x^2:=fun p=> by
    simp only [norm_mul,norm_pow,aP,abs_abs,sq_abs];rw [aO,integral_sub_right_eq_self (fun x=> qe e x ^2)]
   simp only [this];exact (hi.mul_prod hi).abs.mul_const _
  refine ((m Prod.fst cF).add (m Prod.snd bt)).mono' (by unfold K;fun_prop:Continuous (bF K)).aestronglyMeasurable (aX _ fun x=> ?_)
  simp only [bF,K,Pi.add_apply,aP,← mul_add];rw [bc]
  exact aw (q_am _ _ _) (al _)
 have e1:∀ x,Qc e u x ^2= ∫ p,K x p ∂(aE.prod aE):=fun x=> by
  rw [sq,Qc,← integral_prod_mul];congr 1;ext p;simp only [K];ring
 simp only [e1]
 rw [integral_integral_swap hK]
 refine (integral_prod (fun p:ℝ × ℝ=> ∫ x,K x p) hK.integral_prod_right).trans ?_
 rw [← aO]
 congr 1;ext y
 rw [← pps (by linarith:0< 2*e) fun x=> u (y+x),bO,← aO,← aO,← integral_add_left_eq_self _ y]
 refine integral_congr_ae ?_
 filter_upwards [(countable_singleton (0:ℝ)).ae_notMem aE] with a ha
 simp only [K];rw [aO,← integral_add_right_eq_self _ y]
 simp only [dm,show ∀ x,x+y-(y+a)= x+-a from fun x=> by ring,q_conv he ha];ring
lemma lipC {v:ℝ→ ℝ} (h1:ContDiff ℝ 1 v) (h2:HasCompactSupport v):∃ L:ℝ,∀ a b,|v a- v b| ≤ L* |a-b|:=by
 obtain ⟨L,hL⟩:=h1.lipschitzWith_of_hasCompactSupport h2 (by simp)
 exact ⟨L,fun a b=> hL.dist_le_mul a b⟩
lemma B1 {u:ℝ→ ℝ} (hu:ContDiff ℝ 1 u) (hc:HasCompactSupport u) :
  aN (fun x=> HH 0 u x^ 2)∧ ∫ x,HH 0 u x^ 2= π^2* ∫ x,u x^ 2:=by
 have cu:=hu.continuous
 have iu:=cu.integrable_of_hasCompactSupport (μ:=aE) hc
 obtain ⟨L,hL⟩:=lipC hu hc
 have hw:ContDiff ℝ 1 fun y=> y* u y:=contDiff_id.mul hu
 have hwc:HasCompactSupport fun y=> y* u y:=hc.mul_left
 obtain ⟨L',hL'⟩:=lipC hw hwc
 have iw:=hw.continuous.integrable_of_hasCompactSupport (μ:=aE) hwc
 obtain ⟨N,hN⟩:=hc.exists_bound_of_continuous cu
 have hB:∀ e,0< e→ ∀ x,HH e u x ^2≤ ((2*L+ 2* ∫ y,|u y|)^2+ ((∫ y,|u y|)+ (2*L'+ 2* ∫ y,|y* u y|))^2)* (1+x^2)⁻¹:=fun e he x=> by
  have i:=Q_i he iu x;have j:=Q_i he iw x
  have e3:x* Qc e u x= (∫ y,u y* ((x-y)* qe e (x-y)))+ Qc e (fun y=> y* u y) x:=by
   unfold Qc;rw [← aO,← integral_add (((i.const_mul x).sub j).congr (aX _ fun y=> by simp only [Pi.sub_apply];ring)) j];congr 1;ext y;ring
  have b3:|∫ y,u y* ((x-y)* qe e (x-y))| ≤ ∫ y,|u y|:=by
   refine nile iu.abs (aX _ fun y=> ?_)
   rw [bc];refine mul_le_of_le_one_right (al _) ?_
   rw [qe,← mul_div_assoc,bm (div_nonneg (mul_self_nonneg _) (by positivity)),div_le_one (by positivity)];nlinarith [aU e]
  have b2:=HH_b hw.continuous iw hL' e x;rw [← dC,← Q_rep he iw] at b2
  have b4:=(abs_add_le _ _).trans (bu b3 b2);rw [← e3,Q_rep he iu] at b4
  have b1:=HH_b cu iu hL e x
  have c1:=sq_le_sq' (b9.1 b1).1 (b9.1 b1).2
  have c2:=sq_le_sq' (b9.1 b4).1 (b9.1 b4).2
  rw [← dK,cx (by positivity)];nlinarith
 have iB:=integrable_inv_one_add_sq.const_mul ((2*L+ 2* ∫ y,|u y|)^2+ ((∫ y,|u y|)+ (2*L'+ 2* ∫ y,|y* u y|))^2)
 have mm:∀ e,AEStronglyMeasurable (fun x=> HH e u x ^2) aE:=fun e=> ((HH_m cu e).stronglyMeasurable.integral_prod_right'.pow 2).aestronglyMeasurable
 have l1:∀ x,Tendsto (fun e=> HH e u x ^2) (𝓝[>] 0) (𝓝 (HH 0 u x ^2)):=fun x=> (((HH_c cu iu hL x).pow 2).tendsto 0).mono_left nhdsWithin_le_nhds
 have ev:∀ᶠ e in 𝓝[>] (0:ℝ),0< e:=self_mem_nhdsWithin
 have T1:=tendsto_integral_filter_of_dominated_convergence _ (dE mm) (ev.mono fun e he=> aX _ fun x=> by rw [aY (aU _)];exact hB e he x) iB (aX _ l1)
 refine ⟨iB.mono' (mm 0) (aX _ fun x=> ?_),tendsto_nhds_unique T1 ?_⟩
 ·rw [aY (aU _)];exact le_of_tendsto (l1 x) (ev.mono fun e he=> hB e he x)
 have cj:Continuous fun q:ℝ × ℝ=> ∫ x,u (q.2+2*q.1*x)* (1+x^2)⁻¹:=by
  refine ((cR (W:=fun q=> u q.2) (by fun_prop) fun q=> hN _).comp (by fun_prop:Continuous fun q:ℝ × ℝ=> (-(2*q.1),(0:ℝ),q.2))).congr fun q=> ?_
  simp only [Function.comp,neg_mul,sub_neg_eq_add]
 have cJ:Continuous fun e=> π* ∫ y,u y* ∫ x,u (y+2*e*x)* (1+x^2)⁻¹:=by
  refine a7.mul (continuous_parametric_integral_of_continuous (μ:=aE) (s:=tsupport u) (f:=fun e y=> u y* ∫ x,u (y+2*e*x)* (1+x^2)⁻¹) ?_ hc |>.congr fun e=> ?_)
  ·exact (by fun_prop:Continuous fun q:ℝ × ℝ=> u q.2).mul cj
  ·exact setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy=> by rw [image_eq_zero_of_notMem_tsupport hy,zero_mul]
 have:=(cJ.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
 simp only [mul_zero,zero_mul,add_zero,aO,integral_univ_inv_one_add_sq] at this
 convert this.congr' (ev.mono fun e he=> ?_) using 2
 ·rw [← aO,← aO];congr 1;ext x;ring
 ·rw [← Q_sq he cu iu];simp only [Q_rep he iu,neg_sq]
def nu:dr (ℝ × ℝ):=(aE.restrict (Icc 0 π)).prod (aE.restrict (Icc (-8) 8))
instance:IsFiniteMeasure nu:=by unfold nu;infer_instance
lemma nu_mem:∀ᵐ q ∂nu,q∈ Icc (0:ℝ) π ×ˢ Icc (-8:ℝ) 8:=by
 unfold nu;rw [Measure.prod_restrict];exact bK (b8.prod b8)
lemma nuI {g:ℝ × ℝ→ ℝ} (h:Continuous g):aN g nu:=by
 obtain ⟨B,hB⟩:=((dx (a:=(0:ℝ)) (b:=π)).prod (dx (a:=(-8:ℝ)) (b:=8))).exists_bound_of_continuousOn h.continuousOn
 exact (dI B).mono' h.aestronglyMeasurable (nu_mem.mono fun q hq=> hB q hq)
lemma kk_meas:Measurable kk:=by unfold kk;fun_prop
lemma kint:∃ C:ℝ,0≤ C∧ ∀ u:ℝ→ ℝ,Continuous u →
  aN (fun q:ℝ × ℝ=> kk (u q.1- q.2)) nu∧ ∫ q,kk (u q.1- q.2) ∂nu≤ C:=by
 set k1:=(Icc (-1:ℝ) 1).indicator kk with hk
 have k_int:aN k1:=by
  have h:=(intervalIntegral.intervalIntegrable_cpow' (a:=-1) (b:=1) (r:=((-(1/2):ℝ):ℂ)) (by rw [Complex.ofReal_re];norm_num)).norm
  rw [hk,integrable_indicator_iff b8,integrableOn_Icc_iff_integrableOn_Ioc]
  refine ((bT (by norm_num)).1 h).congr (aX _ fun x=> ?_)
  simp only [Complex.norm_cpow_real,Complex.norm_real,aP,kk];rw [di (al _),← Real.sqrt_eq_rpow,one_div]
 have k0:∀ x,0≤ k1 x:=fun x=> indicator_nonneg (fun _ _=> kk0 _) x
 have k1m:Measurable k1:=kk_meas.indicator b8
 have kb:∀ x,kk x≤ k1 x+ 1:=fun x=> by
  by_cases h:x∈ Icc (-1:ℝ) 1
  ·simp [hk,h]
  ·have:1≤ √|x|:=by rw [Real.one_le_sqrt];by_contra h';exact h (b9.1 (not_le.1 h').le)
   simp only [hk,ai h,zero_add,kk];exact (div_le_one (by linarith)).2 this
 refine ⟨π* (∫ x,k1 x)+ nu.real univ,add_nonneg (aV bI.le (integral_nonneg k0)) measureReal_nonneg,fun u hu=> ?_⟩
 let n2:dr (ℝ × ℝ):=(aE.restrict (Icc 0 π)).prod aE
 have hn:nu= n2.restrict (univ ×ˢ Icc (-8) 8):=by simp only [nu,n2];rw [← Measure.prod_restrict,Measure.restrict_univ]
 have mm:Measurable fun q:ℝ × ℝ=> u q.1- q.2:=by fun_prop
 have hi:aN (fun q:ℝ × ℝ=> k1 (u q.1- q.2)) n2:=by
  refine (integrable_prod_iff (k1m.comp mm).aestronglyMeasurable).2 ⟨aX _ fun t=> k_int.comp_sub_left (u t),?_⟩
  simp only [Function.comp,integral_sub_left_eq_self (fun p=> ‖k1 p‖) aE];exact dI _
 have hi':aN (fun q:ℝ × ℝ=> k1 (u q.1- q.2)) nu:=by rw [hn];exact hi.integrableOn
 have hI:=(hi'.add (dI 1)).mono' (kk_meas.comp mm).aestronglyMeasurable (aX _ fun q=> by rw [Function.comp,aY (kk0 _)];exact kb _)
 refine ⟨hI,(integral_mono hI (hi'.add (dI 1)) fun q=> kb _).trans ?_⟩
 simp only [Pi.add_apply]
 rw [integral_add hi' (dI _),integral_const,smul_eq_mul,bW]
 gcongr
 have e:∫ q,k1 (u q.1- q.2) ∂n2= π* ∫ x,k1 x:=by
  rw [integral_prod _ hi];simp only [integral_sub_left_eq_self k1 aE];simp [bI.le]
 rw [← e,hn];exact setIntegral_le_integral hi (aX _ fun q=> k0 _)
lemma ne_ae {u:ℝ→ ℝ} (hu:Continuous u):∀ᵐ q ∂nu,u q.1- q.2≠ 0:=by
 refine measure_eq_zero_iff_ae_notMem.1 ((Measure.measure_prod_null (isClosed_eq (by fun_prop:Continuous fun q:ℝ × ℝ=> u q.1- q.2) a7).measurableSet).2 (aX _ fun t=> ?_))
 have:Prod.mk t ⁻¹' {q:ℝ × ℝ | u q.1- q.2= 0}= {u t}:=by ext p;simp [sub_eq_zero,eq_comm]
 simp [this]
def ip (z:Pl) (t:ℝ):ℝ:=ap ℝ z (nV t)
lemma ip_eq (z:Pl) (t:ℝ):ip z t= z 1* cos t- z 0* sin t:=by
 simp [ip,nV,PiLp.inner_apply,Fin.sum_univ_two];ring
lemma ip_add (z k:Pl) (t:ℝ):ip (z+k) t= ip z t+ ip k t:=inner_add_left _ _ _
lemma ip_sub (z k:Pl) (t:ℝ):ip (z-k) t= ip z t- ip k t:=inner_sub_left _ _ _
lemma ip_e (s t t':ℝ):ip (s• eV t) t'= sin (t-t')* s:=by rw [ip_eq,sin_sub];simp [eV];ring
lemma n_e (t:ℝ):‖eV t‖= 1:=by simp [eV,EuclideanSpace.norm_eq,Fin.sum_univ_two]
lemma n_n (t:ℝ):‖nV t‖= 1:=by simp [nV,EuclideanSpace.norm_eq,Fin.sum_univ_two]
lemma ip_le (z:Pl) (t:ℝ):|ip z t| ≤ ‖z‖:=by have:=bC z (nV t);rwa [n_n,bW] at this
lemma ip_c (z:Pl):Continuous (ip z):=by simp only [funext (ip_eq z)];fun_prop
def UU (W:ℝ × ℝ→ ℝ) (e:ℝ) (z:Pl):ℝ:=∫ q,W q* La e (ip z q.1- q.2) ∂nu
lemma Uest {W:ℝ × ℝ→ ℝ} {Φ:ℝ} (hW:Continuous W) (hΦ:∀ q,|W q| ≤ Φ):∃ C:ℝ,0≤ C∧ (∀ e z,aN (fun q=> W q* La e (ip z q.1- q.2)) nu) ∧
  ∀ e e' z z',|UU W e z- UU W e' z'| ≤ C* √(‖z-z'‖+|e-e'|):=by
 obtain ⟨C,C0,hC⟩:=kint
 have Φ0:0≤ Φ:=(al _).trans (hΦ 0)
 have key:∀ e e' z z',aN (fun q=> W q* (La e (ip z q.1- q.2)- La e' (ip z' q.1- q.2))) nu ∧
   |∫ q,W q* (La e (ip z q.1- q.2)- La e' (ip z' q.1- q.2)) ∂nu| ≤ Φ* (C+C)* √(‖z-z'‖+|e-e'|):=fun e e' z z'=> by
  have c1:=ip_c z;have c2:=ip_c z'
  have hb:∀ᵐ q ∂nu,|W q* (La e (ip z q.1- q.2)- La e' (ip z' q.1- q.2))| ≤ Φ* (√(‖z-z'‖+|e-e'|)* (kk (ip z q.1- q.2)+ kk (ip z' q.1- q.2))):=by
   filter_upwards [ne_ae c1,ne_ae c2] with q h1 h2
   rw [bc];refine dw (hΦ q) ((K1 e e' h1 h2).trans (aC (Real.sqrt_le_sqrt ?_) (add_nonneg (kk0 _) (kk0 _)))) (al _) Φ0
   rw [sub_sub_sub_cancel_right,← ip_sub];gcongr;exact ip_le _ _
  have hi:=(((hC _ c1).1.add (hC _ c2).1).const_mul √(‖z-z'‖+|e-e'|)).const_mul Φ
  refine ⟨hi.mono' (by unfold La;exact (Measurable.mul (by fun_prop) (by fun_prop)).aestronglyMeasurable) hb,(nile hi hb).trans ?_⟩
  simp only [Pi.add_apply]
  rw [aO,aO,integral_add (hC _ c1).1 (hC _ c2).1,aL,bS (C+C)]
  have:=(hC _ c1).2;have:=(hC _ c2).2;gcongr
 have I:∀ e z,aN (fun q=> W q* La e (ip z q.1- q.2)) nu:=fun e z=> by
  have c1:=ip_c z;have c2:=La_cont one_pos
  exact ((key e 1 z z).1.add (nuI (by fun_prop:Continuous fun q:ℝ × ℝ=> W q* La 1 (ip z q.1- q.2)))).congr (aX _ fun q=> by simp only [Pi.add_apply];ring)
 refine ⟨Φ*(C+C),by positivity,I,fun e e' z z'=> ?_⟩
 unfold UU;rw [← cI (I _ _) (I _ _)];simp only [← mul_sub];exact (key e e' z z').2
lemma HU {W:ℝ × ℝ→ ℝ} {Φ:ℝ} (hW:Continuous W) (hΦ:∀ q,|W q| ≤ Φ) {e:ℝ} (he:0< e) (z:Pl) (t:ℝ) :
  cK (fun s:ℝ=> (2* UU W e z- UU W e (z+ s• eV t)- UU W e (z- s• eV t))/s^2) (Ioi 0) ∧
  ∫ s in Ioi (0:ℝ),(2* UU W e z- UU W e (z+ s• eV t)- UU W e (z- s• eV t))/s^2= ∫ q,W q* (|sin (t-q.1)| * pp e (ip z q.1- q.2)) ∂nu:=by
 obtain ⟨_,_,hI,-⟩:=Uest hW hΦ
 have Φ0:0≤ Φ:=(al _).trans (hΦ 0)
 let K:ℝ→ ℝ × ℝ→ ℝ:=fun s q=> W q* ((2* La e (ip z q.1- q.2)- La e (ip z q.1- q.2+ sin (t-q.1)*s)- La e (ip z q.1- q.2- sin (t-q.1)*s))/s^2)
 have c0:=La_cont he;have c2:=ip_c z
 have hK:aN (bF K) ((aE.restrict (Ioi 0)).prod nu):=by
  refine (bs_int.mul_prod (dI (Φ* (2*(1/e^2)+ 2*(1/√e+1/√e))))).mono' (by unfold K;exact (Measurable.mul (by fun_prop) (Measurable.div (by fun_prop) (by fun_prop))).aestronglyMeasurable) ?_
  refine (Measure.quasiMeasurePreserving_fst.ae (bK bE)).mono fun x hx=> ?_
  rw [bF,norm_mul]
  exact (dw (hΦ _) (lam_bd he _ (abs_sin_le_one _) hx) (al _) Φ0).trans_eq (by ring)
 have hs:∀ s:ℝ,(2* UU W e z- UU W e (z+ s• eV t)- UU W e (z- s• eV t))/s^2= ∫ q,K s q ∂nu:=fun s=> by
  have a4:=cI (((hI e z).const_mul 2).sub (hI e (z+ s• eV t))) (hI e (z- s• eV t));simp only [Pi.sub_apply] at a4
  unfold UU;rw [← aO,← cI ((hI e z).const_mul 2) (hI _ _),← a4,← integral_div]
  congr 1;ext q
  simp only [K,ip_add,ip_sub,ip_e]
  rw [add_sub_right_comm (ip z q.1),sub_right_comm (ip z q.1)];ring
 simp only [hs]
 refine ⟨hK.integral_prod_left,?_⟩
 rw [integral_integral_swap hK]
 congr 1;ext q
 simp only [K];rw [aO,B3 he]
lemma DA {W:ℝ × ℝ→ ℝ} {Φ:ℝ} (hW:Continuous W) (hΦ:∀ q,|W q| ≤ Φ) (h0:∀ t p,p ∉ Icc (-8:ℝ) 8→ W (t,p)= 0) {d:ℝ} (hd:0< d) :
  ∃ e₀> 0,∀ e,0< e→ e≤ e₀→ ∀ v:ℝ→ ℝ,Continuous v→ (∀ s,|v s| ≤ 4)→ ∀ t,
   |(1/π)* ∫ q,W q* (|sin (t-q.1)| * pp e (v q.1- q.2)) ∂nu- ∫ s in Icc 0 π,|sin (t-s)| * W (s,v s)| ≤ d:=by
 have pi:=bI
 have cr:=cR hW hΦ
 set R:ℝ × ℝ × ℝ→ ℝ:=fun q=> ∫ y,W (q.2.1,q.2.2-q.1*y)* (1+y^2)⁻¹
 have R0:∀ x:ℝ × ℝ,R (0,x)= W x* π:=fun x=> by simp only [R,zero_mul,sub_zero,Prod.mk.eta,aO,integral_univ_inv_one_add_sq]
 have ev:=((dx (a:=(0:ℝ)) (b:=π)).prod (dx (a:=(-4:ℝ)) (b:=4))).eventually_forall_of_forall_eventually (x₀:=(0:ℝ)) (P:=fun e x=> |R (e,x)- R (0,x)| < d) fun x _ =>
  ((by fun_prop:Continuous fun q:ℝ × ℝ × ℝ=> |R (q.1,q.2)- R (0,q.2)|).tendsto (0,x)).eventually_lt_const (by simpa using hd)
 obtain ⟨δ,δ0,hδ⟩:=Metric.eventually_nhds_iff.1 ev
 refine ⟨δ/2,by positivity,fun e he hle v hv v4 t=> ?_⟩
 have cp:=ppc he
 have hi:aN (fun q:ℝ × ℝ=> W q* (|sin (t-q.1)| * pp e (v q.1- q.2))) nu:=nuI (by fun_prop)
 have e1:∀ s,∫ p in Icc (-8:ℝ) 8,W (s,p)* (|sin (t-s)| * pp e (v s- p))= |sin (t-s)| * R (e,s,v s):=fun s=> by
  simp only [R];rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp=> by rw [h0 s p hp,zero_mul]),← integral_sub_left_eq_self _ aE (v s),← pps he fun x=> W (s,v s- x),← aO]
  congr 1;ext x;rw [sub_sub_cancel];ring
 have cc:∀ e,Continuous fun s=> |sin (t-s)| * R (e,s,v s):=fun e=> by fun_prop
 have e3:(1/π)* ∫ q,W q* (|sin (t-q.1)| * pp e (v q.1- q.2)) ∂nu- ∫ s in Icc 0 π,|sin (t-s)| * W (s,v s)
   = (1/π)* ∫ s in Icc 0 π,(|sin (t-s)| * R (e,s,v s)- |sin (t-s)| * R (0,s,v s)):=by
  rw [cI (cc e).integrableOn_Icc (cc 0).integrableOn_Icc,nu,integral_prod _ hi];simp only [e1];simp only [R0,← aL,integral_mul_const];field_simp
 rw [e3,bc,aI (by positivity)]
 have:=norm_setIntegral_le_of_norm_le_const (μ:=aE) (s:=Icc 0 π) (C:=d) (f:=fun s=> |sin (t-s)| * R (e,s,v s)- |sin (t-s)| * R (0,s,v s)) (by simp) (fun s hs=> by
  rw [← mul_sub,norm_mul,aP,abs_abs]
  refine (dw (abs_sin_le_one _) (hδ (y:=e) ?_ (s,v s) ⟨hs,b9.1 (v4 s)⟩).le (al _) c6).trans_eq (dh d)
  rw [Real.dist_eq,sub_zero,aI he];linarith)
 rw [Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal (by linarith),sub_zero] at this
 calc
  _≤ 1/π* (d*π):=by gcongr;exact this
  _= d:=by field_simp
lemma U_cd {W:ℝ × ℝ→ ℝ} (hW:Continuous W) {e:ℝ} (he:0< e):ContDiff ℝ 2 (UU W e):=by
 let b:ContDiffBump (0:ℝ × ℝ):=⟨8,9,by norm_num,by norm_num⟩
 have hx:∀ i:Fin 2,ContDiff ℝ 2 fun x:Pl × (ℝ × ℝ)=> x.1 i:=fun i=> (EuclideanSpace.proj (𝕜:=ℝ) i).contDiff.comp contDiff_fst
 have cg:ContDiff ℝ 2 fun x:Pl × (ℝ × ℝ)=> b x.2* La e (ip x.1 (-x.2.1)+ x.2.2):=by
  simp only [ip_eq];unfold La
  exact (b.contDiff.comp contDiff_snd).mul (cZ.mul (((((((hx 1).mul (Real.contDiff_cos.comp contDiff_snd.fst.neg)).sub ((hx 0).mul (Real.contDiff_sin.comp contDiff_snd.fst.neg))).add contDiff_snd.snd).pow 2).add cZ).log fun x=> by positivity))
 have h:=contDiffOn_convolution_right_with_param_comp (μ:=nu) (n:=2) (ContinuousLinearMap.mul ℝ ℝ) (s:=univ) (v:=fun _:Pl=> (0:ℝ × ℝ)) contDiffOn_const (f:=W)
  (g:=fun z q=> b q* La e (ip z (-q.1)+ q.2)) isOpen_univ (bf 0 9) (fun z q _ hq=> by rw [b.zero_of_le_dist (not_le.1 hq).le,zero_mul]) hW.locallyIntegrable cg.contDiffOn
 refine Eq.mpr (congrArg (ContDiff ℝ 2) (funext fun z=> ?_)) (contDiffOn_univ.1 h)
 refine integral_congr_ae (nu_mem.mono fun q hq=> ?_)
 have:b (0-q)= 1:=b.one_of_mem_closedBall (by
  rw [az,zero_sub,norm_neg,Prod.norm_def,aP,aP]
  exact max_le (b9.2 ⟨by linarith [hq.1.1],by linarith [hq.1.2,Real.pi_le_four]⟩) (b9.2 hq.2))
 simp only [ContinuousLinearMap.mul_apply',this,dh];simp [sub_eq_add_neg]
lemma chi_c:Continuous chi:=by unfold chi;fun_prop
lemma chi_1 {p:ℝ} (h:|p| ≤ 4):chi p= 1:=by
 simp only [chi,max_eq_left ((min_le_right 1 _).trans (by linarith:(|p| - 4)/ 4≤ 0))];norm_num
lemma chi_0 {p:ℝ} (h:p ∉ Icc (-8:ℝ) 8):chi p= 0:=by
 have h8:8≤ |p|:=by by_contra h';exact h (b9.1 (not_le.1 h').le)
 simp only [chi,min_eq_left (by linarith:1≤ (|p| - 4)/ 4)];norm_num
def ct (t:ℝ):ℝ:=max 0 (min π t)
def wf (f:ℝ→ ℝ→ ℝ) (q:ℝ × ℝ):ℝ:=chi q.2* f q.2 (ct q.1)
lemma ct_eq {t:ℝ} (h:t∈ Icc 0 π):ct t= t:=by unfold ct;rw [min_eq_right h.2,max_eq_right h.1]
lemma wf_0 (f:ℝ→ ℝ→ ℝ) (t:ℝ) {p:ℝ} (h:p ∉ Icc (-8:ℝ) 8):wf f (t,p)= 0:=by simp only [wf,chi_0 h,zero_mul]
lemma wf_c {f:ℝ→ ℝ→ ℝ} (hf:LL f):Continuous (wf f):=by
 have h1:=chi_c;have h2:Continuous fun q:ℝ × ℝ=> (q.2,ct q.1):=by unfold ct;fun_prop
 exact (h1.comp bt).mul (hf.cont.comp h2)
lemma wf_b {f:ℝ→ ℝ→ ℝ} (hf:LL f):∃ Φ:ℝ,∀ q,|wf f q| ≤ Φ:=by
 obtain ⟨B,hB⟩:=((dx (a:=(0:ℝ)) (b:=π)).prod (dx (a:=(-8:ℝ)) (b:=8))).exists_bound_of_continuousOn (wf_c hf).continuousOn
 have cm:∀ t,ct t∈ Icc 0 π:=fun t=> ⟨bp _ _,max_le bI.le (min_le_left _ _)⟩
 refine ⟨B,fun ⟨t,p⟩=> ?_⟩
 by_cases h:p∈ Icc (-8:ℝ) 8
 ·rw [show wf f (t,p)= wf f (ct t,p) by simp only [wf,ct_eq (cm t)]];exact hB _ ⟨cm t,h⟩
 ·rw [wf_0 f t h,abs_zero];exact (aJ _).trans (hB (0,0) (by simp [bI.le]))
def VV (f:ℝ→ ℝ→ ℝ) (h:Pl) (e:ℝ) (z:Pl):ℝ:=UU (wf f) e (z+h)- UU (wf f) e z
lemma Vh_eq {f:ℝ→ ℝ→ ℝ} (hf:LL f) (h:Pl):Vh f h= VV f h 0:=by
 obtain ⟨Φ,hΦ⟩:=wf_b hf
 obtain ⟨-,-,hI,-⟩:=Uest (wf_c hf) hΦ
 have La0:∀ x,La 0 x= -(1/π)* bL |x|:=fun x=> by
  unfold La;rw [zero_pow two_ne_zero,add_zero,← sq_abs,Real.log_pow];push_cast;field_simp
 ext z
 have:aN (fun q=> wf f q* La 0 (ip (z+h) q.1- q.2)- wf f q* La 0 (ip z q.1- q.2)) nu:=(hI 0 (z+h)).sub (hI 0 z)
 unfold VV UU;rw [← cI (hI _ _) (hI _ _)];unfold nu at *
 rw [integral_prod _ this,Vh,aS bI.le,← integral_Icc_eq_integral_Ioc,← aO]
 refine setIntegral_congr_fun b8 fun t ht=> ?_
 simp only []
 rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp=> by rw [wf_0 f t hp,zero_mul,zero_mul,sub_zero]),← aO]
 refine integral_congr_ae ?_
 filter_upwards [(countable_singleton (ip (z+h) t)).ae_notMem aE,(countable_singleton (ip z t)).ae_notMem aE] with p h1 h2
 change -(1/π)* (chi p* f p t* bL (|ip (z+h) t- p| / |ip z t- p|))= _
 rw [Real.log_div (abs_ne_zero.2 (sub_ne_zero.2 (Ne.symm h1))) (abs_ne_zero.2 (sub_ne_zero.2 (Ne.symm h2))),La0,La0,wf,ct_eq ht];ring
lemma sq2 {s:ℝ} (hs:0≤ s) (h:s≤ 1):√s≤ √√s:=Real.sqrt_le_sqrt (by rw [Real.le_sqrt hs hs];nlinarith)
lemma ne {s:ℝ} (hs:0< s) (t:ℝ):‖s• eV t‖= s:=by rw [bR,n_e,bW,aY hs.le]
lemma VP {f:ℝ→ ℝ→ ℝ} (hf:LL f) (h:Pl):∃ C:ℝ,0≤ C∧ (∀ e,Continuous (VV f h e))∧ (∀ e z,|VV f h e z| ≤ C) ∧
  (∀ e z t s,0< s→ |VV f h e (z+ s• eV t)- VV f h e (z- s• eV t)| ≤ C* √s)∧ ∀ e z,0≤ e→ |VV f h e z- VV f h 0 z| ≤ C* √e:=by
 obtain ⟨Φ,hΦ⟩:=wf_b hf
 obtain ⟨C,C0,-,H⟩:=Uest (wf_c hf) hΦ
 have d:∀ {a b c d x:ℝ},|a-c| ≤ C*x→ |b-d| ≤ C*x→ |a-b-(c-d)| ≤ 2*(C*x):=fun h1 h2=> by rw [sub_sub_sub_comm];exact (abs_sub _ _).trans (by linarith)
 refine ⟨C*√‖h‖+4*C,by positivity,fun e=> ?_,fun e z=> (H e e (z+h) z).trans ?_,fun e z t s hs=> ?_,fun e z he=> ?_⟩
 ·refine dB.2 fun z=> tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _=> aJ _) (fun y=> d (H e e (y+h) (z+h)) (by rw [add_sub_add_right_eq_sub];exact H e e y z)) ?_)
  simpa using (by fun_prop:Continuous fun y:Pl=> 2*(C* √(‖y- z‖+|e-e|))).tendsto z
 ·simp;linarith
 ·have k:|VV f h e (z+ s• eV t)- VV f h e (z- s• eV t)| ≤ 2*(C*√(‖z+ s• eV t- (z- s• eV t)‖+|e-e|)):=
   d (by have:=H e e (z+ s• eV t+ h) (z- s• eV t+ h);rwa [add_sub_add_right_eq_sub] at this) (H e e _ _)
  rw [show z+ s• eV t- (z- s• eV t)= (2*s)• eV t by module,ne (by positivity),sub_self,abs_zero,add_zero] at k
  have:√(2*s)≤ 2* √s:=by rw [Real.sqrt_le_iff];exact ⟨by positivity,by nlinarith [Real.sq_sqrt hs.le]⟩
  refine k.trans ?_;nlinarith [aw this C0,aV (aV C0 (dz ‖h‖)) (dz s)]
 ·have k:=d (H e 0 (z+h) (z+h)) (by simpa using H e 0 z z)
  rw [sub_self,norm_zero,zero_add,sub_zero,bm he] at k
  refine k.trans ?_;nlinarith [aV C0 (dz e),aV (aV C0 (dz ‖h‖)) (dz e)]
lemma etaC {η:Pl→ ℝ} (hη:ContDiff ℝ 2 η) (hc:HasCompactSupport η):∃ C:ℝ,0≤ C ∧
  (∀ z k,|2* η z- η (z+k)- η (z-k)| ≤ C* ‖k‖^2)∧ (∀ z k,|η z- η (z+k)| ≤ C* ‖k‖)∧ ∀ z,|η z| ≤ C:=by
 obtain ⟨C1,h1⟩:=hη.lipschitzWith_of_hasCompactSupport hc (by simp)
 obtain ⟨C2,h2⟩:=(hη.fderiv_right (m:=1) (by norm_num)).lipschitzWith_of_hasCompactSupport (hc.fderiv ℝ) (by simp)
 obtain ⟨C3,h3⟩:=hc.exists_bound_of_continuous hη.continuous
 have C30:0≤ C3:=(aJ _).trans (h3 0)
 have:=C1.coe_nonneg;have:=C2.coe_nonneg
 refine ⟨C1+ 2*C2+ C3,by positivity,fun z k=> (sd (fun x=> ((hη.differentiable (by simp)) x).hasFDerivAt) (C:=C2) (fun x y=> by simpa [dist_eq_norm] using h2.dist_le_mul x y) z k).trans ?_,fun z k=> ?_,fun z=> (h3 z).trans (by linarith)⟩
 ·gcongr;linarith
 ·have:=h1.dist_le_mul z (z+k)
  rw [dist_eq_norm,dist_eq_norm,sub_add_cancel_left,norm_neg] at this
  refine this.trans ?_;gcongr;linarith
def br (η X:Pl→ ℝ) (z:Pl) (t s:ℝ):ℝ:=
 ((η z- η (z+ s• eV t))* X (z+ s• eV t)+ (η z- η (z- s• eV t))* X (z- s• eV t))/ s^ 2
lemma br1 {η X:Pl→ ℝ} {E:ℝ} (h1:∀ z k,|2* η z- η (z+k)- η (z-k)| ≤ E* ‖k‖^2) (h2:∀ z k,|η z- η (z+k)| ≤ E* ‖k‖) (z:Pl) (t:ℝ) {s:ℝ} (hs:0< s) :
  |br η X z t s| ≤ E* (|X (z- s• eV t)| + |X (z+ s• eV t)- X (z- s• eV t)|/s):=by
 have g1:=h1 z (s• eV t);have g2:=h2 z (s• eV t);rw [ne hs] at g1 g2
 rw [br,abs_div,aI (by positivity:0< s^2),bN (by positivity),show (η z- η (z+ s• eV t))* X (z+ s• eV t)+ (η z- η (z- s• eV t))* X (z- s• eV t) =
  (2* η z- η (z+ s• eV t)- η (z- s• eV t))* X (z- s• eV t)+ (η z- η (z+ s• eV t))* (X (z+ s• eV t)- X (z- s• eV t)) by ring]
 calc
  _≤ _:=abs_add_le _ _
  _≤ E*s^2*|X (z- s• eV t)| + E*s*|X (z+ s• eV t)- X (z- s• eV t)|:=by rw [bc,bc];gcongr
  _= _:=by field_simp
lemma br2 {η X:Pl→ ℝ} {D:ℝ} (z:Pl) (h:∀ w,|η z- η w| ≤ D) (t s:ℝ):|br η X z t s| ≤ D* (|X (z+ s• eV t)| + |X (z- s• eV t)|)/ s^2:=by
 rw [br,abs_div,bm (aU s),mul_add]
 gcongr;refine (abs_add_le _ _).trans ?_;rw [bc,bc];gcongr<;>exact h _
lemma ER {η:Pl→ ℝ} (hη:ContDiff ℝ 2 η) (hc:HasCompactSupport η):∃ C:ℝ,0≤ C∧ ∀ (X:Pl→ ℝ) (a b:ℝ),0≤ a→ 0≤ b →
  (∀ z,|X z| ≤ a)→ (∀ z t s,0< s→ s≤ 1→ |X (z+ s• eV t)- X (z- s• eV t)| ≤ b* √√s)→ ∀ z t s,0< s→ |br η X z t s| ≤ C* (a+b)* bs s:=by
 obtain ⟨C,C0,h1,h2,h3⟩:=etaC hη hc
 refine ⟨5*C,by positivity,fun X a b a0 b0 ha hb z t s hs=> ?_⟩
 have e:br η X z t s= br η X z t s* s^2/ s^2:=by field_simp
 have s2:=aU s
 rw [e];refine (bs_bd (a:=C*(a+b)) (b:=4*C*(a+b)) hs (by positivity) (by positivity) (fun h=> ?_) (fun h=> ?_)).trans (bz (by ring))<;>rw [bc,bm s2]
 ·have q:=ss1 hs h
  calc
   _≤ C*(a+ b*√√s/s)*s^2:=by gcongr;exact (br1 h1 h2 z t hs).trans (by gcongr;exacts [ha _,hb z t s hs h])
   _= C*(a*(s*s)+ b*(s*√√s)):=by field_simp
   _≤ C*(a*(s*√√s)+ b*(s*√√s)):=by gcongr
   _= _:=by ring
 ·have s1:1≤ √s:=by rwa [Real.one_le_sqrt]
  calc
   _≤ 2*C*(a+a)/s^2*s^2:=by gcongr;exact (br2 z (D:=2*C) (fun w=> (abs_sub _ _).trans (by linarith [h3 z,h3 w])) t s).trans (by gcongr<;>exact ha _)
   _= 4*C*a*1:=by field_simp;ring
   _≤ _:=by gcongr;linarith
lemma br_m {η:Pl→ ℝ} (h:Continuous η) {X:Pl→ ℝ} (hX:Continuous X) (z:Pl) (t:ℝ):Measurable (br η X z t):=by unfold br;exact Measurable.div (by fun_prop) (by fun_prop)
lemma eV_eq (t:ℝ):eV t= cos t• (!₂[1,0]:Pl)+ sin t• (!₂[0,1]:Pl):=by ext i;fin_cases i<;>simp [eV]
lemma nV_eq (t:ℝ):nV t= (-sin t)• (!₂[1,0]:Pl)+ cos t• (!₂[0,1]:Pl):=by ext i;fin_cases i<;>simp [nV]
lemma eV_c:Continuous eV:=by rw [funext eV_eq];fun_prop
lemma nV_c:Continuous nV:=by rw [funext nV_eq];fun_prop
lemma ErC {η:Pl→ ℝ} (hη:ContDiff ℝ 2 η) (hc:HasCompactSupport η) {X:Pl→ ℝ} (cX:Continuous X) {a b:ℝ} (a0:0≤ a) (b0:0≤ b)
  (ha:∀ z,|X z| ≤ a) (hb:∀ z t s,0< s→ s≤ 1→ |X (z+ s• eV t)- X (z- s• eV t)| ≤ b* √√s):Continuous fun x:Pl × ℝ=> Err η X x.1 x.2:=by
 obtain ⟨E,E0,hE⟩:=ER hη hc
 have cη:=hη.continuous;have ce:=eV_c
 change Continuous fun x:Pl × ℝ=> (1/π)* ∫ s in Ioi (0:ℝ),br η X x.1 x.2 s
 refine a7.mul (continuous_of_dominated (fun x=> (br_m cη cX x.1 x.2).aestronglyMeasurable) (fun x=> (bK bE).mono fun s hs=> hE X a b a0 b0 ha hb x.1 x.2 s hs) (bs_int.const_mul _) (aX _ fun s=> ?_))
 unfold br;exact Continuous.div_const (by fun_prop) _
lemma VQ {f:ℝ→ ℝ→ ℝ} (hf:LL f) (h:Pl):∃ C:ℝ,0≤ C∧ Continuous (Vh f h)∧ (∀ z,|Vh f h z| ≤ C) ∧
  ∀ z t s,0< s→ s≤ 1→ |Vh f h (z+ s• eV t)- Vh f h (z- s• eV t)| ≤ C* √√s:=by
 obtain ⟨C,C0,a,b,c,-⟩:=VP hf h
 rw [Vh_eq hf]
 exact ⟨C,C0,a 0,b 0,fun z t s hs h1=> (c 0 z t s hs).trans (aw (sq2 hs.le h1) C0)⟩
lemma Err_c {η:Pl→ ℝ} (hη:ContDiff ℝ 2 η) (hc:HasCompactSupport η) {f:ℝ→ ℝ→ ℝ} (hf:LL f) (h:Pl) :
  Continuous fun x:Pl × ℝ=> Err η (Vh f h) x.1 x.2:=by
 obtain ⟨C,C0,cV,v1,v2⟩:=VQ hf h
 exact ErC hη hc cV C0 C0 v1 v2
lemma field0 {f:ℝ→ ℝ→ ℝ} (hf:LL f) {h:Pl} (h0:h≠ 0) (h1:‖h‖≤ 1) {η:Pl→ ℝ}
  (hη:ContDiff ℝ 2 η) {r₁:ℝ} (hs:tsupport η⊆ ac 0 r₁) (hr₁:r₁≤ 5/2) :
  ∀ ε> 0,∃ g:Pl→ ℝ,ContDiff ℝ 2 g∧ tsupport g⊆ ac 0 r₁ ∧
   ∀ z t,|η z* (F f (z+ h) t- F f z t)+ Err η (Vh f h) z t- HalfLap g z t| ≤ ε:=by
 intro ε hε
 have pi:=bI
 have hc:HasCompactSupport η:=(bf (0:Pl) r₁).of_isClosed_subset (isClosed_tsupport _) hs
 have cw:=wf_c hf
 obtain ⟨Φ,hΦ⟩:=wf_b hf
 obtain ⟨C,C0,Vc,v1,osc,v3⟩:=VP hf h
 obtain ⟨E,E0,hE⟩:=ER hη hc
 obtain ⟨N,N0,-,-,hN⟩:=etaC hη hc
 rw [Vh_eq hf]
 set V:=VV f h
 set S:=∫ s in Ioi (0:ℝ),bs s
 have iE:∀ e z t,cK (br η (V e) z t) (Ioi 0):=fun e z t=> bsI (br_m hη.continuous (Vc e) z t) fun s hs =>
  hE (V e) C C C0 C0 (v1 e) (fun z t s hs h=> (osc e z t s hs).trans (aw (sq2 hs.le h) C0)) z t s hs
 have eE:∀ e z t,Err η (V e) z t= (1/π)* ∫ s in Ioi (0:ℝ),br η (V e) z t s:=fun e z t=> rfl
 have cE:∀ e,0< e→ e≤ 1→ ∀ z t,|Err η (V 0) z t- Err η (V e) z t| ≤ (1/π)* |E*(3*C)*S| * √√e:=fun e he h1e z t=> by
  have b:∀ s,0< s→ |br η (fun y=> V e y- V 0 y) z t s| ≤ E*(C*√√e+2*C*√√e)* bs s:=fun s hs=> by
   refine hE _ _ _ (by positivity) (by positivity) (fun y=> (v3 e y he.le).trans (aw (sq2 he.le h1e) C0)) (fun z t s hs h=> ?_) z t s hs
   set x:=V e (z+ s• eV t)- V 0 (z+ s• eV t)- (V e (z- s• eV t)- V 0 (z- s• eV t)) with hx
   have x1:|x| ≤ 2*C*√e:=(abs_sub _ _).trans (by linarith [v3 e (z+ s• eV t) he.le,v3 e (z- s• eV t) he.le])
   have x2:|x| ≤ 2*C*√s:=by
    rw [hx,sub_sub_sub_comm];exact (abs_sub _ _).trans (by linarith [osc e z t s hs,osc 0 z t s hs])
   refine abs_le_of_sq_le_sq ?_ (by positivity)
   calc
    x^2= abs x* abs x:=by rw [abs_mul_abs_self,sq]
    _≤ (2*C*√e)*(2*C*√s):=by gcongr
    _= (2*C*√√e*√√s)^2:=by rw [cO,cO,Real.sq_sqrt (dz _),Real.sq_sqrt (dz _)];ring
  rw [eE,eE,← mul_sub,← cI (iE _ _ _) (iE _ _ _),bc,aI (by positivity:0< 1/π),aL]
  refine aw ((nile (bs_int.const_mul _) ((bK bE).mono fun s hs=> (bz ?_).trans (b s hs))).trans ?_) (by positivity)
  ·rw [← dC];congr 1;unfold br;ring
  ·rw [aO,show E*(C*√√e+2*C*√√e)*S= E*(3*C)*S*√√e by ring];gcongr;exact ch _
 set K:=(1/π)* |E*(3*C)*S|
 have K0:0≤ K:=by positivity
 obtain ⟨e₀,e00,he₀⟩:=DA cw hΦ (fun t p hp=> wf_0 f t hp) (d:=ε/(4*(N+1))) (by positivity)
 let e:=min e₀ (min 1 ((ε/(2*(K+1)))^4))
 have he:0< e:=by positivity
 have e2:√√e≤ ε/(2*(K+1)):=by
  rw [Real.sqrt_le_left (by positivity),Real.sqrt_le_left (by positivity),← pow_mul];exact (min_le_right _ _).trans (min_le_right _ _)
 have hH:∀ z t,HalfLap (fun y=> η y* V e y) z t= η z* ((1/π)* ∫ q,wf f q* (|sin (t-q.1)| * pp e (ip (z+h) q.1- q.2)) ∂nu
   - (1/π)* ∫ q,wf f q* (|sin (t-q.1)| * pp e (ip z q.1- q.2)) ∂nu)+ Err η (V e) z t:=fun z t=> by
  obtain ⟨i1,i2⟩:=HU cw hΦ he (z+h) t;obtain ⟨j1,j2⟩:=HU cw hΦ he z t
  have k:=integral_add ((i1.sub j1).const_mul (η z)) (iE e z t);simp only [Pi.sub_apply] at k
  rw [← i2,← j2,eE,← mul_sub,← cI i1 j1,bO,← aO,← mul_add,← k,HalfLap]
  congr 2;ext s;simp only [br,V,VV];rw [add_right_comm z h,sub_add_eq_add_sub z _ h];ring
 refine ⟨fun y=> η y* V e y,hη.mul (((U_cd cw he).comp (contDiff_id.add cZ)).sub (U_cd cw he)),(tsupport_mul_subset_left (f:=η) (g:=V e)).trans hs,fun z t=> ?_⟩
 have a1:=(cE e he ((min_le_right _ _).trans (min_le_left _ _)) z t).trans (aw e2 K0)
 have a2:∀ {x},0≤ x→ x* (ε/(2*(x+1)))≤ ε/2:=fun h=> by rw [mul_div_assoc',div_le_div_iff₀ (by positivity) (by norm_num)];nlinarith
 rw [hH,add_sub_add_comm,← mul_sub]
 refine (abs_add_le _ _).trans ((bu ?_ (a1.trans (a2 K0))).trans_eq (add_halves ε))
 by_cases hz:η z= 0
 ·rw [hz];simpa using (half_pos hε).le
 have zr:‖z‖≤ 5/2:=by simpa using (hs (subset_tsupport _ hz)).trans hr₁
 have FF:∀ y:Pl,‖y‖≤ 4→ |F f y t- (1/π)* ∫ q,wf f q* (|sin (t-q.1)| * pp e (ip y q.1- q.2)) ∂nu| ≤ ε/(4*(N+1)):=fun y hy=> by
  have b:=he₀ e he (min_le_left _ _) _ (ip_c y) (fun s=> (ip_le y s).trans hy) t
  rw [abs_sub_comm];convert b using 3
  unfold F P A;rw [aS pi.le,← integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun b8 fun s hs=> ?_
  simp only [wf,ct_eq hs,chi_1 ((ip_le y s).trans hy),dh];rfl
 rw [bc,sub_sub_sub_comm]
 calc
  _≤ N* (ε/(4*(N+1))+ ε/(4*(N+1))):=by gcongr;exacts [hN z,(abs_sub _ _).trans (bu (FF _ ((cQ _ _).trans (by linarith))) (FF _ (by linarith)))]
  _= N* (ε/(2*(N+1))):=by field_simp;ring
  _≤ _:=a2 N0
lemma wp2_field {f:ℝ→ ℝ→ ℝ} (hf:LL f) {h:Pl} (h0:h≠ 0) (h1:‖h‖≤ 1) {η:Pl→ ℝ}
  (hη:ContDiff ℝ 2 η) {r₁ r:ℝ} (hs:tsupport η⊆ ac 0 r₁) (hr₁:r₁≤ 5/2) (hr:r₁≤ r) :
  Admissible r (fun z t=> η z* (F f (z+ h) t- F f z t)+ Err η (Vh f h) z t):=fun ε hε=> by
 obtain ⟨g,a,b,c⟩:=field0 hf h0 h1 hη hs hr₁ ε hε
 exact ⟨g,a,b.trans (aG hr),fun z _ t=> c z t⟩
def Dn (g:Pl→ ℝ) (t:ℝ) (z:Pl):ℝ:=fderiv ℝ g z (nV t)
def Pt (g:Pl→ ℝ) (z:Pl) (t:ℝ):ℝ:=-((1/π)* ∫ s in Ioi (0:ℝ),(Dn g t (z+ s• eV t)- Dn g t (z- s• eV t))* qe 0 s)
lemma eV_d (t:ℝ):HasDerivAt eV (nV t) t:=by
 rw [funext eV_eq,nV_eq];exact ((hasDerivAt_cos t).smul_const _).add ((hasDerivAt_sin t).smul_const _)
lemma br3 (g:Pl→ ℝ) (z:Pl) (t s:ℝ):br g (fun _=> 1) z t s= (2* g z- g (z+ s• eV t)- g (z- s• eV t))/s^2:=by unfold br;ring
lemma cs (t:ℝ):Continuous fun z:Pl=> (z,t):=by fun_prop
lemma cz (z:Pl):Continuous fun t:ℝ=> (z,t):=by fun_prop
lemma gb {g:Pl→ ℝ} (hg:ContDiff ℝ 2 g) (hc:HasCompactSupport g):∃ C:ℝ,∀ z t s,0< s→ |(2* g z- g (z+ s• eV t)- g (z- s• eV t))/s^2| ≤ C* bs s:=by
 obtain ⟨C,C0,h⟩:=ER hg hc
 exact ⟨_,fun z t s hs=> br3 g z t s ▸ h (fun _=> 1) 1 0 c6 bJ (by simp) (by simp) z t s hs⟩
lemma gi {g:Pl→ ℝ} (hg:ContDiff ℝ 2 g) (hc:HasCompactSupport g) (z:Pl) (t:ℝ):cK (fun s:ℝ=> (2* g z- g (z+ s• eV t)- g (z- s• eV t))/s^2) (Ioi 0):=by
 obtain ⟨C,h⟩:=gb hg hc
 have:=hg.continuous;exact bsI (Measurable.div (by fun_prop) (by fun_prop)) (h z t)
lemma HL_c {g:Pl→ ℝ} (hg:ContDiff ℝ 2 g) (hc:HasCompactSupport g):Continuous fun x:Pl × ℝ=> HalfLap g x.1 x.2:=by
 refine (ErC hg hc (X:=fun _=> 1) a7 c6 bJ (by simp) (by simp)).congr fun x=> ?_
 unfold HalfLap;simp only [← br3];rfl
lemma Dc {g:Pl→ ℝ} (hg:ContDiff ℝ 2 g):Continuous (fderiv ℝ g):=hg.continuous_fderiv (by simp)
lemma Pb {g:Pl→ ℝ} (hg:ContDiff ℝ 2 g) (hc:HasCompactSupport g) (m:ℝ):∃ D:ℝ→ ℝ,cK D (Ioi 0)∧ ∀ z:Pl,‖z‖≤ m→ ∀ t s,0< s→ |(Dn g t (z+ s• eV t)- Dn g t (z- s• eV t))* qe 0 s| ≤ D s:=by
 obtain ⟨L,hL⟩:=(hg.fderiv_right (m:=1) (by norm_num)).lipschitzWith_of_hasCompactSupport (hc.fderiv ℝ) (by simp)
 obtain ⟨r,hr⟩:=(hc.fderiv ℝ).isBounded.subset_closedBall (0:Pl)
 refine ⟨(Ioc 0 (m+r)).indicator fun _=> 2*L,((integrable_indicator_iff cn).2 (integrableOn_const (by simp))).integrableOn,fun z hz t s hs=> ?_⟩
 by_cases h:s≤ m+r
 ·rw [ag (show s∈ Ioc 0 (m+r) from ⟨hs,h⟩),qe0,mul_one_div,abs_div,aI hs,bN hs,Dn,Dn,← sub_apply]
  refine ((fderiv ℝ g (z+ s• eV t)- fderiv ℝ g (z- s• eV t)).le_opNorm (nV t)).trans ?_
  have:=hL.dist_le_mul (z+ s• eV t) (z- s• eV t)
  rw [dist_eq_norm,dist_eq_norm,show z+ s• eV t- (z- s• eV t)= (2*s)• eV t by module,ne (by positivity)] at this
  rw [n_n];linarith
 ·have z0:∀ k:Pl,‖k‖= s→ fderiv ℝ g (z+k)= 0:=fun k hk=> by
   by_contra hne;have:=hr (subset_tsupport _ hne);rw [az] at this
   have:=norm_sub_le (z+k) z;rw [add_sub_cancel_left] at this;linarith
  rw [ai (fun h'=> h h'.2),Dn,Dn,z0 _ (ne hs t),sub_eq_add_neg z,z0 _ (by rw [norm_neg,ne hs])];simp
lemma Dn_c {g:Pl→ ℝ} (hg:ContDiff ℝ 2 g) (hc:HasCompactSupport g):Continuous fun x:Pl × ℝ=> Dn g x.2 x.1:=by
 have h1:=Dc hg;have h2:=nV_c;unfold Dn;exact (h1.comp cF).clm_apply (h2.comp bt)
lemma Pm {g:Pl→ ℝ} (hg:ContDiff ℝ 2 g) (hc:HasCompactSupport g) (z:Pl) (t:ℝ):AEStronglyMeasurable (fun s:ℝ=> (Dn g t (z+ s• eV t)- Dn g t (z- s• eV t))* qe 0 s) (aE.restrict (Ioi 0)):=by
 have h1:Continuous (Dn g t):=(Dn_c hg hc).comp (cs t)
 simp only [qe0];exact (Measurable.mul (by fun_prop) (by fun_prop)).aestronglyMeasurable
lemma Pt_c {g:Pl→ ℝ} (hg:ContDiff ℝ 2 g) (hc:HasCompactSupport g):Continuous fun x:Pl × ℝ=> Pt g x.1 x.2:=by
 refine dB.2 fun x₀=> ?_
 obtain ⟨D,D1,D2⟩:=Pb hg hc (‖x₀.1‖+ 1)
 have h1:=Dn_c hg hc;have ce:=eV_c
 have hn:=((by fun_prop:Continuous fun x:Pl × ℝ=> ‖x.1‖).tendsto x₀).eventually_lt_const (lt_add_one _)
 have k:∀ s,Continuous fun x:Pl × ℝ=> (Dn g x.2 (x.1+ s• eV x.2)- Dn g x.2 (x.1- s• eV x.2))* qe 0 s:=fun s =>
  ((h1.comp (by fun_prop:Continuous fun x:Pl × ℝ=> (x.1+ s• eV x.2,x.2))).sub (h1.comp (by fun_prop:Continuous fun x:Pl × ℝ=> (x.1- s• eV x.2,x.2)))).mul_const _
 have h:=continuousAt_of_dominated (μ:=aE.restrict (Ioi (0:ℝ))) (x₀:=x₀) (bound:=D)
  (F:=fun (x:Pl × ℝ) (s:ℝ)=> (Dn g x.2 (x.1+ s• eV x.2)- Dn g x.2 (x.1- s• eV x.2))* qe 0 s)
  (dE fun x=> Pm hg hc x.1 x.2) (hn.mono fun x hx=> (bK bE).mono fun s hs=> D2 x.1 hx.le x.2 s hs) D1 (aX _ fun s=> (k s).continuousAt)
 exact (h.const_mul (1/π)).neg
lemma HL_1 {g:Pl→ ℝ} (hg:ContDiff ℝ 2 g) (hc:HasCompactSupport g) (z:Pl):ContDiff ℝ 1 (HalfLap g z)∧ deriv (HalfLap g z)= Pt g z:=by
 have k:∀ t,HasDerivAt (HalfLap g z) (Pt g z t) t:=fun t=> by
  obtain ⟨D,D1,D2⟩:=Pb hg hc ‖z‖
  have cg:=hg.continuous
  have:=(hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=aE.restrict (Ioi (0:ℝ))) (s:=univ) (x₀:=t) (bound:=D)
   (F:=fun t s=> (2* g z- g (z+ s• eV t)- g (z- s• eV t))/s^2) (F':=fun t s=> -((Dn g t (z+ s• eV t)- Dn g t (z- s• eV t))* qe 0 s))
   univ_mem (dE fun t=> (gi hg hc z t).1) (gi hg hc z t) (Pm hg hc z t).neg
   ((bK bE).mono fun s hs t _=> by rw [norm_neg];exact D2 z bJ t s hs) D1
   ((bK bE).mono fun s hs t _=> ?_)).2
  ·have h:=this.const_mul (1/π);rw [integral_neg,mul_neg] at h;exact h
  have hs:0< s:=hs
  have d1:=(eV_d t).const_smul s
  have a:∀ w,HasFDerivAt g (fderiv ℝ g w) w:=fun w=> (hg.differentiable (by simp) w).hasFDerivAt
  refine ((((a (z+ s• eV t)).comp_hasDerivAt t (d1.const_add z)).const_sub (2* g z)).sub ((a (z- s• eV t)).comp_hasDerivAt t (d1.const_sub z)) |>.div_const (s^2)).congr_deriv ?_
  rw [qe0];simp only [Dn,map_neg,map_smul,smul_eq_mul];field_simp;ring
 have e:deriv (HalfLap g z)= Pt g z:=funext fun t=> (k t).deriv
 exact ⟨contDiff_one_iff_deriv.2 ⟨fun t=> (k t).differentiableAt,e ▸ (Pt_c hg hc).comp (cz z)⟩,e⟩
lemma w1_per {g:ℝ→ ℝ} (h:∀ t,g (t+ π)= g t) (a:ℝ):∫ t in a..a+ π,g t= ∫ t in (0:ℝ)..π,g t:=by
 simpa using Function.Periodic.intervalIntegral_add_eq (f:=g) (T:=π) h a 0
lemma w1_dper {U:ℝ→ ℝ} (h:∀ t,U (t+ π)= U t) (t:ℝ):deriv U (t+ π)= deriv U t:=by
 rw [← deriv_comp_add_const];congr 1;exact funext h
lemma wp1_ext (U:ℝ→ ℝ) (hU:ContDiff ℝ 1 U) (hper:∀ t,U (t+ π)= U t) (t₀:ℝ) (h0:U t₀= 0) :
  QQ U U≤ 0:=by
 have hd:∀ t,HasDerivAt U (deriv U t) t:=fun t=> (hU.differentiable one_ne_zero t).hasDerivAt
 have hc:=hU.continuous_deriv bJ
 have hU0:=hU.continuous
 have hs:∀ t,HasDerivAt (fun t=> sin (t- t₀)) (cos (t- t₀)) t:=fun t=> by
  simpa using ((hasDerivAt_id t).sub_const t₀).sin
 have hk:∀ t,HasDerivAt (fun t=> cos (t- t₀)) (-sin (t- t₀)) t:=fun t=> by
  simpa using ((hasDerivAt_id t).sub_const t₀).cos
 set G:ℝ→ ℝ:=fun t=> U t^ 2* cos (t- t₀)/ sin (t- t₀) with hG
 have key:∀ c,U c= 0→ sin (c- t₀)= 0→ ContinuousAt G c:=by
  intro c h1 h2
  have h3:cos (c- t₀)≠ 0:=fun h=> by
   have:=bH (c- t₀);rw [h2,h] at this;norm_num at this
  have a3:=(((hU0.mul (by fun_prop:Continuous fun t=> cos (t- t₀))).tendsto c).mono_left
   (nhdsWithin_le_nhds (s:={c}ᶜ))).mul ((hd c).tendsto_slope.div (hs c).tendsto_slope h3)
  rw [continuousAt_iff_punctured_nhds]
  have e:G c= U c* cos (c- t₀)* (deriv U c/ cos (c- t₀)):=by simp [hG,h1]
  rw [e]
  refine a3.congr' (eventually_mem_nhdsWithin.mono fun t ht=> ?_)
  have:t- c≠ 0:=sub_ne_zero.2 ht
  simp only [Pi.div_apply,Pi.mul_apply,slope_def_field,h1,h2,sub_zero,hG]
  rw [div_div_div_cancel_right₀ this];ring
 have h:=intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le (a:=t₀) (b:=t₀+ π) (g:=G)
  (g':=fun t=> 2* U t* deriv U t* (cos (t- t₀)/ sin (t- t₀))- U t^ 2* (1+ (cos (t- t₀)/ sin (t- t₀))^ 2))
  (φ:=fun t=> deriv U t* deriv U t- U t* U t) (by linarith [bI]) ?_ ?_
  (Continuous.continuousOn (by fun_prop)).integrableOn_Icc ?_
 ·have e:G (t₀+ π)- G t₀= 0:=by simp [hG]
  rw [e,w1_per (fun t=> by rw [hper,w1_dper hper])] at h
  have:QQ U U= -∫ t in (0:ℝ)..π,(deriv U t* deriv U t- U t* U t):=by
   rw [← intervalIntegral.integral_neg];unfold QQ;congr 1;ext t;ring
  linarith
 ·intro t ht
  refine ContinuousAt.continuousWithinAt ?_
  rcases eq_or_lt_of_le ht.1 with rfl | h1
  ·exact key _ h0 (by simp)
  rcases eq_or_lt_of_le ht.2 with rfl | h2
  ·exact key _ (by rw [hper,h0]) (by simp)
  ·have:=(sin_pos_of_pos_of_lt_pi (sub_pos.2 h1) (by linarith)).ne'
   exact ((((hd t).pow 2).mul (hk t)).div (hs t) this).continuousAt
 ·intro t ht
  have:=(sin_pos_of_pos_of_lt_pi (sub_pos.2 ht.1) (by linarith [ht.2])).ne'
  refine ((((hd t).pow 2).mul (hk t)).div (hs t) this).hasDerivWithinAt.congr_deriv ?_
  simp only [Pi.pow_apply,Pi.mul_apply];field_simp;ring
 ·intro t _
  nlinarith [aU (deriv U t- U t* (cos (t- t₀)/ sin (t- t₀)))]
def CP (U:ℝ→ ℝ):Prop:=ContDiff ℝ 1 U∧ ∀ t,U (t+ π)= U t
lemma CP.add {U V:ℝ→ ℝ} (hU:CP U) (hV:CP V) (c:ℝ):CP (fun t=> U t+ c* V t):=
 ⟨hU.1.add (cZ.mul hV.1),fun t=> by simp only [hU.2,hV.2]⟩
lemma QQ_comm (U V:ℝ→ ℝ):QQ U V= QQ V U:=by unfold QQ;congr 1;ext t;ring
lemma QQ_add {U V W:ℝ→ ℝ} (hU:CP U) (hV:CP V) (hW:CP W) (c:ℝ) :
  QQ (fun t=> U t+ c* V t) W= QQ U W+ c* QQ V W:=by
 have a:=hU.1.continuous_deriv bJ;have b:=hV.1.continuous_deriv bJ;have d:=hW.1.continuous_deriv bJ
 have a':=hU.1.continuous;have b':=hV.1.continuous;have d':=hW.1.continuous
 unfold QQ
 rw [← bg,← cf (bo (by fun_prop) _ _)
  (bo (by fun_prop) _ _)]
 congr 1;ext t
 have:deriv (fun t=> U t+ c* V t) t= deriv U t+ c* deriv V t:=
  ((hU.1.differentiable one_ne_zero t).hasDerivAt.add ((hV.1.differentiable one_ne_zero t).hasDerivAt.const_mul c)).deriv
 rw [this];ring
lemma QQ_sq {U V:ℝ→ ℝ} (hU:CP U) (hV:CP V) (c:ℝ) :
  QQ (fun t=> U t+ c* V t) (fun t=> U t+ c* V t)= QQ U U+ 2* c* QQ U V+ c^ 2* QQ V V:=by
 rw [QQ_add hU hV (hU.add hV c),QQ_comm U,QQ_comm V,QQ_add hU hV hU,QQ_add hU hV hV,QQ_comm V U];ring
lemma w1_lor {S U:ℝ→ ℝ} (hS:CP S) (hU:CP U) (hp:∀ t,0< S t) (h:QQ U S= 0) (t:ℝ) :
  U t^ 2* QQ S S≤ S t^ 2* -QQ U U:=by
 have h1:=wp1_ext _ (hU.add hS (-(U t/ S t))).1 (hU.add hS _).2 t (by have:=(hp t).ne';field_simp;ring)
 rw [QQ_sq hU hS,h] at h1
 have h2:=aw h1 (aU (S t))
 have:S t^ 2* (QQ U U+ 2* -(U t/ S t)* 0+ (-(U t/ S t))^ 2* QQ S S)= S t^ 2* QQ U U+ U t^ 2* QQ S S:=by
  have:=(hp t).ne';field_simp;ring
 linarith
lemma P_eq {w:ℝ→ ℝ} (hp:∀ t,w (t+ π)= w t) (t:ℝ):P w t= ∫ s in (t- π)..t,sin (t- s)* w s:=by
 have h:=w1_per (g:=fun s=> |sin (t- s)| * w s) (fun s=> by
  rw [hp,show t- (s+ π)= t- s- π by ring,sin_sub_pi,dC]) (t- π)
 rw [sub_add_cancel] at h;unfold P;rw [← h]
 refine intervalIntegral.integral_congr fun s hs=> ?_
 rw [uIcc_of_le (by linarith [bI])] at hs
 simp only [bm (sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.2 hs.2) (by linarith [hs.1]))]
lemma P_der {w:ℝ→ ℝ} (hc:Continuous w) (hp:∀ t,w (t+ π)= w t) :
  ∃ p:ℝ→ ℝ,(∀ t,HasDerivAt (P w) (p t) t)∧ ∀ t,HasDerivAt p (2* w t- P w t) t:=by
 have ha:Continuous fun s=> cos s* w s:=by fun_prop
 have hb:Continuous fun s=> sin s* w s:=by fun_prop
 have I:∀ {g:ℝ→ ℝ},Continuous g→ ∀ t,HasDerivAt (fun t=> ∫ s in (t- π)..t,g s) (g t- g (t- π)) t:=by
  intro g hg t
  have h1:=fun x=> (hg.integral_hasStrictDerivAt 0 x).hasDerivAt
  have h2:=(h1 t).sub ((h1 (t- π)).comp t ((hasDerivAt_id t).sub_const π))
  rw [bW] at h2
  refine h2.congr_of_eventuallyEq (.of_forall fun x=> ?_)
  exact (intervalIntegral.integral_interval_sub_left (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)).symm
 have hw:∀ t,w (t- π)= w t:=fun t=> by rw [← hp,sub_add_cancel]
 have e:P w= fun t=> sin t* (∫ s in (t- π)..t,cos s* w s)- cos t* ∫ s in (t- π)..t,sin s* w s:=by
  ext t
  rw [P_eq hp,← bg,← bg,← c9
   (bo (by fun_prop) _ _) (bo (by fun_prop) _ _)]
  congr 1;ext s;rw [sin_sub];ring
 refine ⟨fun t=> cos t* (∫ s in (t- π)..t,cos s* w s)+ sin t* ∫ s in (t- π)..t,sin s* w s,fun t=> ?_,fun t=> ?_⟩
 ·rw [e]
  refine (((hasDerivAt_sin t).mul (I ha t)).sub ((hasDerivAt_cos t).mul (I hb t))).congr_deriv ?_
  simp only [cos_sub_pi,sin_sub_pi,hw];ring
 ·refine (((hasDerivAt_cos t).mul (I ha t)).add ((hasDerivAt_sin t).mul (I hb t))).congr_deriv ?_
  simp only [e,cos_sub_pi,sin_sub_pi,hw];linear_combination (2* w t)* bH t
lemma P_CP {w:ℝ→ ℝ} (hc:Continuous w) (hp:∀ t,w (t+ π)= w t):CP (P w):=by
 obtain ⟨p,h1,h2⟩:=P_der hc hp
 refine ⟨contDiff_one_iff_deriv.2 ⟨fun t=> (h1 t).differentiableAt,?_⟩,fun t=> ?_⟩
 ·rw [show deriv (P w)= p from funext fun t=> (h1 t).deriv]
  exact dB.2 fun t=> (h2 t).continuousAt
 ·unfold P;congr 1;ext s;rw [show t+ π- s= t- s+ π by ring,sin_add_pi,dC]
lemma QQ_P {w U:ℝ→ ℝ} (hc:Continuous w) (hp:∀ t,w (t+ π)= w t) (hU:CP U) :
  QQ (P w) U= 2* ∫ t in (0:ℝ)..π,w t* U t:=by
 obtain ⟨p,h1,h2⟩:=P_der hc hp
 have hP:=P_CP hc hp
 have hpc:Continuous p:=dB.2 fun t=> (h2 t).continuousAt
 have hdc:=hU.1.continuous_deriv bJ
 have c1:=hU.1.continuous;have c2:=hP.1.continuous
 have dP:deriv (P w)= p:=funext fun t=> (h1 t).deriv
 have pp:p π= p 0:=by have:=w1_dper hP.2 0;rwa [dP,zero_add] at this
 have up:U π= U 0:=by simpa using hU.2 0
 have i:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=π)
  (fun t _=> (h2 t).mul (hU.1.differentiable one_ne_zero t).hasDerivAt) (bo (by fun_prop) _ _)
 simp only [Pi.mul_apply,pp,up,sub_self] at i
 unfold QQ
 rw [dP,← bg,← sub_eq_zero,← c9
  (bo (by fun_prop) _ _) (bo (by fun_prop) _ _),← neg_eq_zero,
  ← intervalIntegral.integral_neg,← i]
 congr 1;ext t;ring
lemma P_pos {w:ℝ→ ℝ} (hc:Continuous w) (hp:∀ t,w (t+ π)= w t) (h:∀ t,0< w t) (t:ℝ):0< P w t:=by
 rw [P_eq hp]
 exact intervalIntegral.intervalIntegral_pos_of_pos_on (bo (by fun_prop) _ _)
  (fun s hs=> mul_pos (sin_pos_of_pos_of_lt_pi (sub_pos.2 hs.2) (by linarith [hs.1])) (h s)) (by linarith [bI])
lemma P_int {w:ℝ→ ℝ} (hc:Continuous w) (hp:∀ t,w (t+ π)= w t):∫ t in (0:ℝ)..π,P w t= 2* ∫ t in (0:ℝ)..π,w t:=by
 have:=QQ_P hc hp (U:=fun _=> 1) ⟨cZ,fun _=> rfl⟩
 simpa [QQ] using this
lemma A_eq (f:ℝ→ ℝ→ ℝ) (z:Pl) (t:ℝ):A f z t= f (z 1* cos t- z 0* sin t) t:=by
 unfold A nV;congr 1;simp [PiLp.inner_apply,Fin.sum_univ_two];ring
lemma LL.Ac {f:ℝ→ ℝ→ ℝ} (hf:LL f) (z:Pl):Continuous (A f z):=by
 rw [funext (A_eq f z)]
 exact hf.cont.comp (f:=fun t:ℝ=> (z 1* cos t- z 0* sin t,t)) (by fun_prop)
lemma LL.Ap {f:ℝ→ ℝ→ ℝ} (hf:LL f) (z:Pl) (t:ℝ):A f z (t+ π)= A f z t:=by
 rw [A_eq,A_eq,← hf.even _ t,cos_add_pi,sin_add_pi];congr 1;ring
lemma BB_pos {f:ℝ→ ℝ→ ℝ} (hf:LL f) (z:Pl):0< BB (A f z) (A f z):=by
 have h:=(P_CP (hf.Ac z) (hf.Ap z)).1.continuous
 exact intervalIntegral.intervalIntegral_pos_of_pos_on (((hf.Ac z).mul h).intervalIntegrable _ _)
  (fun t _=> mul_pos (hf.pos _ _) (P_pos (hf.Ac z) (hf.Ap z) (fun _=> hf.pos _ _) t)) bI
lemma w1_two {f:ℝ→ ℝ→ ℝ} (hf:LL1 f) (z h:Pl):∃ S D:ℝ→ ℝ,CP S∧ CP D∧ (∀ t,0< S t) ∧
  (∀ t,D t= P (A f (z+ h)) t- P (A f z) t)∧ (∀ t,S t= P (A f z) t+ P (A f (z+ h)) t) ∧
  QQ S S= 8+ 4* del f h z∧ QQ D D= -(4* del f h z)∧ QQ D S= 0∧ 0< 8+ 4* del f h z∧ 0≤ del f h z ∧
  ∀ U,CP U→ QQ D U= 2* ∫ t in (0:ℝ)..π,(A f (z+ h) t- A f z t)* U t ∧
   QQ S U= 2* ∫ t in (0:ℝ)..π,(A f z t+ A f (z+ h) t)* U t:=by
 have ha:=hf.Ac z;have hb:=hf.Ac (z+ h)
 have Ca:=P_CP ha (hf.Ap z);have Cb:=P_CP hb (hf.Ap (z+ h))
 have q1:∀ x y,QQ (P (A f x)) (P (A f y))= 2* BB (A f x) (A f y):=fun x y =>
  QQ_P (hf.Ac x) (hf.Ap x) (P_CP (hf.Ac y) (hf.Ap y))
 have qa:=q1 z z;have qb:=q1 (z+ h) (z+ h);have qab:=q1 z (z+ h)
 rw [hf.unit] at qa qb
 have hdel:BB (A f z) (A f (z+ h))= 1+ del f h z:=by unfold del;ring
 rw [hdel] at qab
 have hS:=Ca.add Cb 1;have hD:=Cb.add Ca (-1)
 have hSp:∀ t,0< P (A f z) t+ 1* P (A f (z+ h)) t:=fun t=> by
  rw [dh]
  exact add_pos (P_pos ha (hf.Ap _) (fun _=> hf.pos _ _) t) (P_pos hb (hf.Ap _) (fun _=> hf.pos _ _) t)
 have hBp:0< 1+ del f h z:=by
  rw [← hdel]
  exact intervalIntegral.intervalIntegral_pos_of_pos_on ((ha.mul Cb.1.continuous).intervalIntegrable _ _)
   (fun t _=> mul_pos (hf.pos _ _) (P_pos hb (hf.Ap _) (fun _=> hf.pos _ _) t)) bI
 have qS:=QQ_sq Ca Cb 1;have qD:=QQ_sq Cb Ca (-1)
 have qDS:=QQ_add Cb Ca hS (-1)
 rw [QQ_comm _ (P (A f z)),qa,qb,qab] at qD
 rw [qa,qb,qab] at qS
 rw [QQ_comm (P (A f (z+ h))),QQ_comm (P (A f z)),QQ_add Ca Cb Cb,QQ_add Ca Cb Ca,QQ_comm (P (A f (z+ h))) (P (A f z)),qa,qb,qab] at qDS
 have qDS:QQ (fun t=> P (A f (z+ h)) t+ -1* P (A f z) t) (fun t=> P (A f z) t+ 1* P (A f (z+ h)) t)= 0:=by
  rw [qDS];ring
 have hd:0≤ del f h z:=by
  have:=w1_lor hS hD hSp qDS 0
  rw [qS,qD] at this
  by_contra hn
  nlinarith [aU (P (A f (z+ h)) 0+ -1* P (A f z) 0),sq_pos_of_pos (hSp 0),
   mul_pos (sq_pos_of_pos (hSp 0)) (neg_pos.2 (not_le.1 hn))]
 refine ⟨_,_,hS,hD,hSp,fun t=> by ring,fun t=> by ring,by rw [qS];ring,by rw [qD];ring,qDS,by linarith,hd,fun U hU=> ⟨?_,?_⟩⟩
 all_goals
  have hc:=hU.1.continuous
  rw [QQ_add ‹_› ‹_› hU,QQ_P ‹_› (hf.Ap _) hU,QQ_P ‹_› (hf.Ap _) hU,← aL,bS _ (2:ℝ),aL,← mul_add,
   ← bg,← cf
   (bo (by fun_prop) _ _) (bo (by fun_prop) _ _)]
  congr 2;ext t;ring
lemma w1_both {f:ℝ→ ℝ→ ℝ} (hf:LL1 f) (z h:Pl) (U:ℝ→ ℝ) (hU:ContDiff ℝ 1 U)
  (hper:∀ t,U (t+ π)= U t) :
  let a:=A f z;let b:=A f (z+ h)
  let T:=∫ t in (0:ℝ)..π,(a t+ b t)* U t
  0≤ 4* T^ 2/ (8+ 4* del f h z)- QQ U U∧ (∫ t in (0:ℝ)..π,(b t- a t)* U t)^ 2 ≤
   del f h z* (4* T^ 2/ (8+ 4* del f h z)- QQ U U):=by
 intro a b T
 obtain ⟨S,D,hS,hD,hp,-,-,qS,qD,qDS,h8,hd,hq⟩:=w1_two hf z h
 have hU:CP U:=⟨hU,hper⟩
 obtain ⟨q1,q2⟩:=hq U hU
 change QQ S U= 2* T at q2
 set X:=∫ t in (0:ℝ)..π,(b t- a t)* U t
 change QQ D U= 2* X at q1
 set d:=del f h z
 set k:=-(2* T/ (8+ 4* d)) with hk
 have hY:=hU.add hS k
 have y1:QQ (fun t=> U t+ k* S t) S= 0:=by rw [QQ_add hU hS hS,QQ_comm U,q2,qS,hk];field_simp;ring
 have y2:QQ (fun t=> U t+ k* S t) D= 2* X:=by rw [QQ_add hU hS hD,QQ_comm U,QQ_comm S,q1,qDS];ring
 have y3:QQ (fun t=> U t+ k* S t) (fun t=> U t+ k* S t)= -(4* T^ 2/ (8+ 4* d)- QQ U U):=by
  rw [QQ_sq hU hS,QQ_comm U S,q2,qS,hk];field_simp;ring
 have neg:∀ {V},CP V→ QQ V S= 0→ QQ V V≤ 0:=fun {V} hV h=> by
  have h1:=w1_lor hS hV hp h 0
  rw [qS] at h1
  exact neg_nonneg.1 (nonneg_of_mul_nonneg_right ((aV (aU _) h8.le).trans h1) (sq_pos_of_pos (hp 0)))
 have n1:=neg hY y1
 rw [y3] at n1
 refine ⟨by linarith,?_⟩
 have:=discrim_le_zero (a:=4* T^ 2/ (8+ 4* d)- QQ U U) (b:=-(4* X)) (c:=4* d) fun x=> by
  have:=neg (hD.add hY x) (by rw [QQ_add hD hY hS,qDS,y1];ring)
  rw [QQ_sq hD hY,QQ_comm D fun t=> U t+ k* S t,y2,y3,qD] at this
  linarith
 rw [discrim] at this;linarith
lemma wp1_pointwise {f:ℝ→ ℝ→ ℝ} (hf:LL1 f) (z h:Pl) (U:ℝ→ ℝ) (hU:ContDiff ℝ 1 U)
  (hper:∀ t,U (t+ π)= U t) :
  let a:=A f z;let b:=A f (z+ h)
  let T:=∫ t in (0:ℝ)..π,(a t+ b t)* U t
  (∫ t in (0:ℝ)..π,(b t- a t)* U t)^ 2 ≤
   del f h z* (4* T^ 2/ (8+ 4* del f h z)- QQ U U):=(w1_both hf z h U hU hper).2
lemma wp1_mass {f:ℝ→ ℝ→ ℝ} (hf:LL1 f) (z h:Pl) :
  0≤ del f h z∧ (M f (z+ h)- M f z)^ 2* (2+ del f h z)≤ del f h z* (M f z+ M f (z+ h))^ 2:=by
 obtain ⟨S,D,hS,hD,hp,eD,eS,qS,qD,qDS,h8,hd,-⟩:=w1_two hf z h
 refine ⟨hd,?_⟩
 set d:=del f h z
 have c1:=(P_CP (hf.Ac z) (hf.Ap z)).1.continuous;have c2:=(P_CP (hf.Ac (z+ h)) (hf.Ap (z+ h))).1.continuous
 have iS:∫ t in (0:ℝ)..π,S t= 2* (M f z+ M f (z+ h)):=by
  rw [funext eS,cf (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _),P_int (hf.Ac _) (hf.Ap _),
   P_int (hf.Ac _) (hf.Ap _)];unfold M;ring
 have iD:∫ t in (0:ℝ)..π,D t= 2* (M f (z+ h)- M f z):=by
  rw [funext eD,c9 (c2.intervalIntegrable _ _) (c1.intervalIntegrable _ _),P_int (hf.Ac _) (hf.Ap _),
   P_int (hf.Ac _) (hf.Ap _)];unfold M;ring
 have h2:0< 2+ d:=by linarith
 have e:√(d/ (2+ d))^ 2= d/ (2+ d):=sq_sqrt (div_nonneg hd h2.le)
 have k:∀ t,|D t| ≤ √(d/ (2+ d))* S t:=fun t=> by
  refine abs_le_of_sq_le_sq ?_ (aV (dz _) (hp t).le)
  have:=w1_lor hS hD hp qDS t
  rw [qS,qD] at this
  rw [cO,e,db,cx h2];linarith
 have j:=(intervalIntegral.abs_integral_le_integral_abs bI.le).trans (dG bI.le
  (hD.1.continuous.abs.intervalIntegrable (μ:=aE) 0 π) ((hS.1.continuous.const_mul _).intervalIntegrable _ _) fun t _=> k t)
 rw [bg,iS,iD] at j
 have j:=bY (al _) j 2
 rw [sq_abs,cO,cO,e,db,cx h2] at j
 linarith
lemma wp1_rigid {f:ℝ→ ℝ→ ℝ} (hf:LL1 f) (z h:Pl) (h0:del f h z= 0) :
  ∀ t,A f z t= A f (z+ h) t:=by
 obtain ⟨S,D,hS,hD,hp,eD,eS,qS,qD,qDS,h8,hd,-⟩:=w1_two hf z h
 have e:P (A f (z+ h))= P (A f z):=funext fun t=> by
  have:=w1_lor hS hD hp qDS t
  rw [qS,qD,h0,eD] at this
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (aU _)))
 obtain ⟨p,h1,h2⟩:=P_der (hf.Ac z) (hf.Ap z)
 obtain ⟨q,h3,h4⟩:=P_der (hf.Ac (z+ h)) (hf.Ap (z+ h))
 rw [e] at h3 h4
 obtain rfl:p= q:=funext fun t=> (h1 t).unique (h3 t)
 intro t
 have:=(h2 t).unique (h4 t)
 linarith
lemma BB_le {f:ℝ→ ℝ→ ℝ} (hf:LL f) (x y:Pl):BB (A f x) (A f y)≤ M f x* M f y:=by
 have ha:=hf.Ac x;have hb:=hf.Ac y
 have h:∀ t,P (A f y) t≤ M f y:=fun t=> dG bI.le
  (bo (by fun_prop) _ _) (hb.intervalIntegrable _ _) fun s _ =>
   bv (hf.pos _ _).le (abs_sin_le_one _)
 unfold BB;rw [M,← intervalIntegral.integral_mul_const]
 exact dG bI.le ((ha.mul (P_CP hb (hf.Ap y)).1.continuous).intervalIntegrable _ _)
  ((ha.mul_const _).intervalIntegrable _ _) fun t _=> aw (h t) (hf.pos _ _).le
lemma wp8_reg {f:ℝ→ ℝ→ ℝ} (hf:LL1 f) (z k:Pl) (c:ℝ→ ℝ) (hc:ContDiff ℝ 1 c) (hper:∀ t,c (t+ π)= c t)
  {Λ:ℝ} (h0:∀ t,|c t| ≤ Λ) (h1:∀ t,|deriv c t| ≤ Λ) :
  (∫ t in (0:ℝ)..π,c t* (A f (z+ k) t- A f z t))^ 2* (2+ del f k z)
   ≤ 6* Λ^ 2* del f k z* (M f z+ M f (z+ k))^ 2:=by
 have h:=wp1_pointwise hf z k c hc hper
 have hd:=(wp1_mass hf z k).1
 have b1:=BB_le hf.toLL z z;have b2:=BB_le hf.toLL (z+ k) (z+ k);have b3:=BB_le hf.toLL z (z+ k)
 rw [hf.unit] at b1 b2
 have hdel:BB (A f z) (A f (z+ k))= 1+ del f k z:=by unfold del;ring
 rw [hdel] at b3
 have ha:=hf.Ac z;have hb:=hf.Ac (z+ k);have hc0:=hc.continuous;have hc1:=hc.continuous_deriv bJ
 have hL:0≤ Λ:=(al _).trans (h0 0)
 simp only at h
 simp_rw [bS (c _)]
 set d:=del f k z
 set T:=∫ t in (0:ℝ)..π,(A f z t+ A f (z+ k) t)* c t with hT
 set m:=M f z+ M f (z+ k) with hm
 have t1:|T| ≤ Λ* m:=by
  refine (intervalIntegral.abs_integral_le_integral_abs bI.le).trans ?_
  rw [hm,M,M,← cf (ha.intervalIntegrable _ _) (hb.intervalIntegrable _ _),← bg]
  refine dG bI.le (bo (by fun_prop) _ _)
   (bo (by fun_prop) _ _) fun t _=> ?_
  have:0< A f z t+ A f (z+ k) t:=add_pos (hf.pos _ _) (hf.pos _ _)
  rw [bc,aI this,bS]
  exact aC (h0 t) this.le
 have t2:T^ 2≤ Λ^ 2* m^ 2:=by rw [← cO,← sq_abs T];exact bY (al _) t1 2
 have t3:-QQ c c≤ π* Λ^ 2:=by
  unfold QQ;rw [← intervalIntegral.integral_neg]
  refine (dG (g:=fun _=> Λ^ 2) bI.le (bo (by fun_prop) _ _)
   (a7.intervalIntegrable _ _) fun t _=> ?_).trans (by simp)
  nlinarith [sq_le_sq' (b9.1 (h1 t)).1 (b9.1 (h1 t)).2,aU (c t)]
 have t4:4+ 2* d≤ m^ 2:=by nlinarith
 have e:4* T^ 2/ (8+ 4* d)* (2+ d)= T^ 2:=by field_simp;ring
 have h5:(4* T^ 2/ (8+ 4* d)- QQ c c)* (2+ d)≤ 6* Λ^ 2* m^ 2:=by
  have t5:-QQ c c* (2+ d)≤ π* Λ^ 2* (2+ d):=aC t3 (by linarith)
  have t6:π* Λ^ 2* (2+ d)≤ 4* Λ^ 2* m^ 2:=by
   have:=aw t4 (aU Λ)
   nlinarith [pi_le_four,aV (aU Λ) (by linarith:0≤ 2+ d),aV (sub_nonneg.2 pi_le_four) (aV (aU Λ) (by linarith:0≤ 2+ d))]
  rw [sub_mul,e];nlinarith [aV (aU Λ) (aU m)]
 calc
  _≤ d* (4* T^ 2/ (8+ 4* d)- QQ c c)* (2+ d):=aC h (by linarith)
  _= d* ((4* T^ 2/ (8+ 4* d)- QQ c c)* (2+ d)):=by ring
  _≤ d* (6* Λ^ 2* m^ 2):=aw h5 hd
  _= _:=by ring
lemma wp1_link {f:ℝ→ ℝ→ ℝ} (hf:LL f) (z:Pl) :
  2* π* transform f (z 0) (z 1)= BB (A f z) (A f z):=by
 have ha:=hf.Ac z;have hp:=hf.Ap z
 unfold transform
 rw [← aL,mul_one_div_cancel (by positivity),dh]
 simp_rw [← A_eq f z]
 set a:=A f z
 set K:ℝ→ ℝ:=fun θ=> ∫ φ in (0:ℝ)..θ,sin (θ- φ)* a φ with hK
 have hKc:Continuous K:=by
  have:Continuous fun q:ℝ × ℝ=> sin (q.1- q.2)* a q.2:=by fun_prop
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous this continuous_id
 have i:∀ g:ℝ→ ℝ,Continuous g→ ∀ x y,IntervalIntegrable g aE x y:=fun g h x y=> h.intervalIntegrable x y
 have e1:∀ θ,(∫ φ in (0:ℝ)..θ,sin (θ- φ)* a φ* a θ)= K θ* a θ:=fun θ=> intervalIntegral.integral_mul_const _ _
 simp_rw [e1]
 have e2:∀ θ,K (θ+ π)= K θ- ∫ φ in (0:ℝ)..π,sin (θ- φ)* a φ:=fun θ=> by
  have h1:=intervalIntegral.integral_comp_add_right (a:=0) (b:=θ) (fun φ=> sin (θ+ π- φ)* a φ) π
  have h2:=dq (i (fun φ=> sin (θ+ π- φ)* a φ) (by fun_prop) 0 π) (i _ (by fun_prop) π (θ+ π))
  rw [zero_add] at h1
  simp only [hK]
  rw [← h2,← h1,add_comm,sub_eq_add_neg,← intervalIntegral.integral_neg]
  congr 1<;>congr 1<;>ext φ
  ·rw [hp,add_sub_add_right_eq_sub]
  ·rw [show θ+ π- φ= θ- φ+ π by ring,sin_add_pi];ring
 have h1:=intervalIntegral.integral_comp_add_right (a:=0) (b:=π) (fun θ=> K θ* a θ) π
 rw [zero_add,← two_mul] at h1
 rw [← dq (i _ (by fun_prop) 0 π) (i _ (by fun_prop) π (2* π)),← h1,
  ← cf (i _ (by fun_prop) _ _) (i _ (by fun_prop) _ _)]
 refine intervalIntegral.integral_congr fun θ hθ=> ?_
 rw [uIcc_of_le bI.le] at hθ
 simp only [hp,e2]
 have h3:=dq (i (fun φ=> |sin (θ- φ)| * a φ) (by fun_prop) 0 θ) (i _ (by fun_prop) θ π)
 have h4:=dq (i (fun φ=> sin (θ- φ)* a φ) (by fun_prop) 0 θ) (i _ (by fun_prop) θ π)
 have h5:(∫ φ in (0:ℝ)..θ,|sin (θ- φ)| * a φ)= K θ:=intervalIntegral.integral_congr fun φ h=> by
  rw [uIcc_of_le hθ.1] at h
  simp only [bm (sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.2 h.2) (by linarith [h.1,hθ.2]))]
 have h6:(∫ φ in θ..π,|sin (θ- φ)| * a φ)= -∫ φ in θ..π,sin (θ- φ)* a φ:=by
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun φ h=> ?_
  rw [uIcc_of_le hθ.2] at h
  simp only [abs_of_nonpos (sin_nonpos_of_nonpos_of_neg_pi_le (sub_nonpos.2 h.1) (by linarith [h.2,hθ.1])),neg_mul]
 unfold P;rw [← h3,← h4,h5,h6];simp only [hK];ring
def Rt (t:ℝ) (p:ℝ × ℝ):Pl:=p.1• nV t+ p.2• eV t
lemma Rt_mp (t:ℝ):MeasurePreserving (Rt t) (aE.prod aE) aE:=by
 let S:Pl →ₗᵢ[ℝ] Pl:=
  ⟨((EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 2)).smulRight (nV t)+ (EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).smulRight (eV t):Pl →L[ℝ] Pl),fun z=> by
    simp only [EuclideanSpace.norm_eq,Fin.sum_univ_two,aP,sq_abs]
    congr 1;simp [nV,eV];nlinarith [bH t]⟩
 have h:=(S.toLinearIsometryEquiv rfl).measurePreserving.comp ((PiLp.volume_preserving_toLp (Fin 2)).comp ((volume_preserving_finTwoArrow ℝ).symm))
 have e:Rt t= (S.toLinearIsometryEquiv rfl)∘ (WithLp.toLp 2)∘ (MeasurableEquiv.finTwoArrow (α:=ℝ)).symm:=by funext p;simp [Rt,S]
 rw [e];exact h
lemma Rt_e (t y x s:ℝ):Rt t (y,x)+ s• eV t= Rt t (y,x+s):=by simp only [Rt];module
lemma Rt_e' (t y x s:ℝ):Rt t (y,x)- s• eV t= Rt t (y,x-s):=by simp only [Rt];module
lemma hcs {E F:Type*} [Zero E] [Zero F] {w:Pl→ E} {w':Pl→ F} (h:HasCompactSupport w) (h0:∀ z,w z= 0→ w' z= 0):HasCompactSupport w':=
 h.mono fun z hz hw=> hz (h0 z hw)
lemma eV_p (t:ℝ):eV (t+π)= -eV t:=by ext i;fin_cases i<;>simp [eV]
lemma HLp (g:Pl→ ℝ) (z:Pl) (t:ℝ):HalfLap g z (t+π)= HalfLap g z t:=by
 unfold HalfLap;rw [eV_p];congr 2;ext s;rw [smul_neg,sub_neg_eq_add,← sub_eq_add_neg];ring
lemma ang (L:Pl →L[ℝ] ℝ):∫ t in Ioc 0 π,(L (nV t))^2= ∫ t in Ioc 0 π,(L (eV t))^2:=by
 have p:Function.Periodic (fun t=> (L (eV t))^2) π:=fun t=> by simp only [eV_p,map_neg,neg_sq]
 have e:∀ t,nV t= eV (t+π/2):=fun t=> by ext i;fin_cases i<;>simp [eV,nV,Real.cos_add_pi_div_two,Real.sin_add_pi_div_two]
 have h:=p.intervalIntegral_add_eq (π/2) 0
 simp only [← aS bI.le,e]
 rw [intervalIntegral.integral_comp_add_right (fun t=> (L (eV t))^2),zero_add,add_comm π,h,zero_add]
lemma ln {g:Pl→ ℝ} (hg:ContDiff ℝ 2 g) (hc:HasCompactSupport g) (t y:ℝ) (v:Pl):ContDiff ℝ 1 (fun x=> fderiv ℝ g (Rt t (y,x)) v)∧ HasCompactSupport fun x=> fderiv ℝ g (Rt t (y,x)) v:=by
 refine ⟨((hg.fderiv_right (by norm_num)).clm_apply cZ).comp (by simp only [Rt];exact cZ.add (contDiff_id.smul cZ):ContDiff ℝ 1 fun x:ℝ=> Rt t (y,x)),?_⟩
 exact (hcs (hc.fderiv ℝ) fun z h=> by rw [h];rfl:HasCompactSupport fun z=> fderiv ℝ g z v).comp_isClosedEmbedding (Isometry.isClosedEmbedding (Isometry.of_dist_eq fun a b=> by
  rw [dist_eq_norm,Real.dist_eq,show Rt t (y,a)- Rt t (y,b)= (a-b)• eV t by simp only [Rt];module,bR,n_e,bW,aP]))
lemma iso {g:Pl→ ℝ} (hg:ContDiff ℝ 2 g) (hc:HasCompactSupport g) {H:Pl→ ℝ} (cH:Continuous H) (t:ℝ) (v:Pl) (h:∀ y x,H (Rt t (y,x)) ^2= (1/π)^2* HH 0 (fun x=> fderiv ℝ g (Rt t (y,x)) v) x ^2) :
  aN (fun z=> H z ^2)∧ ∫ z,H z ^2= ∫ z,(fderiv ℝ g z v)^2:=by
 have cb:Continuous fun z=> fderiv ℝ g z v:=(Dc hg).clm_apply a7
 have ib:aN fun z=> (fderiv ℝ g z v)^2:=(cb.pow 2).integrable_of_hasCompactSupport (hcs (hc.fderiv ℝ) fun z h=> by simp [h])
 have mp:=Rt_mp t
 have cR:Continuous (Rt t):=by unfold Rt;fun_prop
 have b:=fun y=> B1 (ln hg hc t y v).1 (ln hg hc t y v).2
 have j:∀ y,∫ x,H (Rt t (y,x)) ^2= ∫ x,(fderiv ℝ g (Rt t (y,x)) v)^2:=fun y=> by
  simp only [h];rw [aO];refine (congrArg _ (b y).2).trans ?_
  rw [← aL,← cO,one_div_mul_cancel bI.ne',one_pow,dh]
 have ib':aN (fun p=> (fderiv ℝ g (Rt t p) v)^2) (aE.prod aE):=mp.integrable_comp_of_integrable ib
 have ia':aN (fun p=> H (Rt t p) ^2) (aE.prod aE):=by
  refine (integrable_prod_iff (by fun_prop:Continuous _).aestronglyMeasurable).2 ⟨aX _ fun y=> by simp only [h];exact (b y).1.const_mul _,?_⟩
  simp only [aY (aU _),j];exact ib'.integral_prod_left
 have im:∀ c:Pl→ ℝ,Continuous c→ ∫ z,c z= ∫ p,c (Rt t p) ∂(aE.prod aE):=fun c hc=> by
  rw [← mp.map_eq];exact integral_map cR.aemeasurable hc.aestronglyMeasurable
 refine ⟨?_,?_⟩
 ·rw [← mp.map_eq];exact (integrable_map_measure (cH.pow 2).aestronglyMeasurable cR.aemeasurable).2 ia'
 ·rw [im (fun z=> H z ^2) (cH.pow 2),im (fun z=> (fderiv ℝ g z v)^2) (cb.pow 2),integral_prod _ ia',integral_prod _ ib'];simp only [j]
lemma HL2 {g:Pl→ ℝ} (hg:ContDiff ℝ 2 g) (hc:HasCompactSupport g) (t:ℝ):aN (fun z=> HalfLap g z t ^2)∧ ∫ z,HalfLap g z t ^2= ∫ z,(fderiv ℝ g z (eV t))^2:=by
 refine iso hg hc (H:=fun z=> HalfLap g z t) ((HL_c hg hc).comp (cs t)) t (eV t) fun y x=> ?_
 obtain ⟨c,-,h2,-⟩:=etaC hg hc
 obtain ⟨C,h3⟩:=gb hg hc
 have hR:∀ x,HasDerivAt (fun x:ℝ=> Rt t (y,x)) (eV t) x:=fun x=> by
  simp only [Rt];simpa using ((hasDerivAt_id x).smul_const (eV t)).const_add (y• nV t)
 have d:∀ x,HasDerivAt (fun x=> g (Rt t (y,x))) (fderiv ℝ g (Rt t (y,x)) (eV t)) x:=fun x=> ((hg.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt x (hR x)
 obtain ⟨a1,a2⟩:=ln hg hc t y (eV t);obtain ⟨L,hL⟩:=lipC a1 a2
 have k:=ibp d (x:=x) (fun s=> by simpa [Rt_e,Rt_e',bR,n_e] using h2 (Rt t (y,x)) (s• eV t)) (fun s hs=> by simpa only [Rt_e,Rt_e'] using h3 (Rt t (y,x)) t s hs)
  (HH_i a1.continuous (a1.continuous.integrable_of_hasCompactSupport a2) hL 0 x)
 unfold HalfLap;simp only [Rt_e,Rt_e'];rw [k];ring
lemma Pt2 {g:Pl→ ℝ} (hg:ContDiff ℝ 2 g) (hc:HasCompactSupport g) (t:ℝ):aN (fun z=> Pt g z t ^2)∧ ∫ z,Pt g z t ^2= ∫ z,(fderiv ℝ g z (nV t))^2:=
 iso hg hc (H:=fun z=> Pt g z t) ((Pt_c hg hc).comp (cs t)) t (nV t) fun y x=> by unfold Pt HH;simp only [Rt_e,Rt_e'];rw [neg_sq,cO];rfl
lemma P2 {g:Pl→ ℝ} (hg:ContDiff ℝ 2 g) (hc:HasCompactSupport g) {H:Pl→ ℝ→ ℝ} (cH:Continuous fun x:Pl × ℝ=> H x.1 x.2) {v:ℝ→ Pl} (cv:Continuous v) (nv:∀ t,‖v t‖= 1)
  (h:∀ t,aN (fun z=> H z t ^2)∧ ∫ z,H z t ^2= ∫ z,(fderiv ℝ g z (v t))^2) :
  aN (fun z=> ∫ t in Ioc 0 π,H z t ^2)∧ aN (fun z=> ∫ t in Ioc 0 π,(fderiv ℝ g z (v t))^2) ∧
   ∫ z,∫ t in Ioc 0 π,H z t ^2= ∫ z,∫ t in Ioc 0 π,(fderiv ℝ g z (v t))^2:=by
 have cD:=Dc hg
 have i:aN fun z=> ‖fderiv ℝ g z‖^2:=(cD.norm.pow 2).integrable_of_hasCompactSupport (hcs (hc.fderiv ℝ) fun z h=> by simp [h])
 have ib:aN (bF fun z t=> (fderiv ℝ g z (v t))^2) (aE.prod (aE.restrict (Ioc 0 π))):=by
  refine (i.mul_prod (dI (1:ℝ))).mono' (((cD.comp cF).clm_apply (cv.comp bt)).pow 2).aestronglyMeasurable (aX _ fun x=> ?_)
  have:=(fderiv ℝ g x.1).le_opNorm (v x.2);rw [nv,bW] at this
  rw [bF,aY (aU _),bW,← sq_abs];exact bY (al _) this 2
 have ia:aN (bF fun z t=> H z t ^2) (aE.prod (aE.restrict (Ioc 0 π))):=by
  refine (integrable_prod_iff' (cH.pow 2).aestronglyMeasurable).2 ⟨aX _ fun t=> (h t).1,?_⟩
  exact ib.integral_prod_right.congr (aX _ fun t=> (h t).2.symm.trans (integral_congr_ae (aX _ fun z=> (aY (aU (H z t))).symm)))
 refine ⟨ia.integral_prod_left,ib.integral_prod_left,?_⟩
 rw [integral_integral_swap ia,integral_integral_swap ib];simp only [(h _).2]
lemma QQ0 {g:Pl→ ℝ} (hg:ContDiff ℝ 2 g) (hc:HasCompactSupport g):aN (fun z=> QQ (HalfLap g z) (HalfLap g z))∧ ∫ z,QQ (HalfLap g z) (HalfLap g z)= 0:=by
 have c1:=HL_c hg hc;have c2:=Pt_c hg hc
 obtain ⟨i1,j1,e1⟩:=P2 hg hc c1 eV_c n_e (HL2 hg hc)
 obtain ⟨i2,j2,e2⟩:=P2 hg hc c2 nV_c n_n (Pt2 hg hc)
 have e:∀ z,QQ (HalfLap g z) (HalfLap g z)= (∫ t in Ioc 0 π,HalfLap g z t ^2)- ∫ t in Ioc 0 π,Pt g z t ^2:=fun z=> by
  rw [QQ,aS bI.le,(HL_1 hg hc z).2];simp only [← sq]
  exact cI (f:=fun t=> HalfLap g z t ^2) (g:=fun t=> Pt g z t ^2) ((c1.comp (cz z)).pow 2).integrableOn_Ioc ((c2.comp (cz z)).pow 2).integrableOn_Ioc
 simp only [e]
 exact ⟨i1.sub i2,by rw [cI i1 i2,e1,e2,sub_eq_zero];simp only [ang]⟩
lemma QQ_K {g:Pl→ ℝ} (hg:ContDiff ℝ 2 g) (hc:HasCompactSupport g) {r:ℝ} (hs:tsupport g⊆ ac 0 r):0≤ ∫ z in ac (0:Pl) r,QQ (HalfLap g z) (HalfLap g z):=by
 obtain ⟨h1,h2⟩:=QQ0 hg hc
 have mK:MeasurableSet (ac (0:Pl) r):=be.measurableSet
 rw [← integral_add_compl mK h1] at h2
 have:∫ z in (ac (0:Pl) r)ᶜ,QQ (HalfLap g z) (HalfLap g z)≤ 0:=by
  refine setIntegral_nonpos mK.compl fun z hz=> ?_
  have hz:r< ‖z‖:=by simpa using hz
  have ce:=eV_c
  obtain ⟨t₀,-,ht⟩:=intermediate_value_uIcc (a:=0) (b:=π) (f:=fun t=> ap ℝ z (eV t)) (by fun_prop) (show (0:ℝ)∈ _ by
   rw [show eV π= -eV 0 by rw [← eV_p,zero_add],inner_neg_right,mem_uIcc]
   rcases le_total (ap ℝ z (eV 0)) 0 with h | h
   ·exact Or.inl ⟨h,by linarith⟩
   ·exact Or.inr ⟨by linarith,h⟩)
  have out:∀ s:ℝ,g (z+ s• eV t₀)= 0:=fun s=> by
   by_contra hne;have h3:=hs (subset_tsupport _ hne);rw [az] at h3
   have h4:‖z+ s• eV t₀‖^2= ‖z‖^2+ s^2:=by
    rw [norm_add_sq_real,inner_smul_right,show ap ℝ z (eV t₀)= 0 from ht,bR,n_e,bW,aP,sq_abs];ring
   nlinarith [aU s,aJ z,aJ (z+ s• eV t₀)]
  refine wp1_ext _ (HL_1 hg hc z).1 (HLp g z) t₀ ?_
  have o0:g z= 0:=by simpa using out 0
  have o1:∀ s:ℝ,g (z- s• eV t₀)= 0:=fun s=> by have:=out (-s);rwa [neg_smul,← sub_eq_add_neg] at this
  unfold HalfLap;simp [out,o0,o1]
 linarith
lemma A_0 {f:ℝ→ ℝ→ ℝ} (hf:LL f):Continuous fun x:Pl × ℝ=> A f x.1 x.2:=by
 have h:Continuous fun x:Pl × ℝ=> (ip x.1 x.2,x.2):=by simp only [ip_eq];fun_prop
 exact hf.cont.comp h
lemma A_c {f:ℝ→ ℝ→ ℝ} (hf:LL f) (v:Pl):Continuous fun x:Pl × ℝ=> A f (x.1+v) x.2:=
 (A_0 hf).comp (by fun_prop:Continuous fun x:Pl × ℝ=> (x.1+v,x.2))
lemma pic {H:Pl→ ℝ→ ℝ} (h:Continuous fun x:Pl × ℝ=> H x.1 x.2):Continuous fun z=> ∫ t in (0:ℝ)..π,H z t:=
 aD h 0 π
lemma del_j {f:ℝ→ ℝ→ ℝ} (hf:LL f):Continuous fun x:Pl × Pl=> del f x.1 x.2:=by
 have b:=(A_0 hf).comp (by fun_prop:Continuous fun x:((Pl × Pl) × ℝ) × ℝ=> (x.1.1.2+ x.1.1.1,x.2));simp only [Function.comp_def] at b
 have p:Continuous fun x:(Pl × Pl) × ℝ=> P (A f (x.1.2+ x.1.1)) x.2:=
  aD (f:=fun (x:(Pl × Pl) × ℝ) s=> |sin (x.2-s)| * A f (x.1.2+x.1.1) s)
   ((by fun_prop:Continuous fun x:((Pl × Pl) × ℝ) × ℝ=> |sin (x.1.2- x.2)|).mul b) 0 π
 have a:=(A_0 hf).comp (by fun_prop:Continuous fun x:(Pl × Pl) × ℝ=> (x.1.2,x.2));simp only [Function.comp_def] at a
 exact (aD (f:=fun (x:Pl × Pl) t=> A f x.2 t* P (A f (x.2+ x.1)) t) (a.mul p) 0 π).sub a7
lemma del_c {f:ℝ→ ℝ→ ℝ} (hf:LL f) (v:Pl):Continuous (del f v):=(del_j hf).comp (by fun_prop:Continuous fun z:Pl=> (v,z))
lemma en1 {f:ℝ→ ℝ→ ℝ} (hf:LL1 f) (v:Pl) {r:ℝ} {g:Pl→ ℝ} (hg:ContDiff ℝ 2 g) (hs:tsupport g⊆ ac 0 r) {σ:ℝ} (hσ:0< σ) :
  ∫ z in ac (0:Pl) r,(∫ t in (0:ℝ)..π,(A f (z+ v) t- A f z t)* HalfLap g z t)^ 2/ (del f v z+ σ)
   ≤ (1/2)* ∫ z in ac (0:Pl) r,(∫ t in (0:ℝ)..π,(A f z t+ A f (z+ v) t)* HalfLap g z t)^ 2:=by
 have hc:HasCompactSupport g:=(bf (0:Pl) r).of_isClosed_subset (isClosed_tsupport _) hs
 have h0:=A_0 hf.toLL;have h1:=A_c hf.toLL v;have cH:=HL_c hg hc
 have d0:∀ z,0≤ del f v z:=fun z=> (wp1_mass hf z v).1
 have cT:=pic (H:=fun z t=> (A f z t+ A f (z+ v) t)* HalfLap g z t) ((h0.add h1).mul cH)
 have iQ:=(QQ0 hg hc).1.integrableOn (s:=ac (0:Pl) r)
 have iT:cK (fun z=> 1/2* (∫ t in (0:ℝ)..π,(A f z t+ A f (z+ v) t)* HalfLap g z t)^ 2) (ac (0:Pl) r):=((cT.pow 2).const_mul (1/2)).continuousOn.integrableOn_compact (μ:=aE) (bf _ _)
 refine (integral_mono_of_nonneg (aX _ fun z=> div_nonneg (aU _) (by linarith [d0 z])) (iT.sub iQ) (aX _ fun z=> ?_)).trans ((cI iT iQ).trans_le (by rw [aO];linarith [QQ_K hg hc hs]))
 have p1:=wp1_pointwise hf z v _ (HL_1 hg hc z).1 (HLp g z)
 have p2:=(w1_both hf z v _ (HL_1 hg hc z).1 (HLp g z)).1
 have d:=d0 z
 simp only [Pi.sub_apply] at p1 ⊢
 set T:=∫ t in (0:ℝ)..π,(A f z t+ A f (z+ v) t)* HalfLap g z t
 have e:4* T^2/ (8+ 4* del f v z)≤ 1/2* T^2:=by rw [bN (by linarith)];nlinarith [aV d (aU T)]
 refine bD ?_ (sub_le_sub_right e _)
 rw [bN (by linarith)];nlinarith [aV p2 hσ.le]
lemma wp2_energy {f:ℝ→ ℝ→ ℝ} (hf:LL1 f) (v:Pl) {r:ℝ} (hr:0< r) {Φ:Pl→ ℝ→ ℝ}
  (hΦ:Admissible r Φ) {σ:ℝ} (hσ:0< σ) :
  ∫ z in ac (0:Pl) r,
    (∫ t in (0:ℝ)..π,(A f (z+ v) t- A f z t)* Φ z t)^ 2/ (del f v z+ σ)
   ≤ (1/2)* ∫ z in ac (0:Pl) r,
    (∫ t in (0:ℝ)..π,(A f z t+ A f (z+ v) t)* Φ z t)^ 2:=by
 choose g g1 g2 g3 using fun n:ℕ=> hΦ (1/((n:ℝ)+1)) (by positivity)
 have K:=bf (0:Pl) r
 have mK:MeasurableSet (ac (0:Pl) r):=be.measurableSet
 have h0:=A_0 hf.toLL;have h1:=A_c hf.toLL v
 have cH:=fun n=> HL_c (g1 n) (K.of_isClosed_subset (isClosed_tsupport _) (g2 n))
 have d0:∀ z,0≤ del f v z:=fun z=> (wp1_mass hf z v).1
 have p0:∀ z t,0≤ A f z t:=fun z t=> (hf.pos _ _).le
 have b2:∀ z∈ ac (0:Pl) r,∀ t n,|HalfLap (g n) z t| ≤ |HalfLap (g 0) z t| + 2:=fun z hz t n=> by
  have k:∀ n,|Φ z t- HalfLap (g n) z t| ≤ 1:=fun n=> (g3 n z hz t).trans (by rw [div_le_one (by positivity)];linarith [(Nat.cast_nonneg n:(0:ℝ)≤ n)])
  have a1:=b9.1 (k n);have a2:=b9.1 (k 0)
  exact b9.2 ⟨by linarith [neg_abs_le (HalfLap (g 0) z t)],by linarith [ch (HalfLap (g 0) z t)]⟩
 have cB:Continuous fun x:Pl × ℝ=> (A f x.1 x.2+ A f (x.1+ v) x.2)* (|HalfLap (g 0) x.1 x.2| + 2):=(h0.add h1).mul ((cH 0).abs.add a7)
 have cY:=pic (H:=fun z t=> (A f z t+ A f (z+ v) t)* (|HalfLap (g 0) z t| + 2)) cB
 have main:∀ (w:Pl→ ℝ→ ℝ) (q:Pl→ ℝ) (c:ℝ),(Continuous fun x:Pl × ℝ=> w x.1 x.2)→ (∀ z t,|w z t| ≤ A f z t+ A f (z+ v) t)→ Continuous q→ 0< c→ (∀ z,c≤ q z) →
   Tendsto (fun n=> ∫ z in ac (0:Pl) r,(∫ t in (0:ℝ)..π,w z t* HalfLap (g n) z t)^2/ q z) atTop (𝓝 (∫ z in ac (0:Pl) r,(∫ t in (0:ℝ)..π,w z t* Φ z t)^2/ q z)):=by
  intro w q c cw hw cq c0 hq
  have bd:∀ z∈ ac (0:Pl) r,∀ n t,‖w z t* HalfLap (g n) z t‖≤ (A f z t+ A f (z+ v) t)* (|HalfLap (g 0) z t| + 2):=fun z hz n t=> by
   rw [norm_mul];exact dw (hw z t) (b2 z hz t n) (al _) (add_nonneg (p0 _ _) (p0 _ _))
  have iB:=fun z=> (cB.comp (cz z)).intervalIntegrable (μ:=aE) 0 π
  refine tendsto_integral_of_dominated_convergence (fun z=> (∫ t in (0:ℝ)..π,(A f z t+ A f (z+ v) t)* (|HalfLap (g 0) z t| + 2)) ^2/ c)
   (fun n=> (((pic (H:=fun z t=> w z t* HalfLap (g n) z t) (cw.mul (cH n))).pow 2).div cq fun z=> (c0.trans_le (hq z)).ne').aestronglyMeasurable)
   (((cY.pow 2).div_const c).continuousOn.integrableOn_compact K) (fun n=> (bK mK).mono fun z hz=> ?_) ((bK mK).mono fun z hz=> ?_)
  ·rw [aY (div_nonneg (aU _) (c0.le.trans (hq z)))]
   have:=b9.1 (dF bI.le (aX _ fun t _=> bd z hz n t) (iB z))
   exact div_le_div₀ (aU _) (sq_le_sq' this.1 this.2) c0 (hq z)
  ·refine ((intervalIntegral.tendsto_integral_filter_of_dominated_convergence _ (dE fun n=> ((cw.mul (cH n)).comp (cz z)).aestronglyMeasurable) (dE fun n=> aX _ fun t _=> bd z hz n t) (iB z) (aX _ fun t _=> Tendsto.const_mul _ ?_)).pow 2).div_const _
   exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _=> aJ _) (fun n=> by rw [norm_sub_rev];exact g3 n z hz t) tendsto_one_div_add_atTop_nhds_zero_nat)
 have L1:=main (fun z t=> A f (z+ v) t- A f z t) (fun z=> del f v z+ σ) σ (h1.sub h0) (fun z t=> by rw [b9];constructor<;>linarith [p0 z t,p0 (z+v) t]) ((del_c hf.toLL v).add a7) hσ fun z=> by linarith [d0 z]
 have L2:=main (fun z t=> A f z t+ A f (z+ v) t) (fun _=> 1) 1 (h0.add h1) (fun z t=> (bm (add_nonneg (p0 _ _) (p0 _ _))).le) a7 one_pos fun _=> bJ
 simp only [div_one] at L2
 exact le_of_tendsto_of_tendsto' L1 (L2.const_mul (1/2)) fun n=> en1 hf v (g1 n) (g2 n) hσ
lemma fold2 {φ:ℝ→ ENNReal} (hφ:Measurable φ):∫⁻ s in Ioi (0:ℝ),(φ s+ φ (-s))≤ ∫⁻ s,φ s:=by
 have h:=(Measure.measurePreserving_neg (aE:dr ℝ)).setLIntegral_comp_preimage (measurableSet_Iio (a:=(0:ℝ))) hφ
 rw [aK hφ,show Ioi (0:ℝ)= Neg.neg ⁻¹' Iio 0 by ext s;simp,h,show Neg.neg ⁻¹' Iio (0:ℝ)= Ioi 0 by ext s;simp,add_comm,
  ← lintegral_union bE (Set.disjoint_left.2 fun x h1 h2=> lt_asymm (mem_Iio.1 h1) h2)]
 exact c4 _ _
lemma B6 {η V:Pl→ ℝ} {E:ℝ} (hE:1≤ E) (h1:∀ z k,|2* η z- η (z+k)- η (z-k)| ≤ E* ‖k‖^2) (h2:∀ z k,|η z- η (z+k)| ≤ E* ‖k‖)
  (h3:∀ z,0≤ η z∧ η z≤ 1) (h4:∀ z,5/2< ‖z‖→ η z= 0) (hV:Continuous V) (y:Pl) (t:ℝ) :
  aa |Err η V y t| ≤ aa E* Maj V y t:=by
 have E0:0≤ E:=by linarith
 have a1:aa |Err η V y t| ≤ ∫⁻ s in Ioi (0:ℝ),aa |br η V y t s|:=by
  have:|Err η V y t| ≤ |∫ s in Ioi (0:ℝ),br η V y t s|:=by
   change |(1/π)* ∫ s in Ioi (0:ℝ),br η V y t s| ≤ _
   rw [bc,aI (by positivity)]
   exact bv (al _) ((div_le_one bI).2 (by linarith [Real.pi_gt_three]))
  refine (af this).trans ?_
  simpa only [c7] using enorm_integral_le_lintegral_enorm (μ:=aE.restrict (Ioi (0:ℝ))) (br η V y t)
 have d:∀ w,|η y- η w| ≤ 1:=fun w=> b9.2 ⟨by linarith [(h3 y).1,(h3 w).2],by linarith [(h3 y).2,(h3 w).1]⟩
 have sg:∀ s:ℝ,y- s• eV t= y+ (-s)• eV t:=fun s=> by rw [neg_smul,sub_eq_add_neg]
 have pw:∀ s:ℝ,s^(-2:ℤ)= 1/s^2:=fun s=> by rw [zpow_neg,one_div];norm_cast
 have b2:∀ s,|br η V y t s| ≤ |V (y+ s• eV t)| * (1/s^2)+ |V (y+ (-s)• eV t)| * (1/s^2):=fun s =>
  (br2 y d t s).trans_eq (by rw [← sg];ring)
 refine a1.trans ?_
 unfold Maj;split_ifs with hy
 ·let a:ℝ→ ENNReal:=(Ioc (0:ℝ) 1).indicator fun s=> aa (|V (y+ s• eV t)- V (y- s• eV t)| / s)
  let φ:ℝ→ ENNReal:=fun s=> aa (|V (y+ s• eV t)| * min 1 (s^ (-2:ℤ)))
  have ma:Measurable a:=(Measurable.ennreal_ofReal (Measurable.div (by fun_prop) dj)).indicator cn
  have mφ:Measurable φ:=Measurable.ennreal_ofReal (Measurable.mul (by fun_prop) (an.min (by simp only [pw];fun_prop)))
  have key:∀ s∈ Ioi (0:ℝ),aa |br η V y t s| ≤ aa E* (a s+ (φ s+ φ (-s))):=fun s hs=> by
   have hs:0< s:=hs
   have s2:0< s^2:=by positivity
   simp only [a,φ,pw,neg_sq]
   by_cases h:s≤ 1
   ·rw [ag (show s∈ Ioc (0:ℝ) 1 from ⟨hs,h⟩),min_eq_left ((one_le_div s2).2 (pow_le_one₀ hs.le h)),bW,bW,← aR (by positivity) (by positivity),← aR (by positivity) (by positivity),← ad E0,← sg]
    exact af ((br1 h1 h2 y t hs).trans (aw (by linarith [al (V (y+ s• eV t))]) E0))
   ·rw [ai (fun h'=> h h'.2),zero_add,min_eq_right ((div_le_one s2).2 (one_le_pow₀ (not_le.1 h).le)),← aR (by positivity) (by positivity),← ad E0]
    exact af ((b2 s).trans (le_mul_of_one_le_left (by positivity) hE))
  refine (bb bE key).trans ?_
  rw [aq _ _ au,aK ma]
  exact bP bJ (bu ((c4 _ _).trans (bz (aM cn _))) (fold2 mφ))
 ·classical
  let φ:ℝ→ ENNReal:=fun s=> if ‖y+ s• eV t‖≤ 5/2 then aa (|V (y+ s• eV t)| * s^ (-2:ℤ)) else 0
  have mφ:Measurable φ:=Measurable.ite (bq (by fun_prop) an) (Measurable.ennreal_ofReal (Measurable.mul (by fun_prop) (by simp only [pw];fun_prop))) an
  have y0:η y= 0:=h4 y (by linarith [not_le.1 hy])
  have one:∀ s:ℝ,aa (|(η y- η (y+ s• eV t))* V (y+ s• eV t)| / s^2)≤ φ s:=fun s=> by
   simp only [φ];split_ifs with h
   ·rw [pw,mul_one_div,bc];gcongr;exact bv (al _) (d _)
   ·rw [y0,h4 _ (not_le.1 h)];simp
  have key:∀ s∈ Ioi (0:ℝ),aa |br η V y t s| ≤ φ s+ φ (-s):=fun s _=> by
   refine bD ?_ (bu (one s) (one (-s)))
   rw [← aR (by positivity) (by positivity),neg_sq,← sg,← add_div,br,abs_div,bm (aU s)]
   gcongr;exact abs_add_le _ _
  exact ((bb bE key).trans (fold2 mφ)).trans (le_mul_of_one_le_left du (by rwa [ENNReal.one_le_ofReal]))
structure Cut (η:Pl→ ℝ) (E ρ:ℝ):Prop where
 cd:ContDiff ℝ 2 η
 e1:1≤ E
 s2:∀ z k,|2* η z- η (z+k)- η (z-k)| ≤ E* ‖k‖^2
 s1:∀ z k,|η z- η (z+k)| ≤ E* ‖k‖
 b:∀ z,0≤ η z∧ η z≤ 1
 r1:ρ≤ 5/2
 o:∀ z,ρ< ‖z‖→ η z= 0
lemma Cut.t {η:Pl→ ℝ} {E ρ:ℝ} (H:Cut η E ρ):tsupport η⊆ ac 0 ρ:=
 closure_minimal (fun z hz=> by rw [az];by_contra h;exact hz (H.o z (not_le.1 h))) be
lemma Cut.c {η:Pl→ ℝ} {E ρ:ℝ} (H:Cut η E ρ):HasCompactSupport η:=
 (bf (0:Pl) ρ).of_isClosed_subset (isClosed_tsupport _) H.t
def Te (f:ℝ→ ℝ→ ℝ) (η:Pl→ ℝ) (h z:Pl):ℝ:=∫ t in (0:ℝ)..π,(A f z t+ A f (z+h) t)* |Err η (Vh f h) z t|
lemma Er_t {η:Pl→ ℝ} {E ρ:ℝ} (H:Cut η E ρ) {f:ℝ→ ℝ→ ℝ} (hf:LL f) (h z:Pl):Continuous fun t=> Err η (Vh f h) z t:=(Err_c H.cd H.c hf h).comp (cz z)
lemma Te_le {η:Pl→ ℝ} {E ρ:ℝ} (H:Cut η E ρ) {f:ℝ→ ℝ→ ℝ} (hf:LL f) (h z:Pl) :
  aa (Te f η h z)≤ aa E* TT f h z:=by
 obtain ⟨C,C0,cV,-⟩:=VQ hf h
 have p0:∀ t,0≤ A f z t+ A f (z+h) t:=fun t=> add_nonneg (hf.pos _ _).le (hf.pos _ _).le
 have cc:Continuous fun t=> (A f z t+ A f (z+h) t)* |Err η (Vh f h) z t|:=((hf.Ac z).add (hf.Ac (z+h))).mul (Er_t H hf h z).abs
 rw [Te,aS bI.le,aH cc.integrableOn_Ioc (aX _ fun t=> aV (p0 t) (al _)),
  restrict_Ioc_eq_restrict_Icc,← restrict_Ico_eq_restrict_Icc,TT,← aq _ _ au]
 refine ah fun t=> ?_
 rw [ad (p0 t),bO]
 exact bP bJ (B6 H.e1 H.s2 H.s1 H.b (fun z hz=> H.o z (H.r1.trans_lt hz)) cV z t)
lemma XT {η:Pl→ ℝ} {E ρ:ℝ} (H:Cut η E ρ) {f:ℝ→ ℝ→ ℝ} (hf:LL1 f) (h z:Pl) :
  (∫ t in (0:ℝ)..π,(A f (z+h) t- A f z t)* (η z* (F f (z+h) t- F f z t)+ Err η (Vh f h) z t)
   = η z* -(2* del f h z)+ ∫ t in (0:ℝ)..π,(A f (z+h) t- A f z t)* Err η (Vh f h) z t) ∧
  (∫ t in (0:ℝ)..π,(A f z t+ A f (z+h) t)* (η z* (F f (z+h) t- F f z t)+ Err η (Vh f h) z t)
   = ∫ t in (0:ℝ)..π,(A f z t+ A f (z+h) t)* Err η (Vh f h) z t):=by
 have ca:=hf.toLL.Ac z;have cb:=hf.toLL.Ac (z+h);have cE:=Er_t H hf.toLL h z
 obtain ⟨S,D,cS,cD,-,eD,eS,-,q1,q2,-,-,hU⟩:=w1_two hf z h
 have dD:Continuous D:=cD.1.continuous
 obtain ⟨D1,D2⟩:=hU D cD
 rw [q1] at D1;rw [QQ_comm,q2] at D2
 simp only [show ∀ t,F f (z+h) t- F f z t= D t from fun t=> (eD t).symm]
 have sp:∀ w:ℝ→ ℝ,Continuous w→ ∫ t in (0:ℝ)..π,w t* (η z* D t+ Err η (Vh f h) z t)= η z* (∫ t in (0:ℝ)..π,w t* D t)+ ∫ t in (0:ℝ)..π,w t* Err η (Vh f h) z t:=fun w hw=> by
  rw [← bg,← cf ((by fun_prop:Continuous fun t=> η z* (w t* D t)).intervalIntegrable _ _) ((by fun_prop:Continuous fun t=> w t* Err η (Vh f h) z t).intervalIntegrable _ _)]
  congr 1;ext t;ring
 constructor
 ·rw [sp (fun t=> A f (z+h) t- A f z t) (cb.sub ca)];congr 2;linarith
 ·rw [sp (fun t=> A f z t+ A f (z+h) t) (ca.add cb),show ∫ t in (0:ℝ)..π,(A f z t+ A f (z+h) t)* D t= 0 by linarith,mul_zero,zero_add]
lemma Tb {η:Pl→ ℝ} {E ρ:ℝ} (H:Cut η E ρ) {f:ℝ→ ℝ→ ℝ} (hf:LL f) (h z:Pl) {w:ℝ→ ℝ}
  (hw:∀ t,|w t| ≤ A f z t+ A f (z+h) t):|∫ t in (0:ℝ)..π,w t* Err η (Vh f h) z t| ≤ Te f η h z:=
 dF (f:=fun t=> w t* Err η (Vh f h) z t) (g:=fun t=> (A f z t+ A f (z+h) t)* |Err η (Vh f h) z t|) (μ:=aE)
  bI.le (aX _ fun t _=> by rw [norm_mul];exact aC (hw t) (al _)) ((((hf.Ac z).add (hf.Ac (z+h))).mul (Er_t H hf h z).abs).intervalIntegrable _ _)
lemma E2 {η:Pl→ ℝ} {E ρ:ℝ} (H:Cut η E ρ) (hρ:0< ρ) {f:ℝ→ ℝ→ ℝ} (hf:LL1 f) {h:Pl} (h0:h≠ 0) (h1:‖h‖≤ 1)
  {G:Set Pl} (mG:MeasurableSet G) (hG:G⊆ ac 0 ρ) (hη:∀ z∈ G,η z= 1) :
  (∀ c> 0,aE (G∩ {x | c≤ del f h x})≤ aa (E^2*(2/c+1/c^2))* ∫⁻ y in ac 0 ρ,TT f h y^ 2) ∧
  ∫⁻ x in G,aa (del f h x)≤ aa (E^2)* (∫⁻ y in ac 0 ρ,TT f h y^ 2)+ aa E* ∫⁻ y in G,TT f h y:=by
 have E0:0≤ E:=c6.trans H.e1
 have p0:∀ z t,0≤ A f z t:=fun z t=> (hf.pos _ _).le
 have cd:=del_c hf.toLL h;have cE:=Err_c H.cd H.c hf.toLL h;have a0:=A_0 hf.toLL;have a1:=A_c hf.toLL h
 have d0:∀ z,0≤ del f h z:=fun z=> (wp1_mass hf z h).1
 have K:=bf (0:Pl) ρ
 let Y:Pl→ ℝ:=fun z=> ∫ t in (0:ℝ)..π,(A f (z+h) t- A f z t)* Err η (Vh f h) z t
 let X:Pl→ ℝ:=fun z=> η z* -(2* del f h z)+ Y z
 let T:Pl→ ℝ:=fun z=> ∫ t in (0:ℝ)..π,(A f z t+ A f (z+h) t)* Err η (Vh f h) z t
 have cX:Continuous X:=(H.cd.continuous.mul (a7.mul cd).neg).add (pic (H:=fun z t=> (A f (z+h) t- A f z t)* Err η (Vh f h) z t) ((a1.sub a0).mul cE))
 have cT:Continuous T:=pic (H:=fun z t=> (A f z t+ A f (z+h) t)* Err η (Vh f h) z t) ((a0.add a1).mul cE)
 have hY:∀ z,|Y z| ≤ Te f η h z:=fun z=> Tb H hf.toLL h z fun t=> by rw [b9];constructor<;>linarith [p0 z t,p0 (z+h) t]
 have hT:∀ z,|T z| ≤ Te f η h z:=fun z=> Tb H hf.toLL h z fun t=> (bm (add_nonneg (p0 _ _) (p0 _ _))).le
 have t0:∀ z,0≤ Te f η h z:=fun z=> (al _).trans (hT z)
 set I:=∫⁻ y in ac 0 ρ,TT f h y^ 2
 have iT:∫⁻ y in ac 0 ρ,aa (Te f η h y ^2)≤ aa (E^2)* I:=by
  rw [← aq _ _ au];refine ah fun z=> ?_
  rw [bG (t0 z),bG E0,← cO];exact pow_le_pow_left' (Te_le H hf.toLL h z) 2
 have dp:∀ σ> 0,∀ z,0< del f h z+ σ:=fun σ hσ z=> by linarith [d0 z]
 have q0:∀ σ> 0,∀ z,0≤ X z ^2/ (del f h z+ σ):=fun σ hσ z=> div_nonneg (aU _) (dp σ hσ z).le
 have cq:∀ σ> 0,Continuous fun z=> X z ^2/ (del f h z+ σ):=fun σ hσ=> (cX.pow 2).div (cd.add a7) fun z=> (dp σ hσ z).ne'
 have en:∀ σ> 0,∫⁻ z in ac 0 ρ,aa (X z ^2/ (del f h z+ σ))≤ aa (E^2)* I:=fun σ hσ=> by
  have w:=wp2_energy hf h hρ (wp2_field hf.toLL h0 h1 H.cd H.t H.r1 bJ) hσ
  simp only [(XT H hf h _).1,(XT H hf h _).2] at w
  have n:=integral_nonneg (μ:=aE.restrict (ac (0:Pl) ρ)) (f:=fun z=> T z ^2) fun z=> aU _
  rw [← aH (f:=fun z=> X z ^2/ (del f h z+ σ)) ((cq σ hσ).continuousOn.integrableOn_compact K) (aX _ (q0 σ hσ))]
  refine (af (w.trans (by change 1/2* ∫ z in ac 0 ρ,T z ^2≤ ∫ z in ac 0 ρ,T z ^2;linarith))).trans ?_
  rw [aH (f:=fun z=> T z ^2) ((cT.pow 2).continuousOn.integrableOn_compact K) (aX _ fun z=> aU _)]
  exact (ah fun z=> af (sq_le_sq' (b9.1 (hT z)).1 (b9.1 (hT z)).2)).trans iT
 have pt:∀ z∈ G,2* del f h z≤ |X z| + Te f η h z:=fun z hz=> by
  have e:X z= -(2* del f h z)+ Y z:=by simp only [X,hη z hz,dh]
  linarith [(b9.1 (hY z)).2,neg_abs_le (X z)]
 refine ⟨fun c hc=> ?_,?_⟩
 ·have p:∀ z∈ G∩ {x | c≤ del f h x},1≤ aa (2/c)* aa (X z ^2/ (del f h z+ c))+ aa (1/c^2)* aa (Te f η h z ^2):=fun z hz=> by
   have hc':c≤ del f h z:=hz.2
   have q:=q0 c hc z
   rw [← ad (by positivity),← ad (by positivity),← aR (by positivity) (by positivity),ENNReal.one_le_ofReal]
   set τ:=Te f η h z
   have k:c- τ^2/(2*c)≤ X z ^2/ (del f h z+ c):=by
    have u:τ^2≤ τ^2/(2*c)*(del f h z+ c):=by
     calc
      τ^2= τ^2/(2*c)*(c+c):=by field_simp;ring
      _≤ _:=by gcongr
    rw [cx (dp c hc z)]
    nlinarith [mul_self_le_mul_self (by linarith [d0 z]) (pt z hz.1),aU (|X z| - τ),sq_abs (X z),aV (sub_nonneg.2 hc') (d0 z),aV (sub_nonneg.2 hc') hc.le]
   calc
    1= 1/c*(c- τ^2/(2*c))+ 1/2*(1/c^2*τ^2):=by field_simp;ring
    _≤ 1/c*(X z ^2/ (del f h z+ c))+ 1/2*(1/c^2*τ^2):=by gcongr
    _≤ _:=by rw [show 2/c= 1/c+1/c by ring];nlinarith [aV (one_div_pos.2 hc).le q,show 0≤ 1/c^2*τ^2 by positivity]
  calc
   aE (G∩ {x | c≤ del f h x})= ∫⁻ z in G∩ {x | c≤ del f h x},1:=by simp
   _≤ _:=bb (mG.inter (bq an cd.measurable)) p
   _≤ _:=bi (inter_subset_left.trans hG)
   _≤ aa (2/c)* (aa (E^2)* I)+ aa (1/c^2)* (aa (E^2)* I):=by
    rw [aK ((cq c hc).measurable.ennreal_ofReal.const_mul _),aq _ _ au,aq _ _ au]
    exact bu (bP bJ (en c hc)) (bP bJ iT)
   _= _:=by rw [← add_mul,← aL,← aR (by positivity) (by positivity),← ad (by positivity),bS (E^2)]
 ·have p:∀ σ> 0,∫⁻ x in G,aa (del f h x)≤ aa (E^2)* I+ (aa σ* aE G+ aa E* ∫⁻ y in G,TT f h y):=fun σ hσ=> by
   refine (bb mG (g:=fun z=> aa (X z ^2/ (del f h z+ σ))+ (aa σ+ aa E* TT f h z)) fun z hz=> ?_).trans ?_
   ·refine bD ?_ (bu bJ (bu bJ (Te_le H hf.toLL h z)))
    rw [← aR hσ.le (t0 z),← aR (q0 σ hσ z) (add_nonneg hσ.le (t0 z))]
    refine af ?_
    have m:=dp σ hσ z
    have:2* |X z| - (del f h z+ σ)≤ X z ^2/ (del f h z+ σ):=by rw [cx m,← sq_abs];nlinarith [aU (|X z| - (del f h z+ σ))]
    linarith [pt z hz,t0 z,q0 σ hσ z]
   ·rw [aK (cq σ hσ).measurable.ennreal_ofReal,aK an,aq _ _ au,bB]
    exact bu ((bi hG).trans (en σ hσ)) bJ
  have lim:=(tendsto_const_nhds (x:=aa (E^2)* I)).add ((ENNReal.Tendsto.mul_const (b:=aE G) ((ENNReal.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0)))
   (Or.inr ((bU hG).trans_lt K.measure_lt_top).ne)).add (tendsto_const_nhds (x:=aa E* ∫⁻ y in G,TT f h y)))
  rw [ENNReal.ofReal_zero,zero_mul,zero_add] at lim
  exact ge_of_tendsto lim (by filter_upwards [self_mem_nhdsWithin] with σ hσ using p σ hσ)
def Sm (u:ℝ):ℝ:=Real.smoothTransition (1-u)
lemma Sm_c:ContDiff ℝ 2 Sm:=Real.smoothTransition.contDiff.comp (cZ.sub contDiff_id)
lemma Sm_e:∃ C:ℝ,1≤ C∧ (∀ a b,|Sm a- Sm b| ≤ C* |a-b|)∧ ∀ u x,|2* Sm u- Sm (u+x)- Sm (u-x)| ≤ C* x^2:=by
 have h1:ContDiff ℝ 1 (deriv Sm):=(contDiff_succ_iff_deriv.1 (show ContDiff ℝ (1+1) Sm by norm_num;exact Sm_c)).2.2
 have hs:HasCompactSupport (deriv Sm):=HasCompactSupport.intro (dx (a:=(0:ℝ)) (b:=1)) fun u hu=> by
  by_cases h:0≤ u
  ·exact IsLocalMin.deriv_eq_zero (dE fun y=> (Real.smoothTransition.zero_of_nonpos (by linarith [not_le.1 fun k=> hu ⟨h,k⟩])).trans_le (Real.smoothTransition.nonneg _))
  ·exact IsLocalMax.deriv_eq_zero (dE fun y=> (Real.smoothTransition.le_one _).trans_eq (Real.smoothTransition.one_of_one_le (by linarith)).symm)
 have hd:∀ x,HasDerivAt Sm (deriv Sm x) x:=fun x=> (Sm_c.differentiable (by simp) x).hasDerivAt
 obtain ⟨L,hL⟩:=lipC h1 hs
 obtain ⟨N,hN⟩:=hs.exists_bound_of_continuous h1.continuous
 refine ⟨1+ |N| + 2*|L|,by linarith [al N,al L],fun a b=> ?_,fun u x=> (sd1 hd hL u x).trans (aC (by linarith [ch L,al N]) (aU _))⟩
 exact (convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (fun x _=> (hd x).hasDerivWithinAt) (fun x _=> hN x) (mem_univ b) (mem_univ a)).trans
  (aC (by linarith [ch N,al L]) (al _))
lemma cut:∃ C:ℝ,1≤ C∧ ∀ r d:ℝ,1≤ r→ 0< d→ d≤ 1→ r+ d≤ 5/2→ ∃ η:Pl→ ℝ,Cut η (C/d^2) (r+d/2)∧ ∀ z,‖z‖≤ r→ η z= 1:=by
 obtain ⟨C,C1,l1,l2⟩:=Sm_e
 refine ⟨66*C,by linarith,fun r d hr hd hd1 hrd=> ?_⟩
 have C0:=c6.trans C1
 obtain ⟨q,hq⟩:∃ q,q= 1/((r+d/2)^2- r^2):=⟨_,rfl⟩
 have Dd:d≤ (r+d/2)^2- r^2:=by nlinarith [aU d]
 have q0:0< q:=hq ▸ one_div_pos.2 (hd.trans_le Dd)
 have qD:q* ((r+d/2)^2- r^2)= 1:=by rw [hq,one_div_mul_cancel (hd.trans_le Dd).ne']
 obtain ⟨K,hK⟩:∃ K,K= 1/d^2:=⟨_,rfl⟩
 have k2:q^2≤ K:=by rw [hq,hK,one_div_pow];exact one_div_le_one_div_of_le (by positivity) (by gcongr)
 have K1:1≤ K:=by rw [hK];exact one_le_one_div (by positivity) (pow_le_one₀ hd.le hd1)
 have k1:q≤ K:=by
  by_cases h:q≤ 1
  ·exact h.trans K1
  ·nlinarith
 rw [div_eq_mul_one_div,← hK]
 have CK:1≤ C*K:=one_le_mul_of_one_le_of_one_le C1 K1
 let η:Pl→ ℝ:=fun z=> Sm (q*(‖z‖^2- r^2))
 have b:∀ z,0≤ η z∧ η z≤ 1:=fun z=> ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
 have o:∀ z,r+d/2< ‖z‖→ η z= 0:=fun z hz=> Real.smoothTransition.zero_of_nonpos (by
  rw [← qD,sub_nonpos];gcongr)
 have M:∀ z k:Pl,|2* η z- η (z+k)- η (z-k)| ≤ 66*C*K*‖k‖^2∧ |η z- η (z+k)| ≤ 66*C*K*‖k‖:=fun z k=> by
  have n0:=aJ k
  by_cases hk:1≤ ‖k‖
  ·have:=b z;have:=b (z+k);have:=b (z-k)
   constructor<;>rw [b9]<;>constructor<;>nlinarith
  have h1:=norm_sub_le (z+k) k;have h2:=cQ (z-k) k
  rw [dm] at h1;rw [sub_add_cancel] at h2
  by_cases hz:4< ‖z‖
  ·rw [o z (by linarith),o (z+k) (by linarith),o (z-k) (by linarith)];simp;constructor<;>positivity
  obtain ⟨β,hβ⟩:∃ β,β= 2*q*ap ℝ z k:=⟨_,rfl⟩
  obtain ⟨γ,hγ⟩:∃ γ,γ= q*‖k‖^2:=⟨_,rfl⟩
  obtain ⟨u,hu⟩:∃ u,u= q*(‖z‖^2- r^2):=⟨_,rfl⟩
  have g0:0≤ γ:=by rw [hγ];positivity
  have i:=(bC z k).trans (aC (not_lt.1 hz) n0)
  have b3:γ≤ K*‖k‖^2:=by rw [hγ];gcongr
  have b2:β^2≤ 64*(K*‖k‖^2):=by
   calc
    β^2= 4*q^2*(ap ℝ z k)^2:=by rw [hβ];ring
    _≤ 4*K*(4*‖k‖)^2:=by
                gcongr ?_* ?_;· linarith
                exact sq_le_sq' (b9.1 i).1 (b9.1 i).2
    _= _:=by ring
  have b1:|β+γ| ≤ 9*(K*‖k‖):=by
   rw [show β+γ= q*(2*ap ℝ z k+ ‖k‖^2) by rw [hβ,hγ];ring,bc,aI q0]
   calc
    _≤ K*(9*‖k‖):=by gcongr;rw [b9] at i ⊢;constructor<;>nlinarith
    _= _:=by ring
  have a1:=l2 u β;have a2:=l1 (u+β) (u+β+γ);have a3:=l1 (u-β) (u-β+γ);have a4:=l1 u (u+β+γ)
  rw [sub_add_cancel_left,dC,bm g0] at a2 a3
  rw [add_assoc,sub_add_cancel_left,dC,← add_assoc] at a4
  have e2:η (z-k)= Sm (u-β+γ):=by change Sm _= _;rw [norm_sub_sq_real,hu,hβ,hγ];congr 1;ring
  have e3:η (z+k)= Sm (u+β+γ):=by change Sm _= _;rw [norm_add_sq_real,hu,hβ,hγ];congr 1;ring
  have m1:=aw b1 C0;have m2:=aw b2 C0;have m3:=aw b3 C0
  have m4:0≤ C*(K*‖k‖):=by positivity
  rw [e2,e3,show η z= Sm u by rw [hu]]
  refine ⟨?_,a4.trans (by linarith)⟩
  rw [b9] at a1 a2 a3 ⊢;constructor<;>linarith
 exact ⟨η,⟨Sm_c.comp (cZ.mul ((contDiff_norm_sq ℝ).sub cZ)),by linarith,fun z k=> (M z k).1,fun z k=> (M z k).2,b,by linarith,o⟩,
  fun z hz=> Real.smoothTransition.one_of_one_le (by nlinarith [aV q0.le (sub_nonneg.2 (bY (aJ z) hz 2))])⟩
lemma wp2_E2:∃ C:ℝ,∀ r d:ℝ,1≤ r→ 0< d→ d≤ 1→ r+ d≤ 5/2→ ∀ f,LL1 f→ ∀ h:Pl,h≠ 0→ ‖h‖≤ 1 →
  aE (ac 0 r∩ {x | 1/4≤ del f h x})≤ aa (C/d^4)* ∫⁻ y in ac 0 (r+d/2),TT f h y^ 2 ∧
  ∫⁻ x in ac 0 r,aa (del f h x) ≤
   aa (C/d^4)* ((∫⁻ y in ac 0 (r+d/2),TT f h y^ 2)+ ∫⁻ y in ac 0 r,TT f h y):=by
 obtain ⟨C,C1,H⟩:=cut
 refine ⟨24*C^2,fun r d hr hd hd1 hrd f hf h h0 h1=> ?_⟩
 obtain ⟨η,Hη,one⟩:=H r d hr hd hd1 hrd
 obtain ⟨p,q⟩:=E2 Hη (by linarith) hf h0 h1 (G:=ac 0 r) be.measurableSet (aG (by linarith)) (fun z hz=> one z (az.1 hz))
 have E1:=Hη.e1
 rw [show 24*C^2/d^4= 24*(C/d^2)^2 by rw [div_pow,← pow_mul];ring,mul_add]
 exact ⟨(p (1/4) (by norm_num)).trans (bP (af (by apply bz;norm_num;ring)) bJ),q.trans
  (bu (bP (af (by nlinarith)) bJ) (bP (af (by nlinarith)) bJ))⟩
lemma lin_cov (L:Pl ≃L[ℝ] Pl) (u:Pl→ ℝ≥0∞) (hu:Measurable u) (E:Set Pl) (hE:MeasurableSet E) :
  ∫⁻ z in L '' E,u z= aa |av (L:Pl →ₗ[ℝ] Pl)| * ∫⁻ x in E,u (L x):=by
 have:=lintegral_image_eq_lintegral_abs_det_fderiv_mul (aE:dr Pl) hE
  (f':=fun _=> (L:Pl →L[ℝ] Pl)) (fun x _=> (L:Pl →L[ℝ] Pl).hasFDerivAt.hasFDerivWithinAt) L.injective.injOn u
 simp only [ContinuousLinearEquiv.coe_coe] at this
 rw [this]
 exact ay _ (hu.comp L.continuous.measurable)
lemma polar_Pl (u:Pl→ ℝ≥0∞) (hu:Measurable u) :
  ∫⁻ z,u z= ∫⁻ q in Ioi (0:ℝ) ×ˢ Ioo (-π) π,aa q.1* u !₂[q.1* cos q.2,q.1* sin q.2]:=by
 have h1:=(PiLp.volume_preserving_toLp (Fin 2)).lintegral_comp hu
 have h2:=((volume_preserving_finTwoArrow ℝ).symm).lintegral_comp (hu.comp (PiLp.volume_preserving_toLp (Fin 2)).measurable)
 have h3:=lintegral_comp_polarCoord_symm (fun p:ℝ × ℝ=> u (WithLp.toLp 2 ((MeasurableEquiv.finTwoArrow (α:=ℝ)).symm p)))
 rw [← h1]
 simp only [Function.comp_def] at h2
 rw [← h2,← h3]
 rfl
lemma radial (g:Pl→ ℝ≥0∞) (hg:Measurable g) (hom:∀ (r:ℝ) (z:Pl),0< r→ z≠ 0→ g (r• z)= aa (r^ (-2:ℤ))* g z)
  (N:Pl→ ℝ) (hN:Measurable N) (hNh:∀ (r:ℝ) (z:Pl),0< r→ N (r• z)= r* N z) (hNp:∀ z,z≠ 0→ 0< N z) :
  ∫⁻ z,{z | 1≤ N z∧ N z< 2}.indicator g z= aa (bL 2)* ∫⁻ t in Ioo (-π) π,g !₂[cos t,sin t]:=by
 have hS:MeasurableSet {z | 1≤ N z∧ N z< 2}:=(bq an hN).inter (measurableSet_lt hN an)
 have hem:Measurable fun q:ℝ × ℝ=> (!₂[q.1* cos q.2,q.1* sin q.2]:Pl):=by
  apply Continuous.measurable;refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun i=> ?_
  fin_cases i<;>simp<;>fun_prop
 have he1:Measurable fun t:ℝ=> (!₂[cos t,sin t]:Pl):=by
  apply Continuous.measurable;refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun i=> ?_
  fin_cases i<;>simp<;>fun_prop
 have hme:Measurable fun q:ℝ × ℝ=> aa q.1* {z | 1≤ N z∧ N z< 2}.indicator g !₂[q.1* cos q.2,q.1* sin q.2]:=
  bh.ennreal_ofReal.mul ((hg.indicator hS).comp hem)
 rw [polar_Pl _ (hg.indicator hS),Measure.volume_eq_prod,← Measure.prod_restrict,
  lintegral_prod_symm _ hme.aemeasurable]
 have hgg:Measurable fun t:ℝ=> g !₂[cos t,sin t]:=hg.comp he1
 rw [← ay _ hgg]
 refine aB fun t=> ?_
 set w:Pl:=!₂[cos t,sin t] with hw
 have hw0:w≠ 0:=by
  intro h;have h0:=congrArg (fun z:Pl=> z 0) h;have h1:=congrArg (fun z:Pl=> z 1) h
  simp [hw] at h0 h1;have:=Real.cos_sq_add_sin_sq t;rw [h0,h1] at this;norm_num at this
 have hc:0< N w:=hNp w hw0
 have hsm:∀ r:ℝ,(!₂[r* cos t,r* sin t]:Pl)= r• w:=by
  intro r;ext i;fin_cases i<;>simp [hw]
 have key:∀ r∈ Ioi (0:ℝ),aa r* {z | 1≤ N z∧ N z< 2}.indicator g !₂[r* cos t,r* sin t]
   = (Ico (N w)⁻¹ (2* (N w)⁻¹)).indicator (fun r=> aa r⁻¹) r* g w:=by
  intro r hr
  have hr:0< r:=hr
  rw [hsm]
  by_cases h:r∈ Ico (N w)⁻¹ (2* (N w)⁻¹)
  ·have h':r• w∈ {z | 1≤ N z∧ N z< 2}:=by
    refine ⟨?_,?_⟩<;>simp only [hNh r w hr]
    ·have:=aC h.1 hc.le;rwa [inv_mul_cancel₀ hc.ne'] at this
    ·have:=mul_lt_mul_of_pos_right h.2 hc;rwa [aL,inv_mul_cancel₀ hc.ne',bW] at this
   rw [ag h',ag h,hom r w hr hw0,← aL,← ad hr.le]
   congr 2;rw [zpow_neg];field_simp
  ·have h':r• w ∉ {z | 1≤ N z∧ N z< 2}:=by
    rintro ⟨h1,h2⟩;rw [hNh r w hr] at h1 h2
    refine h ⟨?_,?_⟩
    ·rw [inv_le_iff_one_le_mul₀ hc];exact h1
    ·rw [← dK,lt_div_iff₀ hc];exact h2
   rw [ai h',ai h];simp
 rw [cG bE key,bl _ (by
  exact (measurable_inv.ennreal_ofReal).indicator co)]
 congr 1
 have hsub:Ico (N w)⁻¹ (2* (N w)⁻¹)⊆ Ioi 0:=fun r hr=> lt_of_lt_of_le (inv_pos.2 hc) hr.1
 rw [setLIntegral_indicator co,inter_eq_left.2 hsub,setLIntegral_congr (Ico_ae_eq_Ioc (μ:=aE)),
  ← aH]
 ·rw [← aS (by have:=inv_pos.2 hc;linarith),integral_inv_of_pos (inv_pos.2 hc) (by have:=inv_pos.2 hc;linarith)]
  congr 1;congr 1;have:=(inv_pos.2 hc).ne';field_simp
 ·have:IntervalIntegrable (fun r:ℝ=> r⁻¹) aE (N w)⁻¹ (2* (N w)⁻¹):=
   ContinuousOn.intervalIntegrable (continuousOn_id.inv₀ (fun r hr=> by
    have:=inv_pos.2 hc;rw [uIcc_of_le (by linarith)] at hr;exact ne_of_gt (lt_of_lt_of_le this hr.1)))
  exact (bT (by have:=inv_pos.2 hc;linarith)).1 this
 ·refine (ae_restrict_iff' cn).2 (dE fun r hr=> ?_)
  exact (inv_pos.2 (lt_trans (inv_pos.2 hc) hr.1)).le
lemma C2 (g:Pl→ ℝ≥0∞) (hg:Measurable g) (hom:∀ (r:ℝ) (z:Pl),0< r→ z≠ 0→ g (r• z)= aa (r^ (-2:ℤ))* g z)
  (L:Pl ≃L[ℝ] Pl) :
  aa |av (L:Pl →ₗ[ℝ] Pl)| * ∫⁻ t in Ioo (-π) π,g (L !₂[cos t,sin t])= ∫⁻ t in Ioo (-π) π,g !₂[cos t,sin t]:=by
 have hl2:aa (bL 2)≠ 0:=by simpa using Real.log_pos (by norm_num:(1:ℝ)< 2)
 have hLs:Measurable fun z:Pl=> ‖L.symm z‖:=L.symm.continuous.measurable.norm
 have a1:=radial g hg hom (fun z=> ‖L.symm z‖) hLs (fun r z hr=> by simp [bR,aI hr])
  (fun z hz=> aW.2 (by simpa using hz))
 have a2:=radial (fun z=> g (L z)) (hg.comp L.continuous.measurable) (fun r z hr hz=> by simp only [map_smul];exact hom r _ hr (by simpa using hz))
  (fun z=> ‖z‖) measurable_norm (fun r z hr=> by simp [bR,aI hr]) (fun z hz=> aW.2 hz)
 have a3:=lin_cov L _ (hg.indicator (s:={z | 1≤ ‖L.symm z‖∧ ‖L.symm z‖< 2}) (by
  exact (bq an hLs).inter (measurableSet_lt hLs an))) univ MeasurableSet.univ
 rw [image_univ,L.surjective.range_eq,setLIntegral_univ,setLIntegral_univ,a1] at a3
 have a4:(fun x=> {z | 1≤ ‖L.symm z‖∧ ‖L.symm z‖< 2}.indicator g (L x))= {z:Pl | 1≤ ‖z‖∧ ‖z‖< 2}.indicator (fun z=> g (L z)):=by
  ext x;simp [indicator]
 rw [a4,a2,bO] at a3
 exact ((ENNReal.mul_right_inj hl2 au).1 a3).symm
def rt (z:Pl):Pl:=!₂[-z 1,z 0]
lemma rt_e (t:ℝ):rt (eV t)= nV t:=by simp [rt,eV,nV]
lemma rt_c:Continuous rt:=by
 refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i=> ?_);fin_cases i<;>simp<;>fun_prop
lemma rt_sm (r:ℝ) (z:Pl):rt (r• z)= r• rt z:=by ext i;fin_cases i<;>simp [rt]
lemma nsq (z:Pl):‖z‖^ 2= z 0^ 2+ z 1^ 2:=by rw [EuclideanSpace.norm_sq_eq];simp
lemma inn (z w:Pl):ap ℝ z w= z 0* w 0+ z 1* w 1:=by simp [PiLp.inner_apply];ring
lemma rt_n (z:Pl):‖rt z‖= ‖z‖:=by
 rw [← sq_eq_sq₀ (aJ _) (aJ _),nsq,nsq];simp [rt];ring
lemma eV_0 (t:ℝ):eV t≠ 0:=by rw [← aW,n_e];exact one_pos
lemma eV_pi (t:ℝ):eV (t+ π)= -eV t:=by ext i;fin_cases i<;>simp [eV]
lemma inn_e (t:ℝ):ap ℝ (eV t) (nV t)= 0:=by rw [inn];simp [eV,nV];ring
lemma meets (w:Pl) {z:Pl} (hz:z≠ 0) (R:ℝ):(∃ s:ℝ,‖w+ s• z‖≤ R)↔ |ap ℝ w (rt z)| ≤ R* ‖z‖:=by
 have hz':=aW.2 hz
 have key:∀ s:ℝ,ap ℝ (w+ s• z) (rt z)= ap ℝ w (rt z):=fun s=> by rw [inn,inn];simp [rt];ring
 constructor
 ·rintro ⟨s,hs⟩
  rw [← key s]
  refine (bC _ _).trans ?_
  rw [rt_n];gcongr
 ·intro h
  refine ⟨-(ap ℝ w z)/ ‖z‖^ 2,?_⟩
  have e:(‖w+ (-(ap ℝ w z)/ ‖z‖^ 2)• z‖* ‖z‖)^ 2= |ap ℝ w (rt z)| ^ 2:=by
   have h2:z 0^ 2+ z 1^ 2≠ 0:=by rw [← nsq];positivity
   rw [cO,nsq,nsq,sq_abs,inn,inn];simp [rt];field_simp;ring
  have:=(sq_eq_sq₀ (by positivity) (al _)).1 e
  rw [← this] at h;exact le_of_mul_le_mul_right h hz'
lemma half {F:ℝ→ ENNReal} (hF:∀ t,F (t+ π)= F t):∫⁻ t in Ioo (-π) π,F t= 2* ∫⁻ t in Ico 0 π,F t:=by
 have h1:∫⁻ t in Ioo (-π) π,F t= ∫⁻ t in Ico (-π) π,F t:=setLIntegral_congr Ioo_ae_eq_Ico
 have h2:∫⁻ t in Ico (-π) 0,F t= ∫⁻ t in Ico 0 π,F t:=by
  have:=(measurePreserving_add_right (aE:dr ℝ) π).setLIntegral_comp_preimage_emb
   (measurableEmbedding_addRight π) F (Ico 0 π)
  simp only [hF] at this
  rw [← this];simp
 rw [h1,← Ico_union_Ico_eq_Ico (b:=(0:ℝ)) (by linarith [bI]) bI.le,
  lintegral_union co (by rw [Set.disjoint_left];intro x h h';exact absurd h.2 (not_lt.2 h'.1)),h2,two_mul]
lemma C2h {g:Pl→ ENNReal} (hg:Measurable g) (hom:∀ (r:ℝ) (z:Pl),0< r→ z≠ 0→ g (r• z)= aa (r^ (-2:ℤ))* g z)
  (hev:∀ z,z≠ 0→ g (-z)= g z) (L:Pl ≃L[ℝ] Pl) :
  aa |av (L:Pl →ₗ[ℝ] Pl)| * ∫⁻ t in Ico 0 π,g (L (eV t))= ∫⁻ t in Ico 0 π,g (eV t):=by
 have h:=C2 g hg hom L
 change _* ∫⁻ t in Ioo (-π) π,g (L (eV t))= ∫⁻ t in Ioo (-π) π,g (eV t) at h
 rw [half (fun t=> by rw [eV_pi,map_neg,hev _ (by simpa using eV_0 t)]),half (fun t=> by rw [eV_pi,hev _ (eV_0 t)]),bO] at h
 exact (ENNReal.mul_right_inj two_ne_zero ENNReal.ofNat_ne_top).1 h
lemma phi_sm (f:ℝ→ ℝ→ ℝ) {r:ℝ} (hr:0< r) (p:ℝ) (ν:Pl):phi f (r* p) (r• ν)= r^ (-3:ℤ)* phi f p ν:=by
 have h1:angle (r• ν)= angle ν:=by
  unfold angle;rw [← Complex.arg_real_mul ⟨ν 1,-ν 0⟩ hr];congr 1;apply Complex.ext<;>simp
 unfold phi;rw [h1,bR,aY hr.le,mul_zpow,mul_div_mul_left _ _ hr.ne',aL]
lemma phi_neg {f:ℝ→ ℝ→ ℝ} (hf:LL f) (p:ℝ) {ν:Pl} (hν:ν≠ 0):phi f (-p) (-ν)= phi f p ν:=by
 unfold phi;rw [norm_neg,neg_div];congr 1
 set c:ℂ:=⟨ν 1,-ν 0⟩ with hc
 have h1:angle (-ν)= Complex.arg (-c):=by unfold angle;congr 1
 have h2:angle ν= Complex.arg c:=rfl
 have h':∀ q a,f (-q) (a- π)= f q a:=fun q a=> by have:=hf.even (-q) (a- π);rw [neg_neg,sub_add_cancel] at this;exact this.symm
 rw [h1,h2]
 rcases lt_trichotomy c.im 0 with h | h | h
 ·rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg h,hf.even]
 ·have h0:c.re≠ 0:=by
   intro h0;apply hν;ext i;fin_cases i
   ·simpa [hc] using h
   ·simpa [hc] using h0
  rcases lt_or_gt_of_ne h0 with h3 | h3
  ·rw [Complex.arg_neg_eq_arg_sub_pi_iff.2 (Or.inr ⟨h,h3⟩),h']
  ·rw [Complex.arg_neg_eq_arg_add_pi_iff.2 (Or.inr ⟨h,h3⟩),hf.even]
 ·rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos h,h']
lemma phi_n (f:ℝ→ ℝ→ ℝ) (p:ℝ) {t:ℝ} (ht:t∈ Ico 0 π):phi f p (nV t)= f p t:=by
 have h1:angle (nV t)= t:=by
  have:=Complex.arg_cos_add_sin_mul_I (θ:=t) ⟨by linarith [ht.1,bI],ht.2.le⟩
  refine Eq.trans ?_ this;unfold angle;congr 1
  apply Complex.ext<;>simp [nV,Complex.cos_ofReal_re,Complex.sin_ofReal_re,Complex.cos_ofReal_im,Complex.sin_ofReal_im]
 unfold phi;rw [h1,← rt_e,rt_n,n_e];simp
lemma phi_m {f:ℝ→ ℝ→ ℝ} (hf:LL f):Measurable fun q:ℝ × Pl=> phi f q.1 q.2:=by
 have h1:Measurable angle:=Complex.measurable_arg.comp (by
  have:(fun ν:Pl=> (⟨ν 1,-ν 0⟩:ℂ))= fun ν=> ((ν 1:ℝ):ℂ)+ ((-ν 0:ℝ):ℂ)* Complex.I:=by
   ext ν;apply Complex.ext<;>simp
  rw [this];exact (by fun_prop:Continuous _).measurable)
 exact (ba.norm.pow_const _).mul (hf.cont.measurable.comp ((bh.div ba.norm).prodMk (h1.comp ba)))
lemma det2 (L:Pl ≃L[ℝ] Pl) (z w:Pl):ap ℝ (L z) (rt (L w))= av (L:Pl →ₗ[ℝ] Pl)* ap ℝ z (rt w):=by
 have e:∀ z:Pl,L z= z 0• L (EuclideanSpace.single 0 1)+ z 1• L (EuclideanSpace.single 1 1):=fun z=> by
  rw [← map_smul,← map_smul,← map_add];congr 1;ext i;fin_cases i<;>simp
 rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,Matrix.det_fin_two,e z,e w,inn,inn]
 simp [LinearMap.toMatrix_apply,rt];ring
lemma adj {L:Pl ≃L[ℝ] Pl} (hd:av (L:Pl →ₗ[ℝ] Pl)≠ 0) (t:ℝ) :
  aF (L.symm:Pl →L[ℝ] Pl) (nV t)= (av (L:Pl →ₗ[ℝ] Pl))⁻¹• rt (L (eV t)):=by
 refine ext_inner_left ℝ fun w=> ?_
 rw [dc,inner_smul_right]
 have:=det2 L (L.symm w) (eV t)
 rw [L.apply_symm_apply,rt_e] at this
 rw [this,inv_mul_cancel_left₀ hd];rfl
lemma pullA (f:ℝ→ ℝ→ ℝ) {L:Pl ≃L[ℝ] Pl} {S:ℝ} (hS:0< S) (hd:av (L:Pl →ₗ[ℝ] Pl)= S^ 2) (x:Pl) (t:ℝ) :
  A (pull L f) x t= S^ 3* phi f (ap ℝ (L x) (rt (L (eV t)))) (rt (L (eV t))):=by
 have h2:0< S^ 2:=by positivity
 have e1:ap ℝ x (nV t)= (S^ 2)⁻¹* ap ℝ (L x) (rt (L (eV t))):=by
  rw [det2,hd,rt_e,inv_mul_cancel_left₀ h2.ne']
 have e2:(S^ 2)^ (-(3/2):ℝ)= (S^ 3)⁻¹:=by
  rw [← aQ S 2,← bk hS.le,← aQ S 3,← di hS.le];congr 1;norm_num
 unfold A pull
 rw [adj (by rw [hd];exact h2.ne'),hd,e1,phi_sm f (inv_pos.2 h2),aI h2,e2,← aL]
 congr 1;field_simp
lemma lcoord (t:ℝ):∃ e:ℝ × ℝ ≃ᵐ Pl,MeasurePreserving e aE aE∧ ∀ q,e q= q.1• nV t+ q.2• eV t:=by
 have ho:Orthonormal ℝ ![nV t,eV t]:=by
  rw [orthonormal_iff_ite];intro i j
  have h1:=bH t
  fin_cases i<;>fin_cases j
  ·change ap ℝ (nV t) (nV t)= (1:ℝ);rw [inn];simp [nV];linarith
  ·change ap ℝ (nV t) (eV t)= (0:ℝ);rw [inn];simp [nV,eV];ring
  ·change ap ℝ (eV t) (nV t)= (0:ℝ);rw [inn];simp [nV,eV];ring
  ·change ap ℝ (eV t) (eV t)= (1:ℝ);rw [inn];simp [eV];linarith
 let b:OrthonormalBasis (Fin 2) ℝ Pl:=OrthonormalBasis.mk ho (ho.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)).ge
 refine ⟨((MeasurableEquiv.finTwoArrow (α:=ℝ)).symm.trans (MeasurableEquiv.toLp 2 (Fin 2→ ℝ))).trans b.repr.symm.toMeasurableEquiv,?_,fun q=> ?_⟩
 ·exact (b.measurePreserving_repr_symm.comp (PiLp.volume_preserving_toLp (Fin 2))).comp ((volume_preserving_finTwoArrow ℝ).symm)
 ·change b.repr.symm (WithLp.toLp 2 ((MeasurableEquiv.finTwoArrow (α:=ℝ)).symm q))= _
  rw [← b.sum_repr (b.repr.symm _),Fin.sum_univ_two]
  simp [b,MeasurableEquiv.finTwoArrow]
lemma LL.fm {f:ℝ→ ℝ→ ℝ} (hf:LL f):Measurable fun q:ℝ × ℝ=> aa (f q.1 q.2):=hf.cont.measurable.ennreal_ofReal
lemma ipm:Measurable fun q:Pl × ℝ=> (ap ℝ q.1 (nV q.2):ℝ):=(cF.inner (nV_c.comp bt)).measurable
lemma im (t:ℝ):Measurable fun z:Pl=> (ap ℝ z (nV t):ℝ):=(continuous_id.inner a7).measurable
lemma LL.Am {f:ℝ→ ℝ→ ℝ} (hf:LL f):Measurable fun q:Pl × ℝ=> aa (A f q.1 q.2):=
 hf.fm.comp (ipm.prodMk ba)
lemma inn_ne (p s t t':ℝ):ap ℝ (p• nV t+ s• eV t:Pl) (nV t')= p* cos (t- t')+ s* sin (t- t'):=by
 rw [inn,cos_sub,sin_sub];simp [nV,eV];ring
lemma mu_l {f:ℝ→ ℝ→ ℝ} (hf:LL f) {g:ℝ × ℝ→ ENNReal} (hg:Measurable g) :
  ∫⁻ l,g l ∂(mu f)= ∫⁻ t in Ico 0 π,∫⁻ p,g (p,t)* aa (f p t):=by
 unfold mu
 rw [lintegral_withDensity_eq_lintegral_mul _ hf.fm hg,lintegral_prod_symm _ (hf.fm.mul hg).aemeasurable]
 simp only [Pi.mul_apply,bS]
lemma lco (t:ℝ) {g:Pl→ ENNReal} (hg:Measurable g):∫⁻ z,g z= ∫⁻ p:ℝ,∫⁻ s:ℝ,g (p• nV t+ s• eV t):=by
 obtain ⟨e,h1,h2⟩:=lcoord t
 rw [← h1.lintegral_comp hg,Measure.volume_eq_prod,lintegral_prod (fun a=> g (e a)) (hg.comp h1.measurable).aemeasurable]
 simp only [h2]
lemma aff {σ:ℝ} (hσ:σ≠ 0) (c:ℝ) {g:ℝ→ ENNReal} (hg:Measurable g) :
  ∫⁻ q,g q= aa |σ| * ∫⁻ r,g (c+ r* σ):=by
 have h:∫⁻ r,g (c+ r* σ)= ∫⁻ q,g (c+ q) ∂(Measure.map (·* σ) aE):=
  (lintegral_map (f:=fun q=> g (c+ q)) (by fun_prop) (measurable_mul_const σ)).symm
 rw [h,Real.map_volume_mul_right hσ,lintegral_smul_measure,lintegral_add_left_eq_self,smul_eq_mul,← aL,
  ← ad (al _),← bc,mul_inv_cancel₀ hσ];simp
lemma wp3_chord {f:ℝ→ ℝ→ ℝ} (hf:LL f) (u:Pl→ ENNReal) (hu:Measurable u)
  (w:ℝ × ℝ→ ENNReal) (hw:Measurable w) :
  ∫⁻ z,∫⁻ t in Ico 0 π,u z* w (ap ℝ z (nV t),t)* aa (A f z t)
   = ∫⁻ l,w l* (∫⁻ s:ℝ,u (l.1• nV l.2+ s• eV l.2)) ∂(mu f):=by
 have m1:Measurable fun q:(ℝ × ℝ) × ℝ=> u (q.1.1• nV q.1.2+ q.2• eV q.1.2):=by
  have:=nV_c;have:=eV_c;exact hu.comp (by fun_prop:Continuous _).measurable
 have m2:Measurable fun q:Pl × ℝ=> u q.1* w (ap ℝ q.1 (nV q.2),q.2)* aa (A f q.1 q.2):=
  ((hu.comp bh).mul (hw.comp (ipm.prodMk ba))).mul hf.Am
 rw [bA m2.aemeasurable,mu_l hf (g:=fun l=> w l* ∫⁻ s:ℝ,u (l.1• nV l.2+ s• eV l.2)) (hw.mul m1.lintegral_prod_right')]
 refine aB fun t=> ?_
 rw [lco t (g:=fun x=> u x* w (ap ℝ x (nV t),t)* aa (A f x t)) (m2.comp measurable_prodMk_right)]
 refine aB fun p=> ?_
 simp only [A,inn_ne,sub_self,cos_zero,sin_zero,bW,mul_zero,add_zero]
 have m3:Measurable fun s:ℝ=> u (p• nV t+ s• eV t):=hu.comp (by fun_prop)
 rw [bl _ (m3.mul_const _),bl _ m3]
 ring
lemma inter {f:ℝ→ ℝ→ ℝ} (hf:LL f) {H:(ℝ × ℝ) × (ℝ × ℝ)→ ENNReal} (hH:Measurable H) :
  ∫⁻ l,∫⁻ l',H (l,l') ∂(mu f) ∂(mu f)= ∫⁻ z,∫⁻ s in Ico 0 π,∫⁻ t in Ico 0 π,
   H ((ap ℝ z (nV s),s),(ap ℝ z (nV t),t))* (aa |sin (s- t)| *
    (aa (A f z s)* aa (A f z t))):=by
 have fm:=hf.fm
 have:SFinite (mu f):=by unfold mu;infer_instance
 let K:(ℝ × ℝ) × (ℝ × ℝ)→ ENNReal:=fun q=> H q* (aa (f q.1.1 q.1.2)* aa (f q.2.1 q.2.2))
 have hK:Measurable K:=by
  exact  hH.mul ((fm.comp bh).mul (fm.comp ba))
 have a1:∫⁻ l,∫⁻ l',H (l,l') ∂(mu f) ∂(mu f)= ∫⁻ s in Ico 0 π,∫⁻ p,∫⁻ t in Ico 0 π,∫⁻ q,K ((p,s),(q,t)):=by
  rw [mu_l hf hH.lintegral_prod_right']
  refine aB fun s=> aB fun p=> ?_
  rw [mu_l hf (g:=fun l'=> H ((p,s),l')) (hH.comp measurable_prodMk_left),← bl _ (by
   exact ((hH.comp measurable_prodMk_left).mul fm |>.comp measurable_swap).lintegral_prod_right' )]
  refine aB fun t=> ?_
  rw [← bl _ (by exact (hH.comp measurable_prodMk_left).mul fm |>.comp measurable_prodMk_right)]
  refine aB fun q=> ?_
  simp only [K];ring
 rw [a1]
 have Kd:∀ q,K q= H q* (aa (f q.1.1 q.1.2)* aa (f q.2.1 q.2.2)):=fun _=> rfl
 clear_value K
 have hz:Measurable fun q:(Pl × ℝ) × ℝ=> K ((ap ℝ q.1.1 (nV q.1.2),q.1.2),(ap ℝ q.1.1 (nV q.2),q.2))* aa |sin (q.1.2- q.2)|:=by
  refine Measurable.mul (hK.comp (Measurable.prodMk (Measurable.prodMk (ipm.comp bh) (by fun_prop)) (Measurable.prodMk ?_ (by fun_prop)))) (by fun_prop)
  exact ipm.comp (g:=fun q:Pl × ℝ=> ap ℝ q.1 (nV q.2)) (f:=fun q:(Pl × ℝ) × ℝ=> (q.1.1,q.2)) (by fun_prop)
 have a2:∀ s∈ Ico 0 π,∫⁻ p,∫⁻ t in Ico 0 π,∫⁻ q,K ((p,s),(q,t))= ∫⁻ z,∫⁻ t in Ico 0 π,
   K ((ap ℝ z (nV s),s),(ap ℝ z (nV t),t))* aa |sin (s- t)|:=by
  intro s hs
  refine (bA (by
   have:Measurable fun q:(ℝ × ℝ) × ℝ=> K ((q.1.1,s),(q.2,q.1.2)):=hK.comp (by fun_prop)
   exact this.lintegral_prod_right'.aemeasurable)).trans (Eq.trans ?_ (bA (by
   exact (hz.comp (f:=fun q:Pl × ℝ=> ((q.1,s),q.2)) (by fun_prop)).aemeasurable)).symm)
  refine lintegral_congr_ae ?_
  have hne:∀ᵐ t ∂(aE.restrict (Ico 0 π)),t≠ s:=ae_restrict_of_ae (Measure.ae_ne aE s)
  filter_upwards [hne,bK co] with t h1 h2
  have hσ:sin (s- t)≠ 0:=by
   rw [Ne,sin_eq_zero_iff_of_lt_of_lt (by linarith [hs.1,h2.2]) (by linarith [hs.2,h2.1]),sub_eq_zero];exact h1.symm
  have hg:Measurable fun z:Pl=> K ((ap ℝ z (nV s),s),(ap ℝ z (nV t),t)):=
   hK.comp (((im s).prodMk an).prodMk ((im t).prodMk an))
  have m:Measurable fun p:ℝ=> ∫⁻ r:ℝ,K ((ap ℝ (p• nV s+ r• eV s:Pl) (nV s),s),(ap ℝ (p• nV s+ r• eV s:Pl) (nV t),t)):=
   cU (f:=fun q:ℝ × ℝ=> K ((ap ℝ (q.1• nV s+ q.2• eV s:Pl) (nV s),s),(ap ℝ (q.1• nV s+ q.2• eV s:Pl) (nV t),t)))
    (hg.comp (by fun_prop:Measurable fun q:ℝ × ℝ=> (q.1• nV s+ q.2• eV s:Pl)))
  rw [bl _ hg,lco s (g:=fun z:Pl=> K ((ap ℝ z (nV s),s),(ap ℝ z (nV t),t))) hg,bS,← ay _ m]
  refine aB fun p=> ?_
  rw [aff hσ (p* cos (s- t)) (g:=fun q=> K ((p,s),(q,t))) (hK.comp (by fun_prop))]
  simp only [inn_ne,sub_self,cos_zero,sin_zero,bW,mul_zero,add_zero]
 rw [cG co a2,bA (by
  exact ((hz.comp (f:=fun q:(ℝ × Pl) × ℝ=> ((q.1.2,q.1.1),q.2)) (by fun_prop)).lintegral_prod_right').aemeasurable)]
 refine aB fun z=> aB fun s=> aB fun t=> ?_
 simp only [Kd,A];ring
lemma P_co (w:ℝ→ ℝ) (hw:Continuous w):Continuous (P w):=
 aD (by fun_prop) _ _
lemma BBe {a b:ℝ→ ℝ} (ha:Continuous a) (hb:Continuous b) (pa:∀ t,0< a t) (pb:∀ t,0< b t) :
  ∫⁻ s in Ico 0 π,∫⁻ t in Ico 0 π,aa |sin (s- t)| * (aa (a s)* aa (b t))= aa (BB a b):=by
 have k:∀ {g:ℝ→ ℝ},Continuous g→ (∀ t,0≤ g t)→ ∫⁻ t in Ico 0 π,aa (g t)= aa (∫ t in (0:ℝ)..π,g t):=by
  intro g hg h0
  rw [aS bI.le,setLIntegral_congr Ico_ae_eq_Ioc,aH
   ((hg.intervalIntegrable _ _).1) (aX _ h0)]
 have hP:∀ s,0≤ P b s:=fun s=> de bI.le fun t _=> aV (al _) (pb t).le
 unfold BB
 rw [← k (g:=fun s=> a s* P b s) (ha.mul (P_co b hb)) fun s=> aV (pa s).le (hP s)]
 refine aB fun s=> ?_
 rw [ad (pa s).le,P,← k (by fun_prop) (fun t=> aV (al _) (pb t).le),← ay _ (by fun_prop)]
 refine aB fun t=> ?_
 rw [ad (al _)];ring
lemma LL1.u {f:ℝ→ ℝ→ ℝ} (hf:LL1 f) (z:Pl):∫⁻ s in Ico 0 π,∫⁻ t in Ico 0 π,aa |sin (s- t)| *
  (aa (A f z s)* aa (A f z t))= 1:=by
 rw [BBe (hf.Ac z) (hf.Ac z) (fun _=> hf.pos _ _) fun _=> hf.pos _ _,hf.unit,ENNReal.ofReal_one]
lemma wp3_inter {f:ℝ→ ℝ→ ℝ} (hf:LL1 f) (X:Set ((ℝ × ℝ) × (ℝ × ℝ))) (hX:MeasurableSet X)
  (E:Set Pl) (hE:MeasurableSet E)
  (h:∀ l∈ X,∀ z:Pl,ap ℝ z (nV l.1.2)= l.1.1→ ap ℝ z (nV l.2.2)= l.2.1→ z∈ E) :
  ((mu f).prod (mu f)) X≤ aE E:=by
 have:SFinite (mu f):=by unfold mu;infer_instance
 rw [← bw hX,lintegral_prod _ (bZ.indicator hX).aemeasurable,inter hf.toLL (bZ.indicator hX),
  ← bw hE]
 refine ah fun z=> ?_
 by_cases hz:z∈ E
 ·rw [ag hz,Pi.one_apply,← hf.u z]
  exact ah fun s=> ah fun t=> bv du (indicator_le_self' (by simp) _)
 ·rw [ai hz]
  refine bz ?_
  simp only [ai (fun hx=> hz (h ((ap ℝ z (nV _),_),(ap ℝ z (nV _),_)) hx z rfl rfl)),zero_mul,lintegral_zero]
lemma inter_ge {f:ℝ→ ℝ→ ℝ} (hf:LL1 f) (X:Set (ℝ × ℝ)) (hX:MeasurableSet X) (E:Set Pl) (hE:MeasurableSet E)
  (h:∀ z∈ E,∀ t,(ap ℝ z (nV t),t)∈ X):aE E≤ mu f X^ 2:=by
 have h1:=inter hf.toLL (H:=fun q=> X.indicator 1 q.1* X.indicator 1 q.2)
  (((bZ.indicator hX).comp bh).mul ((bZ.indicator hX).comp ba))
 have h2:∫⁻ l,∫⁻ l',X.indicator (1:ℝ × ℝ→ ENNReal) l* X.indicator 1 l' ∂(mu f) ∂(mu f)= mu f X^ 2:=by
  simp_rw [ay _ (bZ.indicator hX),bl _ (bZ.indicator hX),bw hX,sq]
 simp only at h1
 rw [← h2,h1,← bw hE]
 refine ah fun z=> ?_
 by_cases hz:z∈ E
 ·rw [ag hz,Pi.one_apply,← hf.u z]
  simp only [ag (h z hz _),Pi.one_apply,dh,le_refl]
 ·rw [ai hz];exact du
lemma nV_ang (ν:Pl):‖ν‖• nV (angle ν)= ν:=by
 have h:‖(⟨ν 1,-ν 0⟩:ℂ)‖= ‖ν‖:=by
  rw [← sq_eq_sq₀ (aJ _) (aJ _),nsq,← Complex.normSq_eq_norm_sq,Complex.normSq_mk];ring
 have h1:=Complex.norm_mul_cos_arg ⟨ν 1,-ν 0⟩;have h2:=Complex.norm_mul_sin_arg ⟨ν 1,-ν 0⟩
 rw [h] at h1 h2
 ext i;fin_cases i
 ·simp [nV,angle,h2]
 ·simp [nV,angle,h1]
lemma phi_ab {f:ℝ→ ℝ→ ℝ} (hf:LL f) {r:ℝ} (hr:r≠ 0) (p:ℝ) {ν:Pl} (hν:ν≠ 0):phi f (r* p) (r• ν)= |r| ^ (-3:ℤ)* phi f p ν:=by
 rcases lt_or_gt_of_ne hr with h | h
 ·rw [abs_of_neg h,← phi_sm f (neg_pos.2 h),neg_mul,neg_smul,phi_neg hf _ (smul_ne_zero hr hν)]
 ·rw [aI h,phi_sm f h]
lemma phi_c {f:ℝ→ ℝ→ ℝ} (hf:LL f) (p:ℝ) {ν:Pl} (hν:ν≠ 0):ContinuousAt (fun q:ℝ × Pl=> phi f q.1 q.2) (p,ν):=by
 have cc:Continuous fun ν:Pl=> (⟨ν 1,-ν 0⟩:ℂ):=by
  have:(fun ν:Pl=> (⟨ν 1,-ν 0⟩:ℂ))= fun ν=> ((ν 1:ℝ):ℂ)+ ((-ν 0:ℝ):ℂ)* Complex.I:=by
   ext ν;apply Complex.ext<;>simp
  rw [this];fun_prop
 have k:∀ (p:ℝ) {ν:Pl},ν≠ 0→ (⟨ν 1,-ν 0⟩:ℂ)∈ Complex.slitPlane→ ContinuousAt (fun q:ℝ × Pl=> phi f q.1 q.2) (p,ν):=by
  intro p ν hν h
  have h1:ContinuousAt (fun q:ℝ × Pl=> angle q.2) (p,ν):=
   (Complex.continuousAt_arg h).comp (f:=fun q:ℝ × Pl=> (⟨q.2 1,-q.2 0⟩:ℂ)) (cc.comp bt).continuousAt
  have h2:ContinuousAt (fun q:ℝ × Pl=> ‖q.2‖) (p,ν):=by fun_prop
  have h3:=norm_ne_zero_iff.2 hν
  exact (h2.zpow₀ _ (.inl h3)).mul (hf.cont.continuousAt.comp (f:=fun q:ℝ × Pl=> (q.1/ ‖q.2‖,angle q.2)) ((continuousAt_fst.div h2 h3).prodMk h1))
 by_cases h:(⟨ν 1,-ν 0⟩:ℂ)∈ Complex.slitPlane
 ·exact k p hν h
 ·have h1:=k (-p) (neg_ne_zero.2 hν) (by
   rw [Complex.mem_slitPlane_iff,not_or,not_lt,not_not] at h
   rw [Complex.mem_slitPlane_iff];left
   simp only [PiLp.neg_apply,neg_pos] at h ⊢
   refine lt_of_le_of_ne h.1 fun h0=> hν ?_
   ext i;fin_cases i
   ·simpa using h.2
   ·simpa using h0)
  have h2:=h1.comp (f:=fun q:ℝ × Pl=> (-q.1,-q.2)) (x:=(p,ν)) (by fun_prop)
  refine h2.congr ?_
  filter_upwards [(continuousAt_snd (p:=(p,ν))).eventually_ne hν] with q hq
  exact phi_neg hf _ hq
lemma dne (L:Pl ≃L[ℝ] Pl):av (L:Pl →ₗ[ℝ] Pl)≠ 0:=(LinearEquiv.isUnit_det' L.toLinearEquiv).ne_zero
lemma adj0 (L:Pl ≃L[ℝ] Pl) (t:ℝ):aF (L.symm:Pl →L[ℝ] Pl) (nV t)≠ 0:=by
 rw [adj (dne L)]
 refine smul_ne_zero (inv_ne_zero (dne L)) ?_
 rw [← aW,rt_n,aW];simpa using eV_0 t
lemma phi_pos {f:ℝ→ ℝ→ ℝ} (hf:LL f) (p:ℝ) {ν:Pl} (hν:ν≠ 0):0< phi f p ν:=
 mul_pos (zpow_pos (aW.2 hν) _) (hf.pos _ _)
lemma nV_pi (t:ℝ):nV (t+ π)= -nV t:=by ext i;fin_cases i<;>simp [nV]
lemma pull_LL {f:ℝ→ ℝ→ ℝ} (hf:LL f) (L:Pl ≃L[ℝ] Pl):LL (pull L f) where
 cont:=dB.2 fun q=> continuousAt_const.mul
  ((phi_c hf q.1 (adj0 L q.2)).comp (f:=fun q:ℝ × ℝ=> (q.1,aF (L.symm:Pl →L[ℝ] Pl) (nV q.2))) (by
   have:=nV_c;fun_prop))
 pos p t:=mul_pos (Real.rpow_pos_of_pos (abs_pos.2 (dne L)) _) (phi_pos hf p (adj0 L t))
 even p t:=by unfold pull;rw [nV_pi,map_neg,phi_neg hf _ (adj0 L t)]
lemma sq_det (L:Pl ≃L[ℝ] Pl):∃ S:ℝ,0< S∧ |av (L:Pl →ₗ[ℝ] Pl)| = S^ 2:=
 ⟨√|av (L:Pl →ₗ[ℝ] Pl)|,Real.sqrt_pos.2 (abs_pos.2 (dne L)),(Real.sq_sqrt (al _)).symm⟩
lemma S3 {S:ℝ} (hS:0< S):(S^ 2)^ (-(3/2):ℝ)= (S^ 3)⁻¹:=by
 rw [← aQ S 2,← bk hS.le,← aQ S 3,← di hS.le];congr 1;norm_num
lemma rtL0 (L:Pl ≃L[ℝ] Pl) (t:ℝ):rt (L (eV t))≠ 0:=by
 rw [← aW,rt_n,aW];simpa using eV_0 t
lemma pull_f {f:ℝ→ ℝ→ ℝ} (hf:LL f) {L:Pl ≃L[ℝ] Pl} {S:ℝ} (hS:0< S) (hd:|av (L:Pl →ₗ[ℝ] Pl)| = S^ 2) (p t:ℝ) :
  pull L f p t= S^ 3* phi f (av (L:Pl →ₗ[ℝ] Pl)* p) (rt (L (eV t))):=by
 have h:p= (av (L:Pl →ₗ[ℝ] Pl))⁻¹* (av (L:Pl →ₗ[ℝ] Pl)* p):=by rw [inv_mul_cancel_left₀ (dne L)]
 unfold pull
 rw [adj (dne L)];conv_lhs=> rw [h]
 rw [phi_ab hf (inv_ne_zero (dne L)) _ (rtL0 L t),hd,abs_inv,hd,S3 hS,← aL]
 congr 1;simp only [zpow_neg,inv_zpow,inv_inv];norm_cast;field_simp
lemma pull_A {f:ℝ→ ℝ→ ℝ} (hf:LL f) {L:Pl ≃L[ℝ] Pl} {S:ℝ} (hS:0< S) (hd:|av (L:Pl →ₗ[ℝ] Pl)| = S^ 2) (x:Pl) (t:ℝ) :
  A (pull L f) x t= S^ 3* phi f (ap ℝ (L x) (rt (L (eV t)))) (rt (L (eV t))):=by
 unfold A;rw [pull_f hf hS hd,det2,rt_e]
def ps (f:ℝ→ ℝ→ ℝ) (x w:Pl):ENNReal:=aa (phi f (ap ℝ x (rt w)) (rt w))
lemma ps_m {f:ℝ→ ℝ→ ℝ} (hf:LL f) (x:Pl):Measurable (ps f x):=
 ((phi_m hf).comp ((a7.inner rt_c).measurable.prodMk rt_c.measurable)).ennreal_ofReal
lemma rt0 {z:Pl} (hz:z≠ 0):rt z≠ 0:=by rw [← aW,rt_n];exact aW.2 hz
lemma rt_neg (z:Pl):rt (-z)= -rt z:=by simpa using rt_sm (-1) z
lemma ps_n {f:ℝ→ ℝ→ ℝ} (hf:LL f) (x:Pl) {z:Pl} (hz:z≠ 0):ps f x (-z)= ps f x z:=by
 unfold ps;rw [rt_neg,inner_neg_right,phi_neg hf _ (rt0 hz)]
lemma ps_s (f:ℝ→ ℝ→ ℝ) (x:Pl) {r:ℝ} (hr:0< r) (z:Pl):ps f x (r• z)= aa (r^ (-3:ℤ))* ps f x z:=by
 unfold ps;rw [rt_sm,inner_smul_right,phi_sm f hr,ad (by positivity)]
lemma r12 {r:ℝ} (hr:0< r):aa r* aa (r^ (-3:ℤ))= aa (r^ (-2:ℤ)):=by
 rw [← ad hr.le];congr 1;simp only [zpow_neg];field_simp
def pQ (f:ℝ→ ℝ→ ℝ) (y w:Pl):ENNReal:=∫⁻ t in Ico 0 π,aa |ap ℝ w (nV t)| * ps f y (eV t)
lemma pQ1 {f:ℝ→ ℝ→ ℝ} (hf:LL f) (y:Pl) {L:Pl ≃L[ℝ] Pl} {S:ℝ} (hd:|av (L:Pl →ₗ[ℝ] Pl)| = S^ 2) (w:Pl) :
  aa (S^ 2)* ∫⁻ t in Ico 0 π,aa |ap ℝ w (rt (L (eV t)))| * ps f y (L (eV t))= pQ f y w:=by
 have m0:Measurable fun z:Pl=> aa |ap ℝ w (rt z)| * ps f y z:=
  (((a7.inner rt_c).abs.measurable).ennreal_ofReal).mul (ps_m hf y)
 have:=C2h m0 (fun r z hr _=> by
   rw [rt_sm,inner_smul_right,bc,aI hr,ad hr.le,ps_s f _ hr,← r12 hr];ring)
  (fun z hz=> by rw [rt_neg,inner_neg_right,dC,ps_n hf _ hz]) L
 simp only [rt_e] at this;rw [pQ,← this,hd]
lemma pQ2 {f:ℝ→ ℝ→ ℝ} (hf:LL f) (x y:Pl) (L:Pl ≃L[ℝ] Pl) :
  aa |av (L:Pl →ₗ[ℝ] Pl)| * ∫⁻ t in Ico 0 π,ps f x (L (eV t))* pQ f y (L (eV t)) =
   ∫⁻ t in Ico 0 π,ps f x (eV t)* pQ f y (eV t):=by
 have m:Measurable fun q:Pl × ℝ=> aa |ap ℝ q.1 (nV q.2)| * ps f y (eV q.2):=
  ((continuous_abs.measurable.comp ipm).ennreal_ofReal).mul ((ps_m hf y).comp (eV_c.measurable.comp ba))
 have mQ:Measurable (pQ f y):=m.lintegral_prod_right'
 refine C2h (g:=fun z=> ps f x z* pQ f y z) ((ps_m hf x).mul mQ) (fun r z hr _=> ?_) (fun z hz=> ?_) L
 ·have:pQ f y (r• z)= aa r* pQ f y z:=by
   unfold pQ;rw [← aq _ _ au]
   simp only [cA,bc,conj_trivial,aI hr,ad hr.le,aL]
  rw [this,ps_s f _ hr,← r12 hr];ring
 ·simp only [ps_n hf _ hz,pQ,inner_neg_left,dC]
lemma pull_BB {f:ℝ→ ℝ→ ℝ} (hf:LL f) (L:Pl ≃L[ℝ] Pl) (x y:Pl) :
  BB (A (pull L f) x) (A (pull L f) y)= BB (A f (L x)) (A f (L y)):=by
 obtain ⟨S,hS,hd⟩:=sq_det L
 have hf':=pull_LL hf L
 have nn:∀ {g:ℝ→ ℝ→ ℝ},LL g→ ∀ x y,0≤ BB (A g x) (A g y):=fun {g} hg x y =>
  de bI.le fun t _=> aV (hg.pos _ _).le
   (de bI.le fun s _=> aV (al _) (hg.pos _ _).le)
 rw [← ENNReal.ofReal_eq_ofReal_iff (nn hf' x y) (nn hf _ _),← BBe (hf'.Ac x) (hf'.Ac y) (fun _=> hf'.pos _ _) fun _=> hf'.pos _ _,
  ← BBe (hf.Ac _) (hf.Ac _) (fun _=> hf.pos _ _) fun _=> hf.pos _ _]
 have b1:=pQ1 hf (L y) hd
 have b2:=pQ2 hf (L x) (L y) L
 rw [hd] at b2
 have e:∀ x,∀ t∈ Ico 0 π,ps f x (eV t)= aa (A f x t):=fun x t ht=> by unfold ps;rw [rt_e,phi_n f _ ht];rfl
 have e2:∀ s t,|sin (s- t)| = |ap ℝ (eV s) (nV t)|:=fun s t=> by rw [inn,sin_sub];simp [eV,nV];ring_nf
 have r1:∫⁻ s in Ico 0 π,ps f (L x) (eV s)* pQ f (L y) (eV s)= ∫⁻ s in Ico 0 π,∫⁻ t in Ico 0 π,aa |sin (s- t)| *
   (aa (A f (L x) s)* aa (A f (L y) t)):=by
  refine cG co fun s hs=> ?_
  simp only [pQ]
  rw [e _ s hs,← aq _ _ au]
  refine cG co fun t ht=> ?_
  simp only [e _ t ht,e2];ring
 rw [← r1,← b2,← aq _ _ au]
 refine aB fun s=> ?_
 rw [← b1,bO,← aL,← aq _ _ (by finiteness),
  ← aq _ _ (by unfold ps;finiteness)]
 refine aB fun t=> ?_
 have k:=det2 L (eV s) (eV t);rw [rt_e] at k
 rw [pull_A hf hS hd,pull_A hf hS hd,e2,k,bc,hd,ad (by positivity),ad (by positivity),ad (by positivity)]
 change _* (_* ps f (L x) (L (eV s))* (_* ps f (L y) (L (eV t))))= _
 rw [show S^ 3= S^ 2* S by ring,ad (by positivity),show S^ 2= S* S by ring,ad hS.le];ring
lemma wp3_pull {f:ℝ→ ℝ→ ℝ} (hf:LL1 f) (L:Pl ≃L[ℝ] Pl):LL1 (pull L f) ∧
  ∀ h z,del (pull L f) h z= del f (L h) (L z):=
 ⟨⟨pull_LL hf.toLL L,fun z=> by rw [pull_BB hf.toLL,hf.unit]⟩,fun h z=> by unfold del;rw [pull_BB hf.toLL,map_add]⟩
lemma wp3_comp {f:ℝ→ ℝ→ ℝ} (hf:LL f) (L K:Pl ≃L[ℝ] Pl):pull K (pull L f)= pull (K.trans L) f:=by
 ext p t
 have h0:=adj0 K t
 have e1:aF ((K.trans L).symm:Pl →L[ℝ] Pl) (nV t) =
   aF (L.symm:Pl →L[ℝ] Pl) (aF (K.symm:Pl →L[ℝ] Pl) (nV t)):=by
  rw [← ContinuousLinearMap.comp_apply,← ContinuousLinearMap.adjoint_comp];rfl
 have e2:av ((K.trans L:Pl ≃L[ℝ] Pl):Pl →ₗ[ℝ] Pl)= av (L:Pl →ₗ[ℝ] Pl)* av (K:Pl →ₗ[ℝ] Pl):=by
  rw [← LinearMap.det_comp];rfl
 unfold pull
 rw [e1,e2,bc,ck (al _) (al _)]
 set ν:=aF (K.symm:Pl →L[ℝ] Pl) (nV t)
 have hn:=aW.2 h0
 have e3:phi f p (aF (L.symm:Pl →L[ℝ] Pl) ν)= ‖ν‖^ (-3:ℤ) *
   phi f (p/ ‖ν‖) (aF (L.symm:Pl →L[ℝ] Pl) (nV (angle ν))):=by
  rw [← phi_sm f hn,mul_div_cancel₀ _ hn.ne',← map_smul,nV_ang]
 rw [e3];conv_lhs=> unfold phi
 unfold phi;ring
lemma mu_pull {f:ℝ→ ℝ→ ℝ} (hf:LL f) {L:Pl ≃L[ℝ] Pl} {S:ℝ} (hS:0< S) (hd:|av (L:Pl →ₗ[ℝ] Pl)| = S^ 2)
  {G:ℝ × Pl→ ENNReal} (hG:Measurable G) (hom:∀ r:ℝ,r≠ 0→ ∀ p ν,G (r* p,r• ν)= G (p,ν)) :
  aa S* ∫⁻ l,G (l.1,nV l.2) ∂(mu (pull L f))= ∫⁻ l,G (l.1,aF (L:Pl →L[ℝ] Pl) (nV l.2)) ∂(mu f):=by
 set T:=aF (L:Pl →L[ℝ] Pl) with hT
 have hL:=dne L
 have e1:∀ t,T (rt (L (eV t)))= av (L:Pl →ₗ[ℝ] Pl)• nV t:=fun t=> by
  have h1:=adj hL t
  have h2:T (aF (L.symm:Pl →L[ℝ] Pl) (nV t))= nV t:=by
   rw [hT,← ContinuousLinearMap.comp_apply,← ContinuousLinearMap.adjoint_comp]
   have:(L.symm:Pl →L[ℝ] Pl).comp (L:Pl →L[ℝ] Pl)= ContinuousLinearMap.id ℝ Pl:=by ext x;simp
   rw [this,ContinuousLinearMap.adjoint_id];rfl
  rw [h1,map_smul] at h2
  rw [← h2,smul_smul,mul_inv_cancel₀ hL,one_smul]
 have mF:Measurable fun q:ℝ × Pl=> G (q.1,T (rt q.2))* aa (phi f q.1 (rt q.2)):=
  (hG.comp (bh.prodMk ((T.continuous.comp rt_c).measurable.comp ba))).mul
   ((phi_m hf).comp (bh.prodMk (rt_c.measurable.comp ba))).ennreal_ofReal
 let h:Pl→ ENNReal:=fun z=> ∫⁻ p,G (p,T (rt z))* aa (phi f p (rt z))
 have mh:Measurable h:=(mF.comp measurable_swap).lintegral_prod_right'
 have c:=C2h mh (fun r z hr _=> by
  simp only [h]
  rw [aff hr.ne' 0 (g:=fun p=> G (p,T (rt (r• z)))* aa (phi f p (rt (r• z)))) (mF.comp measurable_prodMk_right),aI hr,
   ← r12 hr,aL]
  congr 1;rw [← aq _ _ au];refine aB fun p=> ?_
  rw [zero_add,bS p,rt_sm,map_smul,hom r hr.ne',phi_sm f hr,ad (by positivity)];ring) (fun z hz=> by
  simp only [h]
  rw [← lintegral_neg_eq_self]
  refine aB fun p=> ?_
  have:=hom (-1) (by norm_num) p (T (rt z))
  rw [neg_one_mul,neg_one_smul] at this
  rw [rt_neg,map_neg,this,phi_neg hf _ (rt0 hz)]) L
 have r1:∫⁻ l,G (l.1,T (nV l.2)) ∂(mu f)= ∫⁻ t in Ico 0 π,h (eV t):=by
  rw [mu_l hf (g:=fun l=> G (l.1,T (nV l.2))) (hG.comp (bh.prodMk ((T.continuous.comp nV_c).measurable.comp ba)))]
  refine cG co fun t ht=> ?_
  simp only [h,rt_e,phi_n f _ ht]
 rw [r1,← c,hd,mu_l (pull_LL hf L) (g:=fun l=> G (l.1,nV l.2)) (hG.comp (bh.prodMk (nV_c.measurable.comp ba))),
  ← aq _ _ au,← aq _ _ au]
 refine aB fun t=> ?_
 simp only [h]
 rw [aff hL 0 (g:=fun p=> G (p,T (rt (L (eV t))))* aa (phi f p (rt (L (eV t))))) (mF.comp measurable_prodMk_right),hd,← aL,
  ← aq _ _ au,← aq _ _ (by finiteness)]
 refine aB fun p=> ?_
 have k:aa S* aa (S^ 3)= aa (S^ 2)* aa (S^ 2):=by
  rw [← ad hS.le,← ad (by positivity)];congr 1;ring
 rw [zero_add,bS p,e1,hom _ hL,pull_f hf hS hd,ad (by positivity),← k];ring
lemma mu_ae {f:ℝ→ ℝ→ ℝ} (hf:LL f) {Z:Set (ℝ × ℝ)} (hZ:MeasurableSet Z) (h:∀ᵐ t ∂(aE.restrict (Ico 0 π)),∀ᵐ p,(p,t) ∉ Z) :
  ∀ᵐ l ∂(mu f),l ∉ Z:=by
 rw [ae_iff];simp only [not_not,ofPred_mem_eq]
 rw [← bw hZ,mu_l hf (bZ.indicator hZ),lintegral_eq_zero_iff' (by
  exact (((bZ.indicator hZ).mul hf.fm).comp measurable_swap).lintegral_prod_right'.aemeasurable)]
 filter_upwards [h] with t ht
 refine (lintegral_congr_ae (ht.mono fun p hp=> ?_)).trans (lintegral_zero)
 simp [ai hp]
lemma ip_c3 (z:Pl):Continuous fun t=> ap ℝ z (nV t):=a7.inner nV_c
lemma zer {u:Pl} (hu:u≠ 0):∀ᵐ t ∂(aE.restrict (Ico 0 π)),ap ℝ u (nV t)≠ 0:=by
 have:({t | ap ℝ u (nV t)= 0}∩ Ico 0 π).Subsingleton:=by
  rintro s ⟨h1,h2⟩ t ⟨h3,h4⟩
  simp only [dg,inn] at h1 h3;simp only [nV,PiLp.toLp_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one] at h1 h3
  by_contra hst
  have h5:sin (s- t)≠ 0:=by
   rw [Ne,sin_eq_zero_iff_of_lt_of_lt (by linarith [h2.1,h4.2]) (by linarith [h2.2,h4.1]),sub_eq_zero];exact hst
  rw [sin_sub] at h5
  apply hu;ext i;fin_cases i
  ·exact (mul_eq_zero.1 (by linear_combination cos t* h1- cos s* h3:(sin s* cos t- cos s* sin t)* -(u 0)= 0)).elim (fun h=> absurd h h5) (by simp)
  ·exact (mul_eq_zero.1 (by linear_combination sin t* h1- sin s* h3:(sin s* cos t- cos s* sin t)* -(u 1)= 0)).elim (fun h=> absurd h h5) (by simp)
 rw [ae_iff];simp only [not_not]
 rw [Measure.restrict_apply (by exact (isClosed_singleton.preimage (ip_c3 u)).measurableSet)]
 exact this.measure_zero _
lemma mu_univ {f:ℝ→ ℝ→ ℝ} (hf:LL1 f):mu f univ= ⊤:=by
 have h:=inter_ge hf univ MeasurableSet.univ univ MeasurableSet.univ (by simp)
 rw [measure_univ_of_isAddLeftInvariant,top_le_iff] at h
 exact (ENNReal.pow_eq_top_iff.1 h).1
lemma prop {f:ℝ→ ℝ→ ℝ} (hf:LL1 f) {K:ENNReal} (hK:K≠ ⊤):∃ T:ℝ,∀ y:Pl,T≤ ‖y‖→ K≤ mu f {l | |l.1| < |ap ℝ y (nV l.2)|}:=by
 by_contra hc;push Not at hc
 choose y h1 h2 using fun n:ℕ=> hc (n+ 1)
 have h0:∀ n,0< ‖y n‖:=fun n=> lt_of_lt_of_le (by positivity) (h1 n)
 obtain ⟨u,hu,φ,hφ,hl⟩:=(isCompact_sphere (0:Pl) 1).tendsto_subseq (x:=fun n=> ‖y n‖⁻¹• y n) (fun n=> by
  rw [mem_sphere_zero_iff_norm,bR,norm_inv,norm_norm,inv_mul_cancel₀ (h0 n).ne'])
 have hu0:u≠ 0:=by rintro rfl;simp at hu
 let S:ℕ→ Set (ℝ × ℝ):=fun n=> {l | |l.1| < |ap ℝ (y (φ n)) (nV l.2)|}
 let D:ℕ→ Set (ℝ × ℝ):=fun m=> ⋂ n≥ m,S n
 have hD:Monotone D:=fun a b hab=> biInter_subset_biInter_left fun n (hn:b≤ n)=> bD hab hn
 have hN:{l:ℝ × ℝ | ap ℝ u (nV l.2)≠ 0}⊆ ⋃ m,D m:=by
  intro l hl0
  have a1:Tendsto (fun n=> |ap ℝ (‖y (φ n)‖⁻¹• y (φ n)) (nV l.2)|) atTop (𝓝 |ap ℝ u (nV l.2)|):=
   (hl.inner tendsto_const_nhds).abs
  have a2:Tendsto (fun n=> ‖y (φ n)‖) atTop atTop:=
   tendsto_atTop_mono (fun n=> (by
                    have:=h1 (φ n);have:=hφ.id_le n;simp only [id] at this;have:(n:ℝ)≤ φ n:=by exact_mod_cast this
                    linarith:(n:ℝ)≤ _)) tendsto_natCast_atTop_atTop
  obtain ⟨m,hm⟩:=eventually_atTop.1 ((a2.atTop_mul_pos (abs_pos.2 hl0) a1).eventually_gt_atTop |l.1|)
  refine mem_iUnion.2 ⟨m,mem_iInter₂.2 fun n hn=> ?_⟩
  have:=hm n hn
  rwa [cA,bc,conj_trivial,abs_inv,abs_norm,mul_inv_cancel_left₀ (h0 _).ne'] at this
 have hm:MeasurableSet {l:ℝ × ℝ | ap ℝ u (nV l.2)= 0}:=(isClosed_singleton.preimage ((ip_c3 u).comp bt)).measurableSet
 have hz:mu f {l:ℝ × ℝ | ap ℝ u (nV l.2)= 0}= 0:=by
  have:=mu_ae hf.toLL hm ((zer hu0).mono fun t ht=> .of_forall fun p=> ht)
  rw [ae_iff] at this;simpa using this
 have h3:mu f univ≤ K:=by
  rw [← union_compl_self {l:ℝ × ℝ | ap ℝ u (nV l.2)= 0}]
  refine (measure_union_le _ _).trans ?_
  rw [hz,zero_add]
  refine (bU hN).trans ?_
  rw [hD.measure_iUnion]
  exact iSup_le fun m=> (bU (biInter_subset_of_mem (le_refl m))).trans (h2 (φ m)).le
 rw [mu_univ hf,top_le_iff] at h3;exact hK h3
def bd (C:ℝ) (l:ℝ × ℝ):ℝ:={l:ℝ × ℝ | |l.1| ≤ C}.indicator (fun l=> 1+ |bL (l.1^ 2)|) l
lemma bd_int {f:ℝ→ ℝ→ ℝ} (hf:LL f) (C:ℝ):aN (bd C) (mu f):=by
 have hC:MeasurableSet {l:ℝ × ℝ | |l.1| ≤ C}:=bq (by fun_prop) an
 have hm:Measurable (bd C):=Measurable.indicator (by fun_prop) hC
 unfold mu
 rw [integrable_withDensity_iff_integrable_smul' hf.fm (.of_forall fun _=> ENNReal.ofReal_lt_top)]
 obtain ⟨B,hB⟩:=((dx (a:=-C) (b:=C)).prod (dx (a:=(0:ℝ)) (b:=π))).exists_bound_of_continuousOn hf.cont.continuousOn
 have g:aN (fun p=> (Icc (-C) C).indicator (fun p=> 1+ |bL (p^ 2)|) p) aE:=by
  rw [integrable_indicator_iff b8]
  by_cases h:-C≤ C
  ·rw [integrableOn_Icc_iff_integrableOn_Ioc,← bT h]
   simp only [Real.log_pow]
   exact intervalIntegrable_const.add (intervalIntegral.intervalIntegrable_log'.const_mul _).abs
  ·rw [Icc_eq_empty h];exact integrableOn_empty
 refine ((g.mul_prod (dI (1:ℝ))).const_mul B).mono' ((hf.fm.ennreal_toReal.mul hm).aestronglyMeasurable) ?_
 have:∀ᵐ l ∂((aE:dr ℝ).prod (aE.restrict (Ico 0 π))),l.2∈ Ico 0 π:=
  Measure.quasiMeasurePreserving_snd.ae (bK co)
 filter_upwards [this] with l hl
 rw [ENNReal.toReal_ofReal (hf.pos _ _).le,smul_eq_mul,bW,norm_mul]
 by_cases h:|l.1| ≤ C
 ·have h1:=hB l ⟨b9.1 h,Ico_subset_Icc_self hl⟩
  rw [bd,ag (by exact h),ag (show l.1∈ Icc (-C) C from b9.1 h),aY (r:=1+ _) (by positivity)]
  gcongr
 ·rw [bd,ai (by exact h),ai (show l.1 ∉ Icc (-C) C from fun h'=> h (b9.2 h'))];simp
def EE (x p:ℝ):ℝ:=max 0 (x- bL (p^ 2))
lemma EE_0 (x p:ℝ):0≤ EE x p:=bp _ _
lemma EE_bd {x C:ℝ} (hC:0≤ C) (hx:x≤ C) (l:ℝ × ℝ):‖EE x l.1‖≤ (1+ C)* bd (rexp C) l:=by
 rw [aY (EE_0 _ _),bd]
 by_cases h:|l.1| ≤ rexp C
 ·rw [ag (by exact h)]
  refine max_le (by positivity) ?_
  nlinarith [neg_abs_le (bL (l.1^ 2)),al (bL (l.1^ 2))]
 ·rw [ai (by exact h),mul_zero]
  refine max_le bJ ?_
  have h1:0< |l.1|:=(exp_pos C).trans (not_le.1 h)
  have:=(Real.lt_log_iff_exp_lt h1).2 (not_le.1 h)
  rw [Real.log_pow,← Real.log_abs];push_cast;linarith
lemma EE_int {f:ℝ→ ℝ→ ℝ} (hf:LL f) {x:ℝ→ ℝ} (hx:Continuous x) {C:ℝ} (hC:0≤ C) (h:∀ t,x t≤ C) :
  aN (fun l:ℝ × ℝ=> EE (x l.2) l.1) (mu f):=
 ((bd_int hf _).const_mul _).mono' (Measurable.aestronglyMeasurable (by have:=hx.measurable;unfold EE;fun_prop)) (aX _ fun l=> EE_bd hC (h _) l)
def SS (x:ℝ→ ℝ):Set (ℝ × ℝ):={l | l.1≠ 0∧ bL (l.1^ 2)< x l.2}
lemma SS_m {x:ℝ→ ℝ} (hx:Continuous x):MeasurableSet (SS x):=
 ((measurableSet_singleton (0:ℝ)).compl.preimage bh).inter (measurableSet_lt (f:=fun l:ℝ × ℝ=> bL (l.1^ 2)) (g:=fun l=> x l.2) (by fun_prop) (by have:=hx.measurable;fun_prop))
lemma stat {f:ℝ→ ℝ→ ℝ} (hf:LL f) {x g:ℝ→ ℝ→ ℝ} (hx:∀ s,Continuous (x s)) (hg:Continuous (g 0))
  (hd:∀ s t,HasDerivAt (fun s=> x s t) (g s t) s) (hb:∀ s t,|g s t| ≤ 2) {C:ℝ} (hC:0≤ C) (h:∀ t,x 0 t≤ C)
  (hmin:∀ s,∫ l,EE (x 0 l.2) l.1 ∂(mu f)≤ ∫ l,EE (x s l.2) l.1 ∂(mu f)) :
  aN ((SS (x 0)).indicator fun l=> g 0 l.2) (mu f)∧ ∫ l in SS (x 0),g 0 l.2 ∂(mu f)= 0:=by
 have lip:∀ t s s',|x s t- x s' t| ≤ 2* |s- s'|:=fun t s s'=> by
  have:=lipschitzWith_of_nnnorm_deriv_le (C:=2) (f:=fun s=> x s t) (fun s=> (hd s t).differentiableAt) (fun s=> by
   rw [(hd s t).deriv,← NNReal.coe_le_coe];exact hb s t)
  simpa [Real.dist_eq] using this.dist_le_mul s s'
 have xb:∀ s∈ Metric.ball (0:ℝ) 1,∀ t,x s t≤ C+ 2:=fun s hs t=> by
  have h1:=(b9.1 (lip t s 0)).2;have h2:=h t
  rw [Metric.mem_ball,dist_zero_right,aP] at hs;rw [sub_zero] at h1;linarith
 have C2:0≤ C+ 2:=by linarith
 have key:=hasDerivAt_integral_of_dominated_loc_of_lip (μ:=mu f) (F:=fun s l=> EE (x s l.2) l.1) (F':=(SS (x 0)).indicator fun l=> g 0 l.2)
  (bound:=fun l=> 2* bd (rexp (C+ 2)) l) (x₀:=0) (Metric.ball_mem_nhds (0:ℝ) one_pos)
  (.of_forall fun s=> Measurable.aestronglyMeasurable (by have:=(hx s).measurable;unfold EE;fun_prop)) (EE_int hf (hx 0) hC h)
  ((by have:=hg.measurable;fun_prop:Measurable fun l:ℝ × ℝ=> g 0 l.2).indicator (SS_m (hx 0))).aestronglyMeasurable
  (.of_forall fun l=> LipschitzOnWith.of_dist_le_mul fun s hs s' hs'=> ?_) ((bd_int hf _).const_mul _) ?_
 ·refine ⟨key.1,?_⟩
  rw [← integral_indicator (SS_m (hx 0))]
  exact IsLocalMin.hasDerivAt_eq_zero (.of_forall hmin) key.2
 ·have n0:0≤ bd (rexp (C+ 2)) l:=indicator_nonneg (fun _ _=> by positivity) _
  rw [Real.coe_nnabs,bm (by positivity),Real.dist_eq,Real.dist_eq]
  by_cases hl:|l.1| ≤ rexp (C+ 2)
  ·have n1:1≤ bd (rexp (C+ 2)) l:=by rw [bd,ag (by exact hl)];linarith [al (bL (l.1^ 2))]
   have h1:|EE (x s l.2) l.1- EE (x s' l.2) l.1| ≤ |x s l.2- x s' l.2|:=by
    unfold EE;refine (abs_max_sub_max_le_max _ _ _ _).trans ?_;simp
   have:=lip l.2 s s'
   nlinarith [al (s- s')]
  ·have h0:∀ s∈ Metric.ball (0:ℝ) 1,EE (x s l.2) l.1= 0:=fun s hs=> by
    have:=EE_bd C2 (xb s hs l.2) l
    rw [bd,ai (by exact hl),mul_zero] at this;exact norm_le_zero_iff.1 this
   rw [h0 s hs,h0 s' hs',sub_zero,abs_zero];positivity
 ·have m:MeasurableSet {l:ℝ × ℝ | l.1= 0∨ bL (l.1^ 2)= x 0 l.2}:=
   ((measurableSet_singleton (0:ℝ)).preimage bh).union (measurableSet_eq_fun (by fun_prop) (by have:=(hx 0).measurable;fun_prop))
  have:=mu_ae hf m (.of_forall fun t=> by
   have fin:({0,rexp (x 0 t/ 2),-rexp (x 0 t/ 2)}:Set ℝ).Finite:=by simp
   filter_upwards [compl_mem_ae_iff.2 (fin.measure_zero aE)] with p hp hq
   apply hp
   rcases hq with hq | hq
   ·left;exact hq
   ·by_cases h0:p= 0
    ·left;exact h0
    ·right
     have:rexp (x 0 t/ 2)= |p|:=by
      have h2:bL |p| = x 0 t/ 2:=by simp only [Real.log_pow] at hq;rw [Real.log_abs];push_cast at hq;linarith
      rw [← h2,Real.exp_log (abs_pos.2 h0)]
     rw [this];rcases abs_choice p with h3 | h3<;>rw [h3]<;>simp)
  filter_upwards [this] with l hl
  simp only [not_or] at hl
  have hc:Tendsto (fun s=> x s l.2) (𝓝 0) (𝓝 (x 0 l.2)):=(hd 0 l.2).continuousAt
  rcases lt_or_gt_of_ne hl.2 with h1 | h1
  ·rw [ag (by exact ⟨hl.1,h1⟩)]
   refine ((hd 0 l.2).sub_const (bL (l.1^ 2))).congr_of_eventuallyEq ?_
   filter_upwards [hc.eventually_const_lt h1] with s hs
   exact max_eq_right (sub_pos.2 hs).le
  ·rw [ai (by exact fun h2=> lt_asymm h1 h2.2)]
   refine (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq ?_
   filter_upwards [hc.eventually_lt_const h1] with s hs
   exact max_eq_left (sub_neg.2 hs).le
def w0 (R a b t:ℝ):ℝ:=R* (a* -sin t+ b* cos t)
def w1 (R a t:ℝ):ℝ:=R* (a⁻¹* cos t)
def qq (R a b t:ℝ):ℝ:=w0 R a b t^ 2+ w1 R a t^ 2
def XX (R a b t:ℝ):ℝ:=bL (qq R a b t)
lemma qq_pos {R a:ℝ} (hR:0< R) (ha:0< a) (b t:ℝ):0< qq R a b t:=by
 unfold qq w0 w1
 by_cases h:cos t= 0
 ·have:sin t≠ 0:=fun h2=> by have:=bH t;rw [h,h2] at this;norm_num at this
  rw [h];simp;positivity
 ·positivity
lemma XX_c {R a:ℝ} (hR:0< R) (ha:0< a) (b:ℝ):Continuous (XX R a b):=by
 unfold XX;exact Continuous.log (by unfold qq w0 w1;fun_prop) fun t=> (qq_pos hR ha b t).ne'
lemma XX_le {R a b T:ℝ} (hR:0< R) (ha:0< a) (h1:a≤ T) (h2:a⁻¹≤ T) (h3:|b| ≤ T) (t:ℝ):XX R a b t≤ 5* R^ 2* T^ 2:=by
 refine (Real.log_le_self (qq_pos hR ha b t).le).trans ?_
 have hT:=ha.le.trans h1
 have h4:|a* -sin t+ b* cos t| ≤ 2* T:=by
  refine (abs_add_le _ _).trans ?_
  rw [bc,bc,dC,aI ha]
  nlinarith [abs_sin_le_one t,abs_cos_le_one t,al b,al (sin t),al (cos t)]
 have h5:|a⁻¹* cos t| ≤ T:=by
  rw [bc,aI (inv_pos.2 ha)];nlinarith [abs_cos_le_one t,al (cos t),inv_pos.2 ha]
 have h6:=sq_le_sq' (b9.1 h4).1 (b9.1 h4).2;have h7:=sq_le_sq' (b9.1 h5).1 (b9.1 h5).2
 unfold qq w0 w1;rw [cO,cO];nlinarith [aU R]
def Ph (f:ℝ→ ℝ→ ℝ) (R a b:ℝ):ℝ:=∫ l,EE (XX R a b l.2) l.1 ∂(mu f)
lemma XX_int {f:ℝ→ ℝ→ ℝ} (hf:LL f) {R a:ℝ} (hR:0< R) (ha:0< a) (b:ℝ):aN (fun l:ℝ × ℝ=> EE (XX R a b l.2) l.1) (mu f):=
 EE_int hf (XX_c hR ha b) (by positivity) (XX_le (T:=max a (max a⁻¹ |b|)) hR ha (bp _ _) ((bp _ _).trans (bn _ _)) ((bn _ _).trans (bn _ _)))
lemma n00 {f:ℝ→ ℝ→ ℝ} (hf:LL f):∀ᵐ l ∂(mu f),l.1≠ 0:=
 mu_ae hf ((measurableSet_singleton (0:ℝ)).preimage bh) (.of_forall fun _=> Measure.ae_ne aE 0)
lemma low {f:ℝ→ ℝ→ ℝ} (hf:LL f) {R a:ℝ} (hR:0< R) (ha:0< a) (b:ℝ) (y:Pl) (hy:∀ t,4* ap ℝ y (nV t)^ 2≤ qq R a b t) :
  mu f {l | |l.1| < |ap ℝ y (nV l.2)|}≤ aa (Ph f R a b):=by
 have m:MeasurableSet {l:ℝ × ℝ | |l.1| < |ap ℝ y (nV l.2)|}:=
  (isOpen_lt (by fun_prop) ((ip_c3 y).comp bt).abs).measurableSet
 unfold Ph
 rw [aH (XX_int hf hR ha b) (aX _ fun _=> EE_0 _ _),← bw m]
 refine lintegral_mono_ae ((n00 hf).mono fun l h0=> ?_)
 by_cases h:l∈ {l:ℝ × ℝ | |l.1| < |ap ℝ y (nV l.2)|}
 ·rw [ag h,Pi.one_apply,ENNReal.one_le_ofReal]
  refine bD ?_ (bn _ _)
  have h1:4* l.1^ 2≤ qq R a b l.2:=by have:=sq_lt_sq.2 (show |l.1| < |ap ℝ y (nV l.2)| from h);have:=hy l.2;linarith
  have h2:=Real.log_le_log (by positivity) h1
  rw [Real.log_mul (by norm_num) (by positivity),show (4:ℝ)= 2^ 2 by norm_num,Real.log_pow] at h2
  unfold XX;have:=Real.log_two_gt_d9;push_cast at h2;linarith
 ·rw [ai h];exact du
lemma coo (z:Pl):|z 0| ≤ ‖z‖∧ |z 1| ≤ ‖z‖:=⟨PiLp.norm_apply_le z 0,PiLp.norm_apply_le z 1⟩
lemma ip_y (u v t:ℝ):ap ℝ (!₂[u,v]:Pl) (nV t)= u* -sin t+ v* cos t:=by rw [inn];simp [nV]
lemma Ph_c {f:ℝ→ ℝ→ ℝ} (hf:LL f) {R T:ℝ} (hR:0< R) (hT:0< T) :
  ContinuousOn (fun q:ℝ × ℝ=> Ph f R q.1 q.2) (Icc T⁻¹ T ×ˢ Icc (-T) T):=by
 have pos:∀ q∈ Icc T⁻¹ T ×ˢ Icc (-T) T,(0:ℝ)< q.1:=fun q hq=> (inv_pos.2 hT).trans_le hq.1.1
 have c1:∀ t,ContinuousOn (fun q:ℝ × ℝ=> XX R q.1 q.2 t) (Icc T⁻¹ T ×ˢ Icc (-T) T):=fun t=> by
  refine ContinuousOn.log ?_ fun q hq=> (qq_pos hR (pos q hq) _ _).ne'
  have:ContinuousOn (fun q:ℝ × ℝ=> q.1⁻¹) (Icc T⁻¹ T ×ˢ Icc (-T) T):=continuousOn_fst.inv₀ fun q hq=> (pos q hq).ne'
  unfold qq w0 w1;fun_prop
 exact continuousOn_of_dominated (μ:=mu f) (F:=fun (q:ℝ × ℝ) (l:ℝ × ℝ)=> EE (XX R q.1 q.2 l.2) l.1)
  (bound:=fun l=> (1+ 5* R^ 2* T^ 2)* bd (rexp (5* R^ 2* T^ 2)) l)
  (fun q hq=> (XX_int hf hR (pos q hq) q.2).aestronglyMeasurable)
  (fun q hq=> aX _ fun l=> EE_bd (by positivity) (XX_le hR (pos q hq) hq.1.2 (inv_le_of_inv_le₀ hT hq.1.1) (b9.2 hq.2) _) l)
  ((bd_int hf _).const_mul _) (aX _ fun l=> continuousOn_const.sup ((c1 l.2).sub continuousOn_const))
lemma mini {f:ℝ→ ℝ→ ℝ} (hf:LL1 f) {R:ℝ} (hR:0< R):∃ a b:ℝ,0< a∧ ∀ a' b',0< a'→ Ph f R a b≤ Ph f R a' b':=by
 obtain ⟨T,hT⟩:=prop hf (K:=aa (Ph f R 1 0+ 1)) au
 set T':=max 1 (2* T/ R)
 have t1:1≤ T':=bp _ _
 have t2:∀ c,T'< c→ T≤ R* c/ 2:=fun c hc=> by
  have:2* T/ R< c:=(bn _ _).trans_lt hc
  rw [div_lt_iff₀ hR] at this;linarith
 have big:∀ a b,0< a→ (T'< a∨ T'< a⁻¹∨ T'< |b|)→ Ph f R 1 0≤ Ph f R a b:=by
  intro a b ha h
  have k:∀ y:Pl,T≤ ‖y‖→ (∀ t,4* ap ℝ y (nV t)^ 2≤ qq R a b t)→ Ph f R 1 0≤ Ph f R a b:=fun y h1 h2=> by
   have h3:=(hT y h1).trans (low hf.toLL hR ha b y h2)
   have h4:0≤ Ph f R a b:=integral_nonneg fun _=> EE_0 _ _
   have:=(cy h4).1 h3;linarith
  have y1:∀ t,4* ap ℝ (!₂[R* a/ 2,R* b/ 2]:Pl) (nV t)^ 2≤ qq R a b t:=fun t=> by
   rw [ip_y,qq,w0];nlinarith [aU (w1 R a t)]
  rcases h with h | h | h
  ·exact k _ ((t2 a h).trans ((ch _).trans (coo (!₂[R* a/ 2,R* b/ 2]:Pl)).1)) y1
  ·refine k !₂[0,R* a⁻¹/ 2] ((t2 _ h).trans ((ch _).trans (coo (!₂[0,R* a⁻¹/ 2]:Pl)).2)) fun t=> ?_
   rw [ip_y,qq,w1];nlinarith [aU (w0 R a b t)]
  ·refine k _ ((t2 _ h).trans (bD (bz ?_) (coo (!₂[R* a/ 2,R* b/ 2]:Pl)).2)) y1
   simp [bc,aI hR,abs_div]
 have hc:=Ph_c hf.toLL hR (zero_lt_one.trans_le t1)
 have h1:((1:ℝ),(0:ℝ))∈ Icc T'⁻¹ T' ×ˢ Icc (-T') T':=⟨⟨inv_le_one_of_one_le₀ t1,t1⟩,⟨by linarith,by linarith⟩⟩
 obtain ⟨q,hq,hm⟩:=(dx.prod dx).exists_isMinOn ⟨_,h1⟩ hc
 refine ⟨q.1,q.2,(inv_pos.2 (by linarith)).trans_le hq.1.1,fun a' b' ha'=> ?_⟩
 by_cases h:(a',b')∈ Icc T'⁻¹ T' ×ˢ Icc (-T') T'
 ·exact hm h
 ·refine (hm h1).trans (big a' b' ha' ?_)
  by_contra hn;push Not at hn
  exact h ⟨⟨inv_le_of_inv_le₀ ha' hn.2.1,hn.1⟩,b9.1 hn.2.2⟩
lemma mom {f:ℝ→ ℝ→ ℝ} (hf:LL f) {R a b:ℝ} (hR:0< R) (ha:0< a) (hm:∀ a' b',0< a'→ Ph f R a b≤ Ph f R a' b') :
  ∀ g∈ ({fun t=> 2* (w0 R a b t^ 2- w1 R a t^ 2)/ qq R a b t,fun t=> 2* (w0 R a b t* w1 R a t)/ qq R a b t}:Set (ℝ→ ℝ)),
   aN ((SS (XX R a b)).indicator fun l=> g l.2) (mu f)∧ ∫ l in SS (XX R a b),g l.2 ∂(mu f)= 0:=by
 obtain ⟨C,hC,hT⟩:∃ C,0≤ C∧ ∀ t,XX R a b t≤ C:=⟨_,by positivity,XX_le (T:=max a (max a⁻¹ |b|)) hR ha (bp _ _)
  ((bp _ _).trans (bn _ _)) ((bn _ _).trans (bn _ _))⟩
 have cw0:Continuous (w0 R a b):=by unfold w0;fun_prop
 have cw1:Continuous (w1 R a):=by unfold w1;fun_prop
 have q0:=fun t=> (qq_pos hR ha b t).ne'
 have cq:Continuous (qq R a b):=by unfold qq;fun_prop
 rintro g (rfl | rfl)
 ·have e:∀ s t,qq R (a* rexp s) (b* rexp s) t= (rexp s* w0 R a b t)^ 2+ (rexp (-s)* w1 R a t)^ 2:=fun s t=> by
   unfold qq w0 w1;rw [mul_inv,Real.exp_neg];ring
  have p:∀ s t,0< (rexp s* w0 R a b t)^ 2+ (rexp (-s)* w1 R a t)^ 2:=fun s t=> by rw [← e];exact qq_pos hR (by positivity) _ _
  have x0:(fun t=> XX R (a* rexp 0) (b* rexp 0) t)= XX R a b:=by simp
  have:=stat hf (x:=fun s=> XX R (a* rexp s) (b* rexp s)) (g:=fun s t=> 2* ((rexp s* w0 R a b t)^ 2- (rexp (-s)* w1 R a t)^ 2) /
   ((rexp s* w0 R a b t)^ 2+ (rexp (-s)* w1 R a t)^ 2)) (fun s=> XX_c hR (by positivity) _)
   (by simp only [neg_zero,Real.exp_zero,dh];exact Continuous.div (by fun_prop) (by fun_prop) q0) (fun s t=> ?_) (fun s t=> ?_) hC
   (by simpa using hT) (fun s=> by simpa [Ph] using hm (a* rexp s) (b* rexp s) (by positivity))
  ·simpa [qq] using this
  ·simp only [XX,e]
   have d1:=((Real.hasDerivAt_exp s).mul_const (w0 R a b t)).pow 2
   have d2:=(((hasDerivAt_neg s).exp).mul_const (w1 R a t)).pow 2
   refine ((d1.add d2).log (p s t).ne').congr_deriv ?_
   simp only [Pi.add_apply,Pi.pow_apply];congr 1;push_cast;ring
  ·rw [abs_div,aI (p s t),bN (p s t),b9]
   constructor<;>nlinarith [aU (rexp s* w0 R a b t),aU (rexp (-s)* w1 R a t)]
 ·have e:∀ s t,qq R a (b+ s/ a) t= (w0 R a b t+ s* w1 R a t)^ 2+ w1 R a t^ 2:=fun s t=> by unfold qq w0 w1;ring
  have p:∀ s t,0< (w0 R a b t+ s* w1 R a t)^ 2+ w1 R a t^ 2:=fun s t=> by rw [← e];exact qq_pos hR ha _ _
  have:=stat hf (x:=fun s=> XX R a (b+ s/ a)) (g:=fun s t=> 2* ((w0 R a b t+ s* w1 R a t)* w1 R a t) /
   ((w0 R a b t+ s* w1 R a t)^ 2+ w1 R a t^ 2)) (fun s=> XX_c hR ha _)
   (by simp only [zero_mul,add_zero];exact Continuous.div (by fun_prop) (by fun_prop) q0) (fun s t=> ?_) (fun s t=> ?_) hC
   (by simpa using hT) (fun s=> by simpa [Ph] using hm a (b+ s/ a) ha)
  ·simpa [qq] using this
  ·simp only [XX,e]
   have d1:=(((hasDerivAt_id s).mul_const (w1 R a t)).const_add (w0 R a b t)).pow 2
   refine ((d1.add_const (w1 R a t^ 2)).log (p s t).ne').congr_deriv ?_
   simp only [Pi.pow_apply,id];congr 1;push_cast;ring
  ·rw [abs_div,aI (p s t),bN (p s t),b9]
   constructor<;>nlinarith [aU (w0 R a b t+ s* w1 R a t+ w1 R a t),aU (w0 R a b t+ s* w1 R a t- w1 R a t)]
lemma SS_fin {f:ℝ→ ℝ→ ℝ} (hf:LL f) {x:ℝ→ ℝ} {C:ℝ} (hC:0≤ C) (h:∀ t,x t≤ C):mu f (SS x)< ⊤:=by
 refine (bU fun l hl=> ?_).trans_lt ((bd_int hf (rexp C)).measure_ge_lt_top one_pos)
 have h1:|l.1| ≤ rexp C:=by
  rw [← Real.log_le_iff_le_exp (abs_pos.2 hl.1)]
  have:=hl.2.trans_le (h l.2);rw [Real.log_pow,← Real.log_abs] at this;push_cast at this;linarith
 change 1≤ bd _ l
 rw [bd,ag (by exact h1)];linarith [al (bL (l.1^ 2))]
lemma third {f:ℝ→ ℝ→ ℝ} (hf:LL f) {R a b:ℝ} (hR:0< R) (ha:0< a) (hm:∀ a' b',0< a'→ Ph f R a b≤ Ph f R a' b')
  {u v:ℝ} (huv:u^ 2+ v^ 2= 1) :
  (mu f).real (SS (XX R a b))≤ 3* (mu f).real (SS (XX R a b)∩ {l | qq R a b l.2≤ 4* (w0 R a b l.2* u+ w1 R a l.2* v)^ 2}):=by
 set S:=SS (XX R a b)
 set G:={l:ℝ × ℝ | qq R a b l.2≤ 4* (w0 R a b l.2* u+ w1 R a l.2* v)^ 2}
 have mS:MeasurableSet S:=SS_m (XX_c hR ha b)
 have mG:MeasurableSet G:=(bQ (by unfold qq w0 w1;fun_prop) (by unfold w0 w1;fun_prop)).measurableSet
 have fin:mu f S< ⊤:=SS_fin hf (by positivity) (XX_le (T:=max a (max a⁻¹ |b|)) hR ha (bp _ _) ((bp _ _).trans (bn _ _)) ((bn _ _).trans (bn _ _)))
 obtain ⟨i1,m1⟩:=mom hf hR ha hm _ (.inl rfl)
 obtain ⟨i2,m2⟩:=mom hf hR ha hm _ (.inr rfl)
 rw [integrable_indicator_iff mS] at i1 i2
 have:IsFiniteMeasure ((mu f).restrict S):=⟨by rwa [Measure.restrict_apply_univ]⟩
 have iG:aN (G.indicator fun _=> (3/4:ℝ)) ((mu f).restrict S):=(dI _).indicator mG
 have:=integral_mono ((i1.const_mul ((u^ 2- v^ 2)/ 4)).add (i2.const_mul (u* v))) (iG.sub (dI (1/4:ℝ))) (fun l=> by
  have q:=qq_pos hR ha b l.2
  have e:(u^ 2- v^ 2)/ 4* (2* (w0 R a b l.2^ 2- w1 R a l.2^ 2)/ qq R a b l.2)+ u* v* (2* (w0 R a b l.2* w1 R a l.2)/ qq R a b l.2) =
    (w0 R a b l.2* u+ w1 R a l.2* v)^ 2/ qq R a b l.2- 1/2:=by
   field_simp;unfold qq;linear_combination (-(4* (w0 R a b l.2^ 2+ w1 R a l.2^ 2)))* huv
  simp only [Pi.add_apply,Pi.sub_apply];rw [e]
  by_cases h:l∈ G
  ·rw [ag h]
   have:(w0 R a b l.2* u+ w1 R a l.2* v)^ 2/ qq R a b l.2≤ 1:=by
    rw [div_le_one q];unfold qq;nlinarith [aU (w0 R a b l.2* v- w1 R a l.2* u)]
   linarith
  ·rw [ai h]
   have:(w0 R a b l.2* u+ w1 R a l.2* v)^ 2/ qq R a b l.2≤ 1/4:=by
    rw [bN q];have:=not_le.1 (show ¬ qq R a b l.2≤ _ from h);linarith
   linarith)
 rw [integral_add' (i1.const_mul _) (i2.const_mul _),aO,aO,m1,m2,integral_sub' iG (dI _),integral_indicator mG,
  integral_const,integral_const,Measure.restrict_restrict mG,measureReal_restrict_apply_univ,measureReal_restrict_apply_univ,inter_comm] at this
 simp only [smul_eq_mul] at this;linarith
def Lab (R a b:ℝ) (hR:R≠ 0) (ha:a≠ 0):Pl ≃L[ℝ] Pl:=
 LinearEquiv.toContinuousLinearEquiv
 {toFun:=fun x=> !₂[R* a* x 0,R* (b* x 0+ a⁻¹* x 1)]
  map_add':=fun x y=> by ext i;fin_cases i<;>simp<;>ring
  map_smul':=fun r x=> by ext i;fin_cases i<;>simp<;>ring
  invFun:=fun y=> !₂[y 0/ (R* a),a* (y 1/ R- b* (y 0/ (R* a)))]
  left_inv:=fun x=> by ext i;fin_cases i<;>simp<;>field_simp<;>ring
  right_inv:=fun y=> by ext i;fin_cases i<;>simp<;>field_simp<;>ring }
lemma Lab_det (R a b:ℝ) (hR:R≠ 0) (ha:a≠ 0):av (Lab R a b hR ha:Pl →ₗ[ℝ] Pl)= R^ 2:=by
 have:=det2 (Lab R a b hR ha) !₂[0,1] !₂[1,0]
 rw [show Lab R a b hR ha !₂[0,1]= !₂[R* a* 0,R* (b* 0+ a⁻¹* 1)] from rfl,show Lab R a b hR ha !₂[1,0]= !₂[R* a* 1,R* (b* 1+ a⁻¹* 0)] from rfl,inn,inn] at this
 simp only [rt,PiLp.toLp_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one] at this
 have e:(R:ℝ)* a⁻¹* (R* a)= R^ 2:=by field_simp
 linarith
lemma Lab_adj (R a b:ℝ) (hR:R≠ 0) (ha:a≠ 0) (t:ℝ) :
  aF (Lab R a b hR ha:Pl →L[ℝ] Pl) (nV t)= !₂[w0 R a b t,w1 R a t]:=by
 refine ext_inner_left ℝ fun x=> ?_
 rw [dc,inn,inn]
 simp [Lab,nV,w0,w1];ring
lemma wp3_normal {f:ℝ→ ℝ→ ℝ} (hf:LL1 f) {R:ℝ} (hR:0< R) :
  ∃ L:Pl ≃L[ℝ] Pl,av (L:Pl →ₗ[ℝ] Pl)= R^ 2∧ Norm1 (pull L f):=by
 obtain ⟨a,b,ha,hm⟩:=mini hf hR
 set L:=Lab R a b hR.ne' ha.ne' with hL
 have hd:av (L:Pl →ₗ[ℝ] Pl)= R^ 2:=Lab_det _ _ _ _ _
 have had:∀ t,aF (L:Pl →L[ℝ] Pl) (nV t)= !₂[w0 R a b t,w1 R a t]:=Lab_adj _ _ _ _ _
 have wn:∀ t,‖(!₂[w0 R a b t,w1 R a t]:Pl)‖^ 2= qq R a b t:=fun t=> by rw [nsq];simp [qq]
 refine ⟨L,hd,fun v hv=> ?_⟩
 set S:=SS (XX R a b)
 have mS:MeasurableSet S:=SS_m (XX_c hR ha b)
 have fin:mu f S< ⊤:=SS_fin hf.toLL (by positivity) (XX_le (T:=max a (max a⁻¹ |b|)) hR ha (bp _ _) ((bp _ _).trans (bn _ _)) ((bn _ _).trans (bn _ _)))
 have ar:aa (R^ 2)* aa π≤ mu f S^ 2:=by
  have mS':MeasurableSet {l:ℝ × ℝ | l.1^ 2< qq R a b l.2}:=(isOpen_lt (by fun_prop) (by unfold qq w0 w1;fun_prop)).measurableSet
  have h1:=inter_ge hf {l | l.1^ 2< qq R a b l.2} mS' (L '' Metric.ball 0 1) (L.toHomeomorph.isOpenMap _ Metric.isOpen_ball).measurableSet (by
   rintro _ ⟨x,hx,rfl⟩ t
   have hx:‖x‖< 1:=by simpa using hx
   have e:ap ℝ (L x) (nV t)= ap ℝ x (!₂[w0 R a b t,w1 R a t]:Pl):=by rw [← had,dc];rfl
   have h2:=bC x (!₂[w0 R a b t,w1 R a t]:Pl)
   have q:=qq_pos hR ha b t
   change ap ℝ (L x) (nV t)^ 2< qq R a b t
   rw [e,← sq_abs]
   calc
    _≤ (‖x‖* ‖(!₂[w0 R a b t,w1 R a t]:Pl)‖)^ 2:=bY (al _) h2 2
    _= ‖x‖^ 2* qq R a b t:=by rw [cO,wn]
    _< _:=mul_lt_of_lt_one_left q (by nlinarith [aJ x]))
  rw [Measure.addHaar_image_continuousLinearEquiv,hd,EuclideanSpace.volume_ball_fin_two,aI (by positivity)] at h1
  refine bD (by simpa using h1) (bY du (measure_mono_ae ((n00 hf.toLL).mono fun l h0 hl=> ?_)) 2)
  refine ⟨h0,?_⟩
  exact Real.log_lt_log (by positivity) hl
 have ar':3/ 2* R≤ (mu f).real S:=by
  have h:=ENNReal.toReal_mono (by finiteness) ar
  rw [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal bI.le] at h
  refine le_of_sq_le_sq ?_ measureReal_nonneg
  change _≤ (mu f S).toReal^ 2
  nlinarith [pi_gt_three,aU R]
 have th:=third hf.toLL hR ha hm (u:=v 0) (v:=v 1) (by rw [← nsq,hv,one_pow])
 let G:Set (ℝ × Pl):={q | |q.1| ≤ ‖q.2‖∧ ‖q.2‖≤ 2* |ap ℝ q.2 v|}
 have g1:IsClosed {q:ℝ × Pl | |q.1| ≤ ‖q.2‖}:=bQ (by fun_prop) (by fun_prop)
 have g2:IsClosed {q:ℝ × Pl | ‖q.2‖≤ 2* |ap ℝ q.2 v|}:=bQ (by fun_prop) (by fun_prop)
 have mG:MeasurableSet G:=(g1.inter g2).measurableSet
 have k:=mu_pull hf.toLL (L:=L) hR (by rw [hd,aI (by positivity)]) (G:=G.indicator 1) (bZ.indicator mG) (fun r hr p ν=> by
  have:(r* p,r• ν)∈ G↔ (p,ν)∈ G:=by
   have h0:=abs_pos.2 hr
   simp only [G,dg,bc,bR,aP,cA,conj_trivial]
   rw [mul_le_mul_iff_right₀ h0,bO,mul_le_mul_iff_right₀ h0]
  by_cases h:(p,ν)∈ G
  ·rw [ag h,ag (this.2 h)];rfl
  ·rw [ai h,ai (fun h'=> h (this.1 h'))])
 have mT:MeasurableSet {l:ℝ × ℝ | |l.1| ≤ 1∧ 1/2≤ |ap ℝ (nV l.2) v|}:=by
  have:=nV_c
  have g1:IsClosed {l:ℝ × ℝ | |l.1| ≤ 1}:=bQ (by fun_prop) (by fun_prop)
  have g2:IsClosed {l:ℝ × ℝ | 1/2≤ |ap ℝ (nV l.2) v|}:=bQ (by fun_prop) (by fun_prop)
  exact (g1.inter g2).measurableSet
 have nn:∀ t,‖nV t‖= 1:=fun t=> by rw [← rt_e,rt_n,n_e]
 have k1:∫⁻ l,G.indicator (1:ℝ × Pl→ ENNReal) (l.1,nV l.2) ∂(mu (pull L f))= mu (pull L f) {l | |l.1| ≤ 1∧ 1/2≤ |ap ℝ (nV l.2) v|}:=by
  rw [← bw mT]
  refine aB fun l=> ?_
  have:(l.1,nV l.2)∈ G↔ l∈ {l:ℝ × ℝ | |l.1| ≤ 1∧ 1/2≤ |ap ℝ (nV l.2) v|}:=by
   simp only [G,dg,nn];constructor<;>rintro ⟨h1,h2⟩<;>exact ⟨h1,by linarith⟩
  by_cases h:(l.1,nV l.2)∈ G
  ·rw [ag h,ag (this.1 h)];rfl
  ·rw [ai h,ai (fun h'=> h (this.2 h'))]
 set D:=S∩ {l:ℝ × ℝ | qq R a b l.2≤ 4* (w0 R a b l.2* v 0+ w1 R a l.2* v 1)^ 2}
 have mD:MeasurableSet D:=mS.inter (bQ (by unfold qq w0 w1;fun_prop) (by unfold w0 w1;fun_prop)).measurableSet
 have k2:mu f D≤ aa R* mu (pull L f) {l | |l.1| ≤ 1∧ 1/2≤ |ap ℝ (nV l.2) v|}:=by
  rw [← k1,k,← bw mD]
  refine ah fun l=> ?_
  by_cases h:l∈ D
  ·rw [ag h,ag]
   ·rfl
   rw [had]
   have q:=qq_pos hR ha b l.2
   have h1:l.1^ 2< qq R a b l.2:=(Real.log_lt_log_iff (by have:=h.1.1;positivity) q).1 h.1.2
   refine ⟨abs_le_of_sq_le_sq (by rw [wn];exact h1.le) (aJ _),?_⟩
   refine le_of_sq_le_sq ?_ (by positivity)
   change ‖(!₂[w0 R a b l.2,w1 R a l.2]:Pl)‖^ 2≤ _
   rw [wn,cO,sq_abs,inn];have:=h.2;simpa using (by linarith [show qq R a b l.2≤ 4* (w0 R a b l.2* v 0+ w1 R a l.2* v 1)^ 2 from h.2]:qq R a b l.2≤ 2^ 2* (w0 R a b l.2* v 0+ w1 R a l.2* v 1)^ 2)
  ·rw [ai h];exact du
 have k3:aa R* aa (1/2)≤ mu f D:=by
  rw [← ad hR.le,ENNReal.ofReal_le_iff_le_toReal ((bU inter_subset_left).trans_lt fin).ne]
  change _≤ (mu f).real D;linarith
 exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hR).ne' au).1 (k3.trans k2)
lemma ip_le4 (z:Pl) (t:ℝ):|ap ℝ z (nV t)| ≤ ‖z‖:=by simpa [n_n] using bC z (nV t)
lemma ie_le (z:Pl) (t:ℝ):|ap ℝ z (eV t)| ≤ ‖z‖:=by simpa [n_e] using bC z (eV t)
lemma fr (u:Pl) (t c:ℝ):ap ℝ u (nV c)= ap ℝ u (nV t)* cos (t- c)+ ap ℝ u (eV t)* sin (t- c):=by
 rw [inn,inn,inn,cos_sub,sin_sub];simp only [nV,eV,PiLp.toLp_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
 linear_combination (u 0* sin c- u 1* cos c)* bH t
lemma ee_le (u:Pl) (s t:ℝ):|sin (s- t)| * ‖u‖≤ |ap ℝ u (nV s)| + |ap ℝ u (nV t)|:=by
 have h1:=fr u s t
 have h2:‖u‖^ 2= ap ℝ u (nV s)^ 2+ ap ℝ u (eV s)^ 2:=by
  rw [nsq,inn,inn];simp only [nV,eV,PiLp.toLp_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
  linear_combination -(u 0^ 2+ u 1^ 2)* bH s
 refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
 rw [cO,sq_abs,h2]
 set a:=ap ℝ u (nV s);set b:=ap ℝ u (nV t);set e:=ap ℝ u (eV s)
 have h3:(b- a* cos (s- t))^ 2= (e* sin (s- t))^ 2:=by rw [h1];ring
 have h4:-(|a| * |b|)≤ a* b* cos (s- t):=by
  have:=neg_abs_le (a* b* cos (s- t));rw [bc,bc] at this
  nlinarith [abs_cos_le_one (s- t),aV (al a) (al b)]
 nlinarith [bH (s- t),sq_abs a,sq_abs b]
lemma rec_ar (z:Pl) (c x y:ℝ):aE {w:Pl | |ap ℝ (w- z) (nV c)| ≤ x∧ |ap ℝ (w- z) (eV c)| ≤ y}≤ aa (2* x)* aa (2* y):=by
 obtain ⟨e,h1,h2⟩:=lcoord c
 have m:MeasurableSet {w:Pl | |ap ℝ (w- z) (nV c)| ≤ x∧ |ap ℝ (w- z) (eV c)| ≤ y}:=by
  have g1:IsClosed {w:Pl | |ap ℝ (w- z) (nV c)| ≤ x}:=bQ (by fun_prop) (by fun_prop)
  have g2:IsClosed {w:Pl | |ap ℝ (w- z) (eV c)| ≤ y}:=bQ (by fun_prop) (by fun_prop)
  exact (g1.inter g2).measurableSet
 rw [← h1.measure_preimage m.nullMeasurableSet]
 have:e ⁻¹' {w:Pl | |ap ℝ (w- z) (nV c)| ≤ x∧ |ap ℝ (w- z) (eV c)| ≤ y} ⊆
   Icc (ap ℝ z (nV c)- x) (ap ℝ z (nV c)+ x) ×ˢ Icc (ap ℝ z (eV c)- y) (ap ℝ z (eV c)+ y):=by
  rintro q ⟨a1,a2⟩
  have b1:ap ℝ (e q) (nV c)= q.1:=by rw [h2,inn_ne];simp
  have b2:ap ℝ (e q) (eV c)= q.2:=by
   rw [h2,inner_add_left,cA,cA,real_inner_comm,inn_e,dJ,n_e];simp
  rw [inner_sub_left,b1,b9] at a1;rw [inner_sub_left,b2,b9] at a2
  exact ⟨⟨by linarith [a1.1],by linarith [a1.2]⟩,⟨by linarith [a2.1],by linarith [a2.2]⟩⟩
 refine (bU this).trans (bz ?_)
 rw [Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc,Real.volume_Icc];congr 2<;>ring
lemma Pfin {f:ℝ→ ℝ→ ℝ} (hf:LL f) (C:ℝ):mu f {l | |l.1| ≤ C}< ⊤:=by
 refine (bU fun l hl=> ?_).trans_lt ((bd_int hf C).measure_ge_lt_top one_pos)
 change 1≤ bd _ l
 rw [bd,ag (by exact hl)];linarith [al (bL (l.1^ 2))]
def NN (z:Pl) (r:ℝ):Set (ℝ × ℝ):={l | |ap ℝ z (nV l.2)- l.1| ≤ r}
def Arc (c w:ℝ):Set (ℝ × ℝ):={l | |sin (l.2- c)| ≤ w}
lemma NN_m (z:Pl) (r:ℝ):MeasurableSet (NN z r):=(bQ (((ip_c3 z).comp bt).sub cF).abs a7).measurableSet
lemma Arc_m (c w:ℝ):MeasurableSet (Arc c w):=(bQ (by fun_prop) a7).measurableSet
lemma NN_P {z:Pl} {r a:ℝ} (h:‖z‖+ r≤ a):NN z r⊆ {l | |l.1| ≤ a}:=fun l hl=> by
 have h1:=ip_le4 z l.2;have h2:|ap ℝ z (nV l.2)- l.1| ≤ r:=hl
 rw [b9] at h1 h2;change |l.1| ≤ a;rw [b9];constructor<;>linarith
lemma D1a {f:ℝ→ ℝ→ ℝ} (hf:LL1 f) (hN:Norm1 f) {z:Pl} {r:ℝ} (hz:‖z‖≤ 20) (hr:0< r) (hr':r≤ 20) (c:ℝ) {w:ℝ} (hw0:0< w) (hw:w≤ 1/8) :
  mu f (NN z r∩ Arc c w)≤ aa (2* (4* 164* (r+ 164* w))):=by
 set X:=NN z r∩ Arc c w
 let Y:Set (ℝ × ℝ):={l | |l.1| ≤ 1∧ 1/2≤ |ap ℝ (nV l.2) (eV c)|}
 have mY:MeasurableSet Y:=by
  have:=nV_c
  have g1:IsClosed {l:ℝ × ℝ | |l.1| ≤ 1}:=bQ (by fun_prop) (by fun_prop)
  have g2:IsClosed {l:ℝ × ℝ | 1/2≤ |ap ℝ (nV l.2) (eV c)|}:=bQ (by fun_prop) (by fun_prop)
  exact (g1.inter g2).measurableSet
 let E:Set Pl:={y | |ap ℝ (y- z) (nV c)| ≤ r+ 164* w∧ |ap ℝ (y- z) (eV c)| ≤ 164}
 have mE:MeasurableSet E:=by
  have g1:IsClosed {y:Pl | |ap ℝ (y- z) (nV c)| ≤ r+ 164* w}:=bQ (by fun_prop) (by fun_prop)
  have g2:IsClosed {y:Pl | |ap ℝ (y- z) (eV c)| ≤ 164}:=bQ (by fun_prop) (by fun_prop)
  exact (g1.inter g2).measurableSet
 have:SFinite (mu f):=by unfold mu;infer_instance
 have h:=wp3_inter hf (X ×ˢ Y) (((NN_m _ _).inter (Arc_m _ _)).prod mY) E mE (by
  rintro ⟨⟨p,t⟩,⟨q,s⟩⟩ ⟨⟨a1,a2⟩,⟨a3,a4⟩⟩ y e1 e2
  simp only at e1 e2
  change |ap ℝ z (nV t)- p| ≤ r at a1;change |sin (t- c)| ≤ w at a2;change |q| ≤ 1 at a3;change 1/2≤ |ap ℝ (nV s) (eV c)| at a4
  have a4:1/2≤ |sin (s- c)|:=by
   rw [show ap ℝ (nV s) (eV c)= -sin (s- c) by rw [inn,sin_sub];simp [nV,eV];ring,dC] at a4;exact a4
  have b1:|ap ℝ (y- z) (nV t)| ≤ r:=by rw [inner_sub_left,e1,abs_sub_comm];exact a1
  have b2:|ap ℝ (y- z) (nV s)| ≤ 21:=by
   rw [inner_sub_left,e2];refine (abs_sub _ _).trans ?_;linarith [ip_le4 z s]
  have b3:1/4≤ |sin (s- t)|:=by
   have e:sin (s- c)= sin (s- t)* cos (t- c)+ cos (s- t)* sin (t- c):=by rw [← sin_add];congr 1;ring
   have h1:|sin (s- c)| ≤ |sin (s- t)| + |sin (t- c)|:=by
    rw [e];refine (abs_add_le _ _).trans ?_
    rw [bc,bc]
    nlinarith [abs_cos_le_one (t- c),abs_cos_le_one (s- t),al (sin (s- t)),al (sin (t- c))]
   linarith
  have b4:=ee_le (y- z) s t
  have b5:‖y- z‖≤ 164:=by nlinarith [aJ (y- z)]
  refine ⟨?_,(ie_le _ _).trans b5⟩
  rw [fr _ t c];refine (abs_add_le _ _).trans ?_
  rw [bc,bc]
  have:=(ie_le (y- z) t).trans b5
  nlinarith [abs_cos_le_one (t- c),al (cos (t- c)),al (sin (t- c)),al (ap ℝ (y- z) (nV t)),al (ap ℝ (y- z) (eV t))])
 rw [Measure.prod_prod] at h
 have h2:mu f X* aa (1/2)≤ aa (2* (r+ 164* w))* aa (2* 164):=
  ((ax (hN (eV c) (n_e c)) _).trans h).trans (rec_ar z c _ _)
 rw [← ad (by positivity)] at h2
 refine (ENNReal.mul_le_mul_iff_left (c:=aa (1/2)) (by simp) au).1 (h2.trans (bz ?_))
 rw [← ad (by positivity)];congr 1;ring
lemma t_ae {f:ℝ→ ℝ→ ℝ} (hf:LL f):∀ᵐ l ∂(mu f),l.2∈ Ico 0 π:=by
 have:=mu_ae hf (Z:={l | l.2 ∉ Ico 0 π}) (co.compl.preimage ba) (by
  filter_upwards [bK co] with t ht;exact .of_forall fun p h=> h ht)
 exact this.mono fun l h=> not_not.1 h
lemma tot:∃ C:ℝ,0< C∧ ∀ f,LL1 f→ Norm1 f→ ∀ (z:Pl) (r:ℝ),‖z‖≤ 20→ r≤ 20→ mu f (NN z r)≤ aa C:=by
 refine ⟨26* (2* (4* 164* (20+ 164* (1/8)))),by norm_num,fun f hf hN z r hz hr=> ?_⟩
 have h1:mu f (NN z r)≤ mu f (⋃ k∈ Finset.range 26,NN z 20∩ Arc (k* (π/ 26)) (1/8)):=by
  refine measure_mono_ae ((t_ae hf.toLL).mono fun l ht hl=> ?_)
  have p:0< π/ 26:=by positivity
  have q:0≤ l.2/ (π/ 26):=div_nonneg ht.1 p.le
  refine mem_iUnion₂.2 ⟨⌊l.2/ (π/ 26)⌋₊,?_,bD (show |_| ≤ r from hl) hr,?_⟩
  ·rw [Finset.mem_range,Nat.floor_lt q,div_lt_iff₀ p];push_cast;linarith [ht.2]
  ·change |sin _| ≤ _
   have a1:=(cx p).1 (Nat.floor_le q);have a2:=(div_lt_iff₀ p).1 (Nat.lt_floor_add_one (l.2/ (π/ 26)))
   refine (abs_sin_le_abs).trans ?_
   rw [bm (by linarith)];linarith [pi_lt_d2]
 refine h1.trans ((measure_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun k _=> D1a hf hN hz (by norm_num) bJ _ (by norm_num) bJ).trans ?_))
 rw [Finset.card_range,nsmul_eq_mul,ad (by norm_num:(0:ℝ)≤ 26)];simp
lemma D1:∃ C:ℝ,0< C∧ ∀ f,LL1 f→ Norm1 f→ ∀ (z:Pl) (r:ℝ),‖z‖≤ 20→ 0< r→ r≤ 20→ ∀ c w:ℝ,0< w →
  mu f (NN z r∩ Arc c w)≤ aa (C* (r+ w)):=by
 obtain ⟨C,hC,h⟩:=tot
 refine ⟨8* C+ 8* 164* 164,by positivity,fun f hf hN z r hz hr hr' c w hw=> ?_⟩
 by_cases h1:w≤ 1/8
 ·refine (D1a hf hN hz hr hr' c hw h1).trans (af ?_)
  nlinarith [mul_pos hC hr,mul_pos hC hw]
 ·refine (bU inter_subset_left).trans ((h f hf hN z r hz hr').trans (af ?_))
  nlinarith [mul_pos hC hr,not_le.1 h1]
lemma geo {z y:Pl} {p t q s r c w:ℝ} (w0:0< w) (e1:ap ℝ y (nV t)= p) (e2:ap ℝ y (nV s)= q)
  (a1:|ap ℝ z (nV t)- p| ≤ r) (a2:|sin (t- c)| ≤ w) (a3:|ap ℝ z (nV s)- q| ≤ r) (a4:w/ 2< |sin (s- t)|) :
  |ap ℝ (y- z) (nV c)| ≤ 5* r∧ |ap ℝ (y- z) (eV c)| ≤ 4* r/ w:=by
 have b1:|ap ℝ (y- z) (nV t)| ≤ r:=by rw [inner_sub_left,e1,abs_sub_comm];exact a1
 have b2:|ap ℝ (y- z) (nV s)| ≤ r:=by rw [inner_sub_left,e2,abs_sub_comm];exact a3
 have b4:=ee_le (y- z) s t
 have r0:=(al _).trans b1
 have b5:‖y- z‖≤ 4* r/ w:=by rw [cx w0];nlinarith [aJ (y- z)]
 refine ⟨?_,(ie_le _ _).trans b5⟩
 rw [fr _ t c];refine (abs_add_le _ _).trans ?_
 rw [bc,bc]
 have b6:=(ie_le (y- z) t).trans b5
 have b7:|ap ℝ (y- z) (eV t)| * |sin (t- c)| ≤ 4* r/ w* w:=dw b6 a2 (al _) (by positivity)
 rw [div_mul_cancel₀ _ w0.ne'] at b7
 nlinarith [abs_cos_le_one (t- c),al (cos (t- c)),al (ap ℝ (y- z) (nV t))]
lemma D2p {f:ℝ→ ℝ→ ℝ} (hf:LL1 f) {Y:Set (ℝ × ℝ)} (mY:MeasurableSet Y) (hY:mu f Y< ⊤) {z:Pl} {r c w N:ℝ} (hr:0< r) (w0:0< w)
  (hz:Y⊆ NN z r) (hN:N= (mu f).real Y) (hc:N/ 2≤ (mu f).real (Y∩ Arc c w)) (hk:∀ c,(mu f).real (Y∩ Arc c (w/ 2))< N/ 2) :
  N^ 2* w≤ 320* r^ 2:=by
 have sf:SFinite (mu f):=by unfold mu;infer_instance
 have N0:0≤ N:=hN ▸ measureReal_nonneg
 set Y1:=Y∩ Arc c w
 have mY1:MeasurableSet Y1:=mY.inter (Arc_m _ _)
 let X:Set ((ℝ × ℝ) × (ℝ × ℝ)):={q | q.1∈ Y1∧ q.2∈ Y∧ w/ 2< |sin (q.2.2- q.1.2)|}
 have mX:MeasurableSet X:=(mY1.preimage bh).inter ((mY.preimage ba).inter
  (measurableSet_lt (f:=fun _=> w/ 2) (g:=fun q:(ℝ × ℝ) × (ℝ × ℝ)=> |sin (q.2.2- q.1.2)|) (by fun_prop) (by fun_prop)))
 let E:Set Pl:={y | |ap ℝ (y- z) (nV c)| ≤ 5* r∧ |ap ℝ (y- z) (eV c)| ≤ 4* r/ w}
 have mE:MeasurableSet E:=by
  have g1:IsClosed {y:Pl | |ap ℝ (y- z) (nV c)| ≤ 5* r}:=bQ (by fun_prop) (by fun_prop)
  have g2:IsClosed {y:Pl | |ap ℝ (y- z) (eV c)| ≤ 4* r/ w}:=bQ (by fun_prop) (by fun_prop)
  exact (g1.inter g2).measurableSet
 have a1:=wp3_inter hf X mX E mE (fun q hq y e1 e2=> geo w0 e1 e2 (hz hq.1.1) hq.1.2 (hz hq.2.1) hq.2.2)
 have a2:aa (N/ 2)* aa (N/ 2)≤ ((mu f).prod (mu f)) X:=by
  rw [Measure.prod_apply mX]
  calc
   _≤ aa (N/ 2)* mu f Y1:=by
     gcongr;rw [ENNReal.ofReal_le_iff_le_toReal ((bU inter_subset_left).trans_lt hY).ne];exact hc
   _= ∫⁻ l in Y1,aa (N/ 2) ∂(mu f):=by rw [bB]
   _≤ ∫⁻ l in Y1,mu f (Prod.mk l ⁻¹' X) ∂(mu f):=bb mY1 fun l hl=> by
     have e:Prod.mk l ⁻¹' X= Y \ (Y∩ Arc l.2 (w/ 2)):=by
      ext q;simp only [X,mem_preimage,dg,Set.mem_sdiff,mem_inter_iff,Arc]
      constructor
      ·rintro ⟨_,h2,h3⟩;exact ⟨h2,fun h=> absurd h.2 (not_le.2 h3)⟩
      ·rintro ⟨h2,h3⟩;exact ⟨hl,h2,not_le.1 fun h=> h3 ⟨h2,h⟩⟩
     rw [e,ENNReal.ofReal_le_iff_le_toReal ((bU sdiff_subset).trans_lt hY).ne]
     change _≤ (mu f).real _
     rw [measureReal_sdiff inter_subset_left (mY.inter (Arc_m _ _)) hY.ne]
     have:=hk l.2;linarith
   _≤ _:=c4 _ _
 have a3:=(a2.trans a1).trans (rec_ar z c _ _)
 rw [← ad (by positivity),← ad (by positivity),cy (by positivity)] at a3
 have:=aC a3 w0.le
 have e:2* (5* r)* (2* (4* r/ w))* w= 80* r^ 2:=by field_simp;ring
 rw [e] at this;linarith
lemma D2a {f:ℝ→ ℝ→ ℝ} (hf:LL1 f) {Y:Set (ℝ × ℝ)} (mY:MeasurableSet Y) (hY:mu f Y< ⊤) {z:Pl} {r B lam:ℝ} (hr:0< r) (hB:0< B) (hl:0< lam)
  (hz:Y⊆ NN z r) (h:∀ c w:ℝ,0< w→ (mu f).real (Y∩ Arc c w)≤ B* (r+ lam* w)) :
  (mu f).real Y≤ 4* B* r∨ (mu f).real Y^ 3≤ 1280* B* lam* r^ 2:=by
 set N:=(mu f).real Y with hN
 have N0:0≤ N:=measureReal_nonneg
 by_cases hall:∀ k:ℕ,∃ c,N/ 2≤ (mu f).real (Y∩ Arc c ((1/2)^ k))
 ·left
  have:∀ k:ℕ,N/ 2≤ B* (r+ lam* (1/2)^ k):=fun k=> by obtain ⟨c,hc⟩:=hall k;exact hc.trans (h c _ (by positivity))
  have lim:Tendsto (fun k:ℕ=> B* (r+ lam* (1/2:ℝ)^ k)) atTop (𝓝 (B* (r+ lam* 0))):=
   ((((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _).const_add _).const_mul _)
  have:=ge_of_tendsto' lim this
  nlinarith [mul_pos hB hr]
 ·by_cases hs:N≤ 4* B* r
  ·exact .inl hs
  right
  push Not at hall hs
  classical
  have hk:=Nat.find_spec hall
  set k:=Nat.find hall
  have k0:k≠ 0:=by
   intro h0;rw [h0] at hk
   have:Y∩ Arc 0 ((1/2)^ 0)= Y:=inter_eq_left.2 fun l _=> by change |sin _| ≤ _;simpa using abs_sin_le_one _
   have:=hk 0;rw [‹Y∩ _= Y›] at this;linarith
  have hg:=Nat.find_min hall (Nat.sub_one_lt k0)
  push Not at hg
  obtain ⟨c,hc⟩:=hg
  set w:ℝ:=(1/2)^ (k- 1) with hw
  have w0:0< w:=by positivity
  have w2:(1/2:ℝ)^ k= w/ 2:=by rw [hw];nth_rw 1 [← Nat.succ_pred_eq_of_ne_zero k0];rw [pow_succ];simp;ring
  rw [w2] at hk
  have a4:=D2p hf mY hY hr w0 hz hN hc hk
  have a5:=hc.trans (h c w w0)
  have a6:N≤ 4* B* lam* w:=by linarith
  calc
   N^ 3= N^ 2* N:=by ring
   _≤ N^ 2* (4* B* lam* w):=by gcongr
   _= 4* B* lam* (N^ 2* w):=by ring
   _≤ 4* B* lam* (320* r^ 2):=by gcongr
   _= _:=by ring
lemma cr {N K x r:ℝ} (hN:0≤ N) (hK:0≤ K) (hx:0< x) (hr:0< r) (h:N^ 3≤ K* x* r^ 2):N≤ (K+ 1)* (x^ (1/3:ℝ)* r^ (2/3:ℝ)):=by
 rw [← pow_le_pow_iff_left₀ hN (by positivity) three_ne_zero,cO,cO,← aQ (x^ _),← aQ (r^ _),
  ← bk hx.le,← bk hr.le,show (1/3:ℝ)* (3:ℕ)= 1 by norm_num,show (2/3:ℝ)* (3:ℕ)= (2:ℕ) by norm_num,dy,aQ,← aL]
 refine h.trans ?_
 gcongr
 nlinarith [aU K,pow_nonneg hK 3]
lemma toR {f:ℝ→ ℝ→ ℝ} {Z:Set (ℝ × ℝ)} {x:ℝ} (hx:0≤ x) (h:mu f Z≤ aa x):(mu f).real Z≤ x:=
 ENNReal.toReal_le_of_le_ofReal hx h
lemma ofR {f:ℝ→ ℝ→ ℝ} {Z:Set (ℝ × ℝ)} {x:ℝ} (hZ:mu f Z< ⊤) (h:(mu f).real Z≤ x):mu f Z≤ aa x:=by
 rw [← ENNReal.ofReal_toReal hZ.ne];exact af h
lemma wp4_N:∃ C:ℝ,∀ f,LL1 f→ Norm1 f→ ∀ (z:Pl) (r:ℝ),‖z‖≤ 10→ 0< r→ r≤ 10 →
  mu f {l | |ap ℝ z (nV l.2)- l.1| ≤ r}≤ aa (C* (r+ r^ (2/3:ℝ))):=by
 obtain ⟨B,hB,h⟩:=D1
 refine ⟨4* B+ (1280* B+ 1),fun f hf hN z r hz hr hr'=> ?_⟩
 change mu f (NN z r)≤ _
 have fin:mu f (NN z r)< ⊤:=(bU (NN_P (a:=20) (by linarith))).trans_lt (Pfin hf.toLL 20)
 have p:0< r^ (2/3:ℝ):=by positivity
 refine ofR fin ?_
 rcases D2a hf (NN_m z r) fin hr hB one_pos (z:=z) subset_rfl (fun c w hw=> toR (by positivity) (by
  simpa using h f hf hN z r (by linarith) hr (by linarith) c w hw)) with h1 | h1
 ·nlinarith [mul_pos hB p,mul_pos hB hr]
 ·have:=cr measureReal_nonneg (by positivity) one_pos hr h1
  rw [Real.one_rpow,dh] at this
  nlinarith [mul_pos hB p,mul_pos hB hr]
def NS (z:Pl) (r:ℝ):Set (ℝ × ℝ):={l | |l.1| ≤ 8}∩ NN z r
lemma wp4_D3:∃ C:ℝ,0< C∧ ∀ f,LL1 f→ Norm1 f→ ∀ (z:Pl) (r:ℝ),0< r →
  mu f (NS z r)≤ aa (C* ((1+ ‖z‖)^ (1/3:ℝ)* r^ (2/3:ℝ))):=by
 obtain ⟨B,hB,hD⟩:=D1
 obtain ⟨T,hT,hTt⟩:=tot
 have P8:∀ f,LL1 f→ Norm1 f→ mu f {l | |l.1| ≤ 8}≤ aa T:=fun f hf hN =>
  (bU fun l hl=> by change |ap ℝ (0:Pl) _- _| ≤ _;simpa using hl).trans (hTt f hf hN 0 8 (by simp) (by norm_num))
 set K:=2* B+ T
 have hK:0< K:=by positivity
 refine ⟨T+ 4* K+ (1280* K+ 1),by positivity,fun f hf hN z r hr=> ?_⟩
 have mP:MeasurableSet {l:ℝ × ℝ | |l.1| ≤ 8}:=(bQ (by fun_prop) a7).measurableSet
 have mY:MeasurableSet (NS z r):=mP.inter (NN_m z r)
 have fin:mu f (NS z r)< ⊤:=(bU inter_subset_left).trans_lt (Pfin hf.toLL 8)
 have z0:=aJ z
 set x:=1+ ‖z‖
 have x1:1≤ x^ (1/3:ℝ):=Real.one_le_rpow (by simp [x]) (by norm_num)
 have p:0< r^ (2/3:ℝ):=by positivity
 have px:r^ (2/3:ℝ)≤ x^ (1/3:ℝ)* r^ (2/3:ℝ):=le_mul_of_one_le_left p.le x1
 by_cases hr1:1≤ r
 ·refine (bU inter_subset_left).trans ((P8 f hf hN).trans (af ?_))
  have:1≤ r^ (2/3:ℝ):=Real.one_le_rpow hr1 (by norm_num)
  nlinarith [mul_pos hK p]
 have rp:r≤ r^ (2/3:ℝ):=by
  have:=bX hr (not_le.1 hr1).le (show (2/3:ℝ)≤ 1 by norm_num);rwa [dy] at this
 have arc:∀ c w:ℝ,0< w→ (mu f).real (NS z r∩ Arc c w)≤ K* (r+ x* w):=by
  intro c w hw
  refine toR (by positivity) ?_
  rcases (NS z r∩ Arc c w).eq_empty_or_nonempty with h0 | ⟨⟨p0,t0⟩,⟨a1,a2⟩,a3⟩
  ·rw [h0];simp
  set r':=2* r+ 2* ‖z‖* w
  by_cases h5:r'≤ 20
  ·have sub:NS z r∩ Arc c w⊆ NN (p0• nV t0) r'∩ Arc c w:=by
    rintro ⟨q,t⟩ ⟨⟨_,b2⟩,b3⟩
    refine ⟨?_,b3⟩
    change |ap ℝ z (nV t)- q| ≤ r at b2;change |ap ℝ z (nV t0)- p0| ≤ r at a2
    change |sin (t0- c)| ≤ w at a3;change |sin (t- c)| ≤ w at b3
    change |ap ℝ (p0• nV t0) (nV t)- q| ≤ r'
    have e1:ap ℝ (p0• nV t0) (nV t)= p0* cos (t0- t):=by simpa using inn_ne p0 0 t0 t
    have e2:=fr z t0 t
    have e3:|sin (t0- t)| ≤ 2* w:=by
     rw [show t0- t= (t0- c)- (t- c) by ring,sin_sub]
     refine (abs_sub _ _).trans ?_;rw [bc,bc]
     nlinarith [abs_cos_le_one (t- c),abs_cos_le_one (t0- c),al (sin (t0- c)),al (sin (t- c))]
    rw [e1,show p0* cos (t0- t)- q= (ap ℝ z (nV t)- q)- (ap ℝ z (nV t0)- p0)* cos (t0- t)- ap ℝ z (eV t0)* sin (t0- t) by rw [e2];ring]
    refine (abs_sub _ _).trans ((add_le_add_left (abs_sub _ _) _).trans ?_)
    rw [bc,bc]
    have k1:|ap ℝ z (nV t0)- p0| * |cos (t0- t)| ≤ r* 1:=dw a2 (abs_cos_le_one _) (al _) hr.le
    have k2:|ap ℝ z (eV t0)| * |sin (t0- t)| ≤ ‖z‖* (2* w):=dw (ie_le _ _) e3 (al _) z0
    simp only [r'];linarith
   refine (bU sub).trans ((hD f hf hN _ r' ?_ (by positivity) h5 c w hw).trans (af ?_))
   ·rw [bR,n_n,bW];exact bD (show |p0| ≤ 8 from a1) (by norm_num)
   ·simp only [r',x,K]
    nlinarith [mul_pos hB hr,mul_pos hB hw,aV z0 hw.le,aV hB.le (aV z0 hw.le),mul_pos hT hr,mul_pos hT hw,aV hT.le (aV z0 hw.le)]
  ·refine (bU (inter_subset_left.trans inter_subset_left)).trans ((P8 f hf hN).trans (af ?_))
   have:10≤ r+ x* w:=by simp only [r',x] at h5 ⊢;nlinarith
   simp only [K];nlinarith
 refine ofR fin ?_
 rcases D2a hf mY fin hr hK (by positivity:0< x) inter_subset_right arc with h1 | h1
 ·nlinarith [mul_pos hK p,mul_pos hK hr,aV hT.le (p.le.trans px),aV hK.le (sub_nonneg.2 px),aV hK.le (sub_nonneg.2 rp)]
 ·have:=cr measureReal_nonneg (by positivity) (by positivity) hr h1
  nlinarith [aV hT.le (p.le.trans px),aV hK.le (p.le.trans px)]
def kk4 (s:ℝ):ℝ:=min (√s)⁻¹ s⁻¹
lemma kk04 {s:ℝ} (h:0≤ s):0≤ kk4 s:=le_min (by positivity) (by positivity)
lemma kk_m:Measurable kk4:=by unfold kk4;fun_prop
lemma logk' {d d' H:ℝ} (hH:0< H) (hd:0< d) (h:d≤ d') (h':d'- d≤ H):|bL (d'/ d)| ≤ 2* kk4 (d/ H):=by
 have x0:0< H/ d:=by positivity
 have h1:d'/ d≤ 1+ H/ d:=by rw [bN hd];field_simp;linarith
 have h2:1≤ d'/ d:=(one_le_div hd).2 h
 have h3:=Real.log_le_log (by linarith) h1
 rw [bm (Real.log_nonneg h2),kk4,← Real.sqrt_inv,inv_div]
 have s0:=dz (H/ d);have s1:=Real.sq_sqrt x0.le
 rw [mul_min_of_nonneg _ _ (by norm_num)]
 refine le_min ?_ ?_
 ·have h4:bL (1+ H/ d)≤ bL ((1+ √(H/ d))^ 2):=Real.log_le_log (by positivity) (by nlinarith)
  rw [Real.log_pow] at h4;have:=Real.log_le_sub_one_of_pos (show 0< 1+ √(H/ d) by positivity);push_cast at h4;linarith
 ·have:=Real.log_le_sub_one_of_pos (show 0< 1+ H/ d by positivity);linarith
lemma logk {d d' H:ℝ} (hH:0< H) (hd:0≤ d) (hd':0≤ d') (h:|d- d'| ≤ H):|bL (d'/ d)| ≤ 2* kk4 (d/ H)+ 2* kk4 (d'/ H):=by
 have a1:=kk04 (div_nonneg hd hH.le);have a2:=kk04 (div_nonneg hd' hH.le)
 rcases hd.eq_or_lt with rfl | hd
 ·rw [div_zero,Real.log_zero,abs_zero];linarith
 rcases hd'.eq_or_lt with rfl | hd'
 ·rw [zero_div,Real.log_zero,abs_zero];linarith
 rw [b9] at h
 rcases le_total d d' with h1 | h1
 ·linarith [logk' hH hd h1 (by linarith)]
 ·have:=logk' hH hd' h1 (by linarith)
  rw [← dC,← Real.log_inv,inv_div];linarith
def aj (j:ℕ):ℝ:=√(2^ (j+ 1))
def bj (j:ℕ):ℝ:=(1/2)^ j
lemma kk_sum {s:ℝ} (hs:0≤ s):aa (kk4 s)≤ ∑' j:ℕ,((if s≤ (1/2)^ j then aa (aj j) else 0)+ (if s≤ 2^ (j+ 1) then aa (bj j) else 0)):=by
 rcases hs.eq_or_lt with rfl | hs
 ·simp [kk4]
 rcases le_total s 1 with h | h
 ·obtain ⟨n,h1,h2⟩:=exists_nat_pow_near_of_lt_one hs h (show (0:ℝ)< 1/2 by norm_num) (by norm_num)
  refine bD ?_ (ENNReal.le_tsum n)
  rw [if_pos h2]
  refine le_add_right (af ((min_le_left _ _).trans ?_))
  rw [aj,← Real.sqrt_inv]
  refine Real.sqrt_le_sqrt ?_
  rw [inv_le_comm₀ hs (by positivity),← inv_pow];norm_num at h1 ⊢;exact h1.le
 ·obtain ⟨n,h1,h2⟩:=exists_nat_pow_near h (show (1:ℝ)< 2 by norm_num)
  refine bD ?_ (ENNReal.le_tsum n)
  rw [if_pos h2.le]
  refine le_add_left (af ((min_le_right _ _).trans ?_))
  rw [bj,one_div,inv_pow];exact inv_anti₀ (by positivity) h1
def cj (j:ℕ):ℝ:=aj j* ((1/2)^ j)^ (2/3:ℝ)+ bj j* (2^ (j+ 1))^ (2/3:ℝ)
lemma cj0 (j:ℕ):0≤ cj j:=by unfold cj aj bj;positivity
lemma cj_s:Summable cj:=by
 have e:∀ j,cj j= √2* (√2* (1/2:ℝ)^ (2/3:ℝ))^ j+ 2^ (2/3:ℝ)* ((1/2)* (2:ℝ)^ (2/3:ℝ))^ j:=fun j=> by
  unfold cj aj bj
  rw [pow_succ,Real.sqrt_mul (by positivity),ck (by positivity) (by norm_num),← Real.rpow_natCast_mul (by norm_num),← Real.rpow_natCast_mul (by norm_num),
   bS (j:ℝ),Real.rpow_mul_natCast (by norm_num),Real.rpow_mul_natCast (by norm_num),cO,cO,
   show √((2:ℝ)^ j)= √2^ j by conv_rhs=> rw [← Real.sqrt_sq (by positivity:0≤ √2^ j),← pow_mul,bS,pow_mul,Real.sq_sqrt (by norm_num)]]
  ring
 rw [funext e]
 have q:∀ n:ℕ,n≠ 0→ ∀ x:ℝ,0≤ x→ x^ n= 1/2→ Summable fun j:ℕ=> x^ j:=fun n hn x hx h =>
  summable_geometric_of_lt_one hx ((pow_lt_one_iff_of_nonneg hx hn).1 (by rw [h];norm_num))
 refine ((q 6 (by norm_num) _ (by positivity) ?_).mul_left _).add ((q 3 (by norm_num) _ (by positivity) ?_).mul_left _)
 ·rw [cO,← Real.rpow_mul_natCast (by norm_num),show √2^ 6= (√2^ 2)^ 3 by ring,Real.sq_sqrt (by norm_num),show (2/3:ℝ)* (6:ℕ)= (4:ℕ) by norm_num,aQ];norm_num
 ·rw [cO,← Real.rpow_mul_natCast (by norm_num),show (2/3:ℝ)* (3:ℕ)= (2:ℕ) by norm_num,aQ];norm_num
def dd (z:Pl) (l:ℝ × ℝ):ℝ:=|ap ℝ z (nV l.2)- l.1|
lemma dd_c (z:Pl):Continuous (dd z):=(((ip_c3 z).comp bt).sub cF).abs
lemma P8m:MeasurableSet {l:ℝ × ℝ | |l.1| ≤ 8}:=(bQ (by fun_prop) a7).measurableSet
lemma Kz:∃ C:ℝ,0< C∧ ∀ f,LL1 f→ Norm1 f→ ∀ (z:Pl) (H:ℝ),0< H →
  ∫⁻ l in {l:ℝ × ℝ | |l.1| ≤ 8},aa (kk4 (dd z l/ H)) ∂(mu f)≤ aa (C* ((1+ ‖z‖)^ (1/3:ℝ)* H^ (2/3:ℝ))):=by
 obtain ⟨C,hC,h⟩:=wp4_D3
 refine ⟨C* (∑' j,cj j+ 1),mul_pos hC (add_pos_of_nonneg_of_pos (tsum_nonneg cj0) one_pos),fun f hf hN z H hH=> ?_⟩
 have m1:∀ r:ℝ,MeasurableSet {l:ℝ × ℝ | dd z l/ H≤ r}:=fun r=> (bQ ((dd_c z).div_const H) a7).measurableSet
 have b:∀ (r:ℝ) (x:ENNReal),0< r→ ∫⁻ l in {l:ℝ × ℝ | |l.1| ≤ 8},(if dd z l/ H≤ r then x else 0) ∂(mu f) ≤
   x* aa (C* ((1+ ‖z‖)^ (1/3:ℝ)* (H^ (2/3:ℝ)* r^ (2/3:ℝ)))):=fun r x hr=> by
  have e:(fun l=> if dd z l/ H≤ r then x else 0)= {l:ℝ × ℝ | dd z l/ H≤ r}.indicator fun _=> x:=by ext l;simp [indicator]
  rw [e,lintegral_indicator_const (m1 r),Measure.restrict_apply (m1 r)]
  gcongr
  rw [← ck hH.le hr.le]
  refine bD (bU fun l hl=> ?_) (h f hf hN z (H* r) (by positivity))
  exact ⟨hl.2,by have:=hl.1;rw [dg,bN hH,bS] at this;exact this⟩
 refine (ah (g:=fun l=> ∑' j:ℕ,((if dd z l/ H≤ (1/2)^ j then aa (aj j) else 0)+ (if dd z l/ H≤ 2^ (j+ 1) then aa (bj j) else 0)))
  fun l=> kk_sum (div_nonneg (al _) hH.le)).trans ?_
 have mi:∀ (r:ℝ) (x:ENNReal),Measurable fun l:ℝ × ℝ=> if dd z l/ H≤ r then x else 0:=fun r x=> Measurable.ite (m1 r) an an
 rw [lintegral_tsum fun j=> by exact ((mi _ _).add (mi _ _)).aemeasurable]
 have c:∀ j,∫⁻ l in {l:ℝ × ℝ | |l.1| ≤ 8},((if dd z l/ H≤ (1/2)^ j then aa (aj j) else 0)+ (if dd z l/ H≤ 2^ (j+ 1) then aa (bj j) else 0)) ∂(mu f) ≤
   aa (C* ((1+ ‖z‖)^ (1/3:ℝ)* H^ (2/3:ℝ))* cj j):=fun j=> by
  have a0:0≤ aj j:=dz _
  have b0:0≤ bj j:=by unfold bj;positivity
  rw [aK (mi _ _)]
  refine (bu (b _ _ (by positivity)) (b _ _ (by positivity))).trans (bz ?_)
  rw [← ad a0,← ad b0,← aR (by positivity) (by positivity)]
  congr 1;unfold cj;ring
 refine (ENNReal.tsum_le_tsum c).trans ?_
 rw [← ENNReal.ofReal_tsum_of_nonneg (fun j=> aV (by positivity) (cj0 j)) (cj_s.mul_left _),tsum_mul_left]
 refine af ?_
 have:0≤ C* ((1+ ‖z‖)^ (1/3:ℝ)* H^ (2/3:ℝ)):=by positivity
 nlinarith
def lg (h z:Pl) (l:ℝ × ℝ):ℝ:=bL (|ap ℝ (z+ h) (nV l.2)- l.1| / |ap ℝ z (nV l.2)- l.1|)
lemma lg_m (h z:Pl):Measurable (lg h z):=Real.measurable_log.comp ((dd_c (z+ h)).measurable.div (dd_c z).measurable)
lemma lg_bd {h:Pl} (h0:h≠ 0) (z:Pl) (l:ℝ × ℝ):|lg h z l| ≤ 2* kk4 (dd z l/ ‖h‖)+ 2* kk4 (dd (z+ h) l/ ‖h‖):=by
 refine logk (aW.2 h0) (al _) (al _) ((abs_abs_sub_abs_le_abs_sub _ _).trans ?_)
 rw [show ap ℝ z (nV l.2)- l.1- (ap ℝ (z+ h) (nV l.2)- l.1)= -ap ℝ h (nV l.2) by rw [inner_add_left];ring,dC]
 exact ip_le4 _ _
lemma D4:∃ C:ℝ,0< C∧ ∀ f,LL1 f→ Norm1 f→ ∀ h z:Pl,h≠ 0→ ‖h‖≤ 1→ ∀ c:ℝ × ℝ→ ℝ,Measurable c→ (∀ l,0≤ c l∧ c l≤ 1) →
  (∀ l,8< |l.1| → c l= 0)→ aN (fun l=> c l* lg h z l) (mu f) ∧
   ∫ l,|c l* lg h z l| ∂(mu f)≤ C* ((1+ ‖z‖)^ (1/3:ℝ)* ‖h‖^ (2/3:ℝ)):=by
 obtain ⟨C,hC,hK⟩:=Kz
 refine ⟨6* C,by positivity,fun f hf hN h z h0 h1 c mc c01 c8=> ?_⟩
 have hp:=aW.2 h0
 have mk:∀ z,Measurable fun l=> aa (kk4 (dd z l/ ‖h‖)):=fun z=> (kk_m.comp ((dd_c z).measurable.div_const _)).ennreal_ofReal
 have z1:(1+ ‖z+ h‖)^ (1/3:ℝ)≤ 2* (1+ ‖z‖)^ (1/3:ℝ):=by
  refine (Real.rpow_le_rpow (by positivity) (show 1+ ‖z+ h‖≤ 2* (1+ ‖z‖) by linarith [cQ z h,aJ z]) (by norm_num)).trans ?_
  rw [ck (by norm_num) (by positivity)];gcongr
  exact (a9 (by norm_num) (by norm_num:(1/3:ℝ)≤ 1)).trans (by simp)
 have key:∫⁻ l,‖c l* lg h z l‖ₑ ∂(mu f)≤ aa (6* C* ((1+ ‖z‖)^ (1/3:ℝ)* ‖h‖^ (2/3:ℝ))):=by
  calc
   _≤ ∫⁻ l in {l:ℝ × ℝ | |l.1| ≤ 8},(aa 2* aa (kk4 (dd z l/ ‖h‖))+ aa 2* aa (kk4 (dd (z+ h) l/ ‖h‖))) ∂(mu f):=by
     rw [← aM P8m]
     refine ah fun l=> ?_
     have k1:0≤ kk4 (dd z l/ ‖h‖):=kk04 (div_nonneg (al _) hp.le)
     have k2:0≤ kk4 (dd (z+ h) l/ ‖h‖):=kk04 (div_nonneg (al _) hp.le)
     by_cases hl:|l.1| ≤ 8
     ·rw [ag (by exact hl),← ad dk,← ad dk,← aR (aV dk k1) (aV dk k2),
       c7,bc,bm (c01 l).1]
      exact af ((bv (al _) (c01 l).2).trans (lg_bd h0 z l))
     ·rw [c8 l (not_le.1 hl)];simp
   _≤ _:=by
     rw [aK ((mk z).const_mul _),ay _ (mk z),ay _ (mk (z+ h))]
     refine (bu (ax (hK f hf hN z _ hp) _) (ax (hK f hf hN (z+ h) _ hp) _)).trans ?_
     rw [← ad dk,← ad dk,← aR (by positivity) (by positivity)]
     refine af ?_
     have:=aw z1 (by positivity:0≤ 2* C* ‖h‖^ (2/3:ℝ))
     linarith
 have i:aN (fun l=> c l* lg h z l) (mu f):=⟨(mc.mul (lg_m h z)).aestronglyMeasurable,key.trans_lt ENNReal.ofReal_lt_top⟩
 refine ⟨i,?_⟩
 have:=integral_norm_eq_lintegral_enorm i.1
 simp only [aP] at this
 rw [this];exact ENNReal.toReal_le_of_le_ofReal (by positivity) key
lemma chi01 (p:ℝ):0≤ chi p∧ chi p≤ 1:=by
 unfold chi;set u:=max 0 (min 1 ((|p| - 4)/ 4))
 have h0:0≤ u:=bp _ _;have h1:u≤ 1:=max_le c6 (min_le_left _ _)
 have h2:0≤ 1- u:=by linarith
 simp only
 constructor
 ·have:1- 10*u^3+ 15*u^4- 6*u^5= (1- u)^3* (1+ 3*u+ 6*u^2):=by ring
  rw [this];positivity
 ·have h3:0≤ u^3* (1+ 3*(1-u)+ 6*(1-u)^2):=by positivity
  nlinarith
lemma chi8 {p:ℝ} (h:8< |p|):chi p= 0:=by
 unfold chi;rw [min_eq_left (by linarith),max_eq_right c6];norm_num
lemma mu_i {f:ℝ→ ℝ→ ℝ} (hf:LL f) {g:ℝ × ℝ→ ℝ} (hg:aN g (mu f)):∫ l,g l ∂(mu f)= ∫ t in (0:ℝ)..π,∫ p,g (p,t)* f p t:=by
 have m:=hf.fm
 unfold mu at hg ⊢
 rw [integrable_withDensity_iff_integrable_smul' m (.of_forall fun _=> ENNReal.ofReal_lt_top)] at hg
 rw [integral_withDensity_eq_integral_toReal_smul m (.of_forall fun _=> ENNReal.ofReal_lt_top),integral_prod_symm _ hg,aS bI.le,
  setIntegral_congr_set Ico_ae_eq_Ioc]
 simp only [ENNReal.toReal_ofReal (hf.pos _ _).le,smul_eq_mul,bS]
lemma chi_cut:Measurable (fun l:ℝ × ℝ=> chi l.1)∧ (∀ l:ℝ × ℝ,0≤ chi l.1∧ chi l.1≤ 1)∧ ∀ l:ℝ × ℝ,8< |l.1| → chi l.1= 0:=
 ⟨chi_c.measurable.comp bh,fun _=> chi01 _,fun _ h=> chi8 h⟩
lemma Vh_mu {f:ℝ→ ℝ→ ℝ} (hf:LL1 f) (hN:Norm1 f) {h:Pl} (h0:h≠ 0) (h1:‖h‖≤ 1) (z:Pl):Vh f h z= -(1/π)* ∫ l,chi l.1* lg h z l ∂(mu f):=by
 obtain ⟨C,-,hC⟩:=D4
 rw [mu_i hf.toLL (hC f hf hN h z h0 h1 _ chi_cut.1 chi_cut.2.1 chi_cut.2.2).1]
 unfold Vh lg;congr 2;ext t;congr 1;ext p;ring
lemma wp4_V:∃ C:ℝ,∀ f,LL1 f→ Norm1 f→ ∀ h z:Pl,h≠ 0→ ‖h‖≤ 1 →
  |Vh f h z| ≤ C* (1+ ‖z‖)^ (1/3:ℝ)* ‖h‖^ (2/3:ℝ):=by
 obtain ⟨C,hC,h⟩:=D4
 refine ⟨C,fun f hf hN k z k0 k1=> ?_⟩
 have:=(h f hf hN k z k0 k1 _ chi_cut.1 chi_cut.2.1 chi_cut.2.2).2
 rw [Vh_mu hf hN k0 k1,bc,dC,aI (by positivity),aL]
 refine bD ?_ ((abs_integral_le_integral_abs).trans this)
 exact bv (al _) (by rw [div_le_one bI];linarith [pi_gt_three])
lemma Vsym {f:ℝ→ ℝ→ ℝ} (hf:LL1 f) (hN:Norm1 f) {h k:Pl} (h0:h≠ 0) (h1:‖h‖≤ 1) (k0:k≠ 0) (k1:‖k‖≤ 1) (z:Pl) :
  Vh f h (z+ k)- Vh f h z= Vh f k (z+ h)- Vh f k z:=by
 obtain ⟨C,-,hC⟩:=D4
 have I:=fun (h z:Pl) (h0:h≠ 0) (h1:‖h‖≤ 1)=> (hC f hf hN h z h0 h1 _ chi_cut.1 chi_cut.2.1 chi_cut.2.2).1
 rw [Vh_mu hf hN h0 h1,Vh_mu hf hN h0 h1,Vh_mu hf hN k0 k1,Vh_mu hf hN k0 k1,← mul_sub,← mul_sub,← cI (I _ _ h0 h1) (I _ _ h0 h1),← cI (I _ _ k0 k1) (I _ _ k0 k1)]
 congr 1
 have ne:∀ z:Pl,∀ᵐ l ∂(mu f),|ap ℝ z (nV l.2)- l.1| ≠ 0:=fun z =>
  mu_ae hf.toLL (Z:={l | |ap ℝ z (nV l.2)- l.1| = 0}) ((dd_c z).measurable (measurableSet_singleton 0)) (.of_forall fun t =>
   (Measure.ae_ne aE (ap ℝ z (nV t))).mono fun p hp h=> hp (sub_eq_zero.1 (abs_eq_zero.1 h)).symm)
 refine integral_congr_ae ?_
 filter_upwards [ne z,ne (z+ h),ne (z+ k),ne (z+ k+ h)] with l a b c d
 unfold lg
 rw [add_right_comm z h k,Real.log_div d c,Real.log_div b a,Real.log_div d b,Real.log_div c a];ring
lemma imin {a b θ:ℝ} (ha:0≤ a) (hb:0≤ b) (h0:0≤ θ) (h1:θ≤ 1) {x:ℝ} (hx:0≤ x) (h2:x≤ a) (h3:x≤ b):x≤ a^ θ* b^ (1- θ):=by
 rcases hx.eq_or_lt with rfl | hx
 ·positivity
 calc
  x= x^ θ* x^ (1- θ):=by rw [← bM hx];simp
  _≤ _:=by gcongr
lemma wp4_D5 {ε:ℝ} (e0:0< ε) (e1:ε≤ 2/3):∃ C:ℝ,0< C∧ ∀ f,LL1 f→ Norm1 f→ ∀ h y:Pl,h≠ 0→ ‖h‖≤ 1→ ‖y‖≤ 4 →
  (∀ t,Maj (Vh f h) y t≤ aa (C* ‖h‖^ (2/3- ε))) ∧
   TT f h y≤ aa (C* ‖h‖^ (2/3- ε)* (M f y+ M f (y+ h))):=by
 obtain ⟨C,hV⟩:=wp4_V
 set K:=|C| * 6
 have V1:∀ f,LL1 f→ Norm1 f→ ∀ h z:Pl,h≠ 0→ ‖h‖≤ 1→ |Vh f h z| ≤ K* (1+ ‖z‖)^ (1/3:ℝ)* ‖h‖^ (2/3:ℝ):=fun f hf hN h z h0 h1=> by
  refine (hV f hf hN h z h0 h1).trans ?_
  gcongr;simp only [K];linarith [ch C,al C]
 have K0:0≤ K:=by positivity
 have hI:aN (fun s:ℝ=> (1+ ‖s‖)^ (-(5/3):ℝ)):=integrable_one_add_norm (by simp;norm_num)
 set J:=∫ s:ℝ,(1+ ‖s‖)^ (-(5/3):ℝ)
 have J0:0≤ J:=integral_nonneg fun s=> by positivity
 set B:=7* K* 4
 refine ⟨B* (1/ ε)+ K* 20* J+ 1,by positivity,fun f hf hN h y h0 h1 hy=> ?_⟩
 have hp:=aW.2 h0
 have hx:‖h‖^ (2/3:ℝ)≤ ‖h‖^ (2/3- ε):=bX hp h1 (by linarith)
 have hx0:0< ‖h‖^ (2/3- ε):=by positivity
 have r7:∀ x:ℝ,0≤ x→ x≤ 6→ (1+ x)^ (1/3:ℝ)≤ 7:=fun x x0 x6 =>
  (a9 (by linarith) (by norm_num:(1/3:ℝ)≤ 1)).trans (by rw [dy];linarith)
 have nse:∀ s t:ℝ,‖s• eV t‖= |s|:=fun s t=> by rw [bR,n_e,bW,aP]
 have small:∀ s t:ℝ,0< s→ s≤ 1→ |Vh f h (y+ s• eV t)- Vh f h (y- s• eV t)| / s≤ B* ‖h‖^ (2/3- ε)* s^ (ε- 1):=by
  intro s t s0 s1
  have hs:=nse s t;rw [aI s0] at hs
  have b1:‖y+ s• eV t‖≤ 5:=(cQ _ _).trans (by linarith)
  have b2:‖y- s• eV t‖≤ 5:=(norm_sub_le _ _).trans (by linarith)
  have g:∀ z:Pl,‖z‖≤ 6→ ∀ k:Pl,k≠ 0→ ‖k‖≤ 1→ |Vh f k z| ≤ 7* K* ‖k‖^ (2/3:ℝ):=fun z hz k k0 k1=> by
   refine (V1 f hf hN k z k0 k1).trans ?_
   have:=r7 _ (aJ z) hz
   calc
    _≤ K* 7* ‖k‖^ (2/3:ℝ):=by gcongr
    _= _:=by ring
  have c0:|Vh f h (y+ s• eV t)- Vh f h (y- s• eV t)| ≤ B/ 2* ‖h‖^ (2/3:ℝ):=by
   refine (abs_sub _ _).trans ((bu (g _ (by linarith) h h0 h1) (g _ (by linarith) h h0 h1)).trans (bz ?_))
   simp only [B];ring
  have B1:0≤ B:=by positivity
  have c1:|Vh f h (y+ s• eV t)- Vh f h (y- s• eV t)| ≤ B* ‖h‖^ (2/3:ℝ):=by
   nlinarith [aV B1 (cN hp.le (2/3))]
  have c2:|Vh f h (y+ s• eV t)- Vh f h (y- s• eV t)| ≤ B* s^ (2/3:ℝ):=by
   by_cases h2:2* s≤ 1
   ·have e:y+ s• eV t= (y- s• eV t)+ (2* s)• eV t:=by rw [mul_smul,two_smul];abel
    have nk:‖(2* s)• eV t‖= 2* s:=by rw [nse,aI (by linarith)]
    have k0:(2* s)• eV t≠ 0:=by rw [← aW,nk];linarith
    rw [e,Vsym hf hN h0 h1 k0 (by rw [nk];exact h2)]
    refine (abs_sub _ _).trans ((bu (g _ ((cQ _ _).trans (by linarith)) _ k0 (by rw [nk];exact h2)) (g _ (by linarith) _ k0 (by rw [nk];exact h2))).trans ?_)
    rw [nk,ck (by norm_num) s0.le]
    have:(2:ℝ)^ (2/3:ℝ)≤ 2:=(a9 (by norm_num) (by norm_num:(2/3:ℝ)≤ 1)).trans (by simp)
    have:=aw this (aV K0 (cN s0.le (2/3)))
    simp only [B];nlinarith
   ·have d1:‖h‖^ (2/3:ℝ)≤ 1:=Real.rpow_le_one hp.le h1 (by norm_num)
    have d2:=bX s0 s1 (by norm_num:(2/3:ℝ)≤ 1)
    rw [dy] at d2
    refine c0.trans ?_
    rw [db,mul_div_assoc]
    exact aw (by linarith) B1
  have:=imin (θ:=3* ε/ 2) (by positivity) (by positivity) (by positivity) (by linarith) (al _) c2 c1
  rw [bN s0]
  refine this.trans (bz ?_)
  have B0:0≤ B:=by positivity
  rw [ck B0 (by positivity),ck B0 (by positivity),← bk s0.le,← bk hp.le,aL _ (s^ _) s,← Real.rpow_add_one s0.ne',
   show 2/3* (3* ε/ 2)= ε by ring,show 2/3* (1- 3* ε/ 2)= 2/3- ε by ring,sub_add_cancel,mul_mul_mul_comm,← Real.rpow_add' B0 (by norm_num)]
  simp;ring
 have maj:∀ t,Maj (Vh f h) y t≤ aa ((B* (1/ ε)+ K* 20* J+ 1)* ‖h‖^ (2/3- ε)):=by
  intro t
  rw [Maj,if_pos hy]
  have p1:∫⁻ s in Ioc (0:ℝ) 1,aa (|Vh f h (y+ s• eV t)- Vh f h (y- s• eV t)| / s)≤ aa (B* ‖h‖^ (2/3- ε)* (1/ ε)):=by
   refine (bb cn fun s hs=> af (small s t hs.1 hs.2)).trans (bz ?_)
   have ii:IntervalIntegrable (fun s:ℝ=> s^ (ε- 1)) aE 0 1:=cC (by linarith)
   rw [← aH ((ii.const_mul _).1) ((bK cn).mono fun s hs=> aV (by positivity) (cN hs.1.le _)),
    ← aS c6,bg,integral_rpow (.inl (by linarith))]
   congr 2;rw [sub_add_cancel,Real.one_rpow,Real.zero_rpow e0.ne',sub_zero]
  have p2:∫⁻ s:ℝ,aa (|Vh f h (y+ s• eV t)| * min 1 (s^ (-2:ℤ)))≤ aa (K* 20* ‖h‖^ (2/3:ℝ)* J):=by
   rw [← aO,aH (hI.const_mul _) (aX _ fun s=> by positivity)]
   refine ah fun s=> af ?_
   have s0:=aJ s
   have q1:(1+ ‖y+ s• eV t‖)^ (1/3:ℝ)≤ 5* (1+ ‖s‖)^ (1/3:ℝ):=by
    refine (Real.rpow_le_rpow (by positivity) (show _≤ 5* (1+ ‖s‖) by have:=cQ y (s• eV t);rw [nse] at this;rw [aP] at s0 ⊢;linarith) (by norm_num)).trans ?_
    rw [ck (by norm_num) (by positivity)];gcongr
    exact (a9 (by norm_num) (by norm_num:(1/3:ℝ)≤ 1)).trans (by simp)
   have q2:min 1 (s^ (-2:ℤ))≤ 4* (1+ ‖s‖)^ (-2:ℝ):=by
    rw [di (by positivity),Real.rpow_two,zpow_neg,← dK,cx (by positivity)]
    rcases le_total ‖s‖ 1 with h | h
    ·nlinarith [min_le_left 1 (s^ (2:ℤ))⁻¹]
    ·have hs:0< s^ 2:=by rw [← sq_abs,← aP];positivity
     refine (aC (min_le_right _ _) (by positivity)).trans ?_
     have e:s^ (2:ℤ)= ‖s‖^ 2:=by rw [aP,sq_abs];rfl
     rw [inv_mul_le_iff₀ (by exact hs),e];nlinarith
   have q3:(0:ℝ)≤ min 1 (s^ (-2:ℤ)):=le_min c6 ((even_two.neg).zpow_nonneg s)
   calc
    _≤ K* (5* (1+ ‖s‖)^ (1/3:ℝ))* ‖h‖^ (2/3:ℝ)* (4* (1+ ‖s‖)^ (-2:ℝ)):=by
      gcongr;exact (V1 f hf hN h _ h0 h1).trans (by gcongr)
    _= K* 20* ‖h‖^ (2/3:ℝ)* ((1+ ‖s‖)^ (1/3:ℝ)* (1+ ‖s‖)^ (-2:ℝ)):=by ring
    _= _:=by rw [← bM (by positivity)];norm_num
  refine (bu p1 p2).trans ?_
  rw [← aR (by positivity) (by positivity)]
  refine af ?_
  have:=aw hx (by positivity:0≤ K* 20* J)
  nlinarith
 refine ⟨maj,?_⟩
 have ma:=hf.Ac y;have mb:=hf.Ac (y+ h)
 have pa:∀ z t,0< A f z t:=fun z t=> hf.pos _ _
 unfold TT
 refine (ah fun t=> ax (maj t) _).trans ?_
 rw [bl _ (by fun_prop),bS,ad (q:=M f y+ M f (y+ h)) (by positivity)]
 refine ax ?_ _
 rw [setLIntegral_congr Ico_ae_eq_Ioc,← aH (f:=fun t=> A f y t+ A f (y+ h) t) (((ma.add mb).intervalIntegrable 0 π).1) (aX _ fun t=> (add_pos (pa _ _) (pa _ _)).le),
  ← aS bI.le]
 exact af (cf (ma.intervalIntegrable _ _) (mb.intervalIntegrable _ _)).le
lemma KJ {α:Type*} [MeasurableSpace α] (μ:dr α) {k u:α→ ℝ≥0∞} (hk:AEMeasurable k μ)
  (hu:AEMeasurable u μ) {r:ℝ} (hr:1< r) :
  (∫⁻ x,k x* u x ∂μ)^ r≤ (∫⁻ x,k x ∂μ)^ (r- 1)* ∫⁻ x,k x* u x^ r ∂μ:=by
 have hr0:0< r:=by linarith
 have hpq:(r/ (r- 1)).HolderConjugate r:=(Real.HolderConjugate.conjExponent hr).symm
 have h:=ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq (hk.pow_const ((r- 1)/ r)) ((hk.pow_const (1/ r)).mul hu)
 have e1:∀ x,((fun x=> k x^ ((r- 1)/ r))* ((fun x=> k x^ (1/ r))* u)) x= k x* u x:=by
  intro x
  simp only [Pi.mul_apply]
  rw [← aL,← ci _ _ (by apply div_nonneg<;>linarith) (by positivity)]
  have:(r- 1)/ r+ 1/ r= 1:=by field_simp;ring
  rw [this,ENNReal.rpow_one]
 simp_rw [e1] at h
 have e2:∀ x,(k x^ ((r- 1)/ r))^ (r/ (r- 1))= k x:=by
  intro x;rw [← bV]
  have:(r- 1)/ r* (r/ (r- 1))= 1:=by
                         have:r- 1≠ 0:=by linarith
                         field_simp
  rw [this,ENNReal.rpow_one]
 have e3:∀ x,(((fun x=> k x^ (1/ r))* u) x)^ r= k x* u x^ r:=by
  intro x;simp only [Pi.mul_apply]
  rw [ak _ _ hr0.le,← bV,one_div_mul_cancel hr0.ne',ENNReal.rpow_one]
 simp_rw [e2,e3] at h
 calc
  _≤ _:=a8 h hr0.le
  _= _:=by
   rw [ak _ _ hr0.le,← bV,← bV,one_div_mul_cancel hr0.ne',ENNReal.rpow_one]
   congr 2;have:r- 1≠ 0:=by linarith
   field_simp
lemma M_c {f:ℝ→ ℝ→ ℝ} (hf:LL f):Continuous (M f):=by
 have:Continuous fun q:Pl × ℝ=> A f q.1 q.2:=hf.cont.comp ((cF.inner (nV_c.comp bt)).prodMk bt)
 exact aD this _ _
lemma M_pos {f:ℝ→ ℝ→ ℝ} (hf:LL f) (z:Pl):0< M f z:=
 intervalIntegral.intervalIntegral_pos_of_pos ((hf.Ac z).intervalIntegrable _ _) (fun _=> hf.pos _ _) bI
lemma M_l {f:ℝ→ ℝ→ ℝ} (hf:LL f) (z:Pl):aa (M f z)= ∫⁻ t in Ico 0 π,aa (A f z t):=by
 rw [M,aS bI.le,setLIntegral_congr Ico_ae_eq_Ioc,aH
  (((hf.Ac z).intervalIntegrable _ _).1) (aX _ fun _=> (hf.pos _ _).le)]
lemma M_pull {f:ℝ→ ℝ→ ℝ} (hf:LL f) {L:Pl ≃L[ℝ] Pl} {S g:ℝ} (hS:0< S) (hd:|av (L:Pl →ₗ[ℝ] Pl)| = S^ 2)
  (hg:∀ x,‖L x‖≤ g* ‖x‖) (x:Pl):S* M f (L x)≤ g* M (pull L f) x:=by
 have g0:0< g:=by
  have h1:=hg (eV 0);rw [n_e,bW] at h1
  exact (aW.2 (by simpa using eV_0 0)).trans_le h1
 have h:=C2h (g:=fun z=> aa ‖L.symm z‖* ps f (L x) z) ((L.symm.continuous.measurable.norm.ennreal_ofReal).mul (ps_m hf _))
  (fun r z hr _=> by rw [map_smul,bR,aY hr.le,ad hr.le,ps_s f _ hr,← r12 hr];ring)
  (fun z hz=> by rw [map_neg,norm_neg,ps_n hf _ hz]) L
 simp only [L.symm_apply_apply,n_e,ENNReal.ofReal_one,dh] at h
 rw [← cy (aV g0.le (M_pos (pull_LL hf L) x).le),ad hS.le,ad g0.le,M_l hf,M_l (pull_LL hf L)]
 have e1:∫⁻ t in Ico 0 π,aa (A (pull L f) x t)= aa S* ∫⁻ t in Ico 0 π,aa ‖L.symm (eV t)‖* ps f (L x) (eV t):=by
  rw [← h,hd,← aL,← ad hS.le,← aq _ _ au]
  refine aB fun t=> ?_
  rw [pull_A hf hS hd,ad (by positivity)];congr 2;ring
 rw [e1,bO]
 refine ax ?_ _
 rw [← aq _ _ au]
 refine bb co fun t ht=> ?_
 have e2:ps f (L x) (eV t)= aa (A f (L x) t):=by unfold ps;rw [rt_e,phi_n f _ ht];rfl
 rw [e2,← aL,← ad g0.le]
 refine le_mul_of_one_le_left du (ENNReal.one_le_ofReal.2 ?_)
 have:=hg (L.symm (eV t));rwa [L.apply_symm_apply,n_e] at this
lemma M_q {f:ℝ→ ℝ→ ℝ} (hf:LL f) {q:ℝ} (hq:0≤ q) (r:ℝ):aa (∫ z in ac (0:Pl) r,M f z^ q)= ∫⁻ z in ac (0:Pl) r,aa (M f z)^ q:=by
 have c:Continuous fun z=> M f z^ q:=(M_c hf).rpow_const fun z=> .inl (M_pos hf z).ne'
 rw [aH (c.continuousOn.integrableOn_compact (bf _ _)) (aX _ fun z=> cN (M_pos hf z).le _)]
 exact aB fun z=> (ao (M_pos hf z).le hq).symm
lemma M_ball {f:ℝ→ ℝ→ ℝ} (hf:LL f) {L:Pl ≃L[ℝ] Pl} {S g ρ q:ℝ} (hS:0< S) (hq:0≤ q) (hd:av (L:Pl →ₗ[ℝ] Pl)= S^ 2)
  (hg0:0≤ g) (hg:∀ x,‖L x‖≤ S* g* ‖x‖) (hρ:∀ z,‖z‖≤ ρ→ ‖L.symm z‖≤ 1) :
  ∫ z in ac (0:Pl) ρ,M f z^ q≤ g^ q* S^ 2* ∫ z in ac (0:Pl) 1,M (pull L f) z^ q:=by
 have hd':|av (L:Pl →ₗ[ℝ] Pl)| = S^ 2:=by rw [hd,aI (by positivity)]
 have hf':=pull_LL hf L
 have i0:0≤ ∫ z in ac (0:Pl) 1,M (pull L f) z^ q:=integral_nonneg fun z=> cN (M_pos hf' z).le _
 have m1:Measurable fun z=> aa (M f z)^ q:=(M_c hf).measurable.ennreal_ofReal.pow_const q
 rw [← cy (by positivity),M_q hf hq,ad (by positivity),ad (by positivity),M_q hf' hq]
 have sub:ac (0:Pl) ρ⊆ L '' ac (0:Pl) 1:=fun z hz =>
  ⟨L.symm z,by simpa using hρ z (by simpa using hz),L.apply_symm_apply z⟩
 refine (bi sub).trans ?_
 rw [lin_cov L _ m1 _ be.measurableSet,hd',bS (aa (g^ q)),aL]
 refine ax ?_ _
 rw [← ao hg0 hq,← ay _ ((M_c hf').measurable.ennreal_ofReal.pow_const q)]
 refine ah fun x=> ?_
 rw [← ak _ _ hq,← ad hg0]
 refine a8 (af ?_) hq
 have:=M_pull hf hS hd' hg x
 rw [aL] at this
 exact le_of_mul_le_mul_left this hS
lemma alg {p g S b K:ℝ} (hp:2≤ p) (hS:1≤ S) (hg:0< g) (hK:1≤ K) (hb:b= 1/2∨ b= g/ (2* S^ 2))
  (h:(b/ S)^ p≤ (24* b/ g)^ (p- 1)* K):g≤ 2* 24^ (p- 1)* K* S^ (1+ 2/p):=by
 have S0:0< S:=by linarith
 have b0:0< b:=by rcases hb with rfl | rfl<;>positivity
 set K1:=24^ (p- 1)* K
 have h1:1≤ (24:ℝ)^ (p- 1):=Real.one_le_rpow (by norm_num) (by linarith)
 have k1:1≤ K1:=one_le_mul_of_one_le_of_one_le h1 hK
 have key:b* g^ (p- 1)≤ K1* S^ p:=by
  rw [Real.div_rpow b0.le S0.le,Real.div_rpow (by positivity) hg.le,ck (by norm_num) b0.le,db,div_le_div_iff₀ (by positivity) (by positivity)] at h
  have e:b^ p= b^ (p- 1)* b:=by rw [← Real.rpow_add_one b0.ne'];simp
  rw [e] at h
  have:0< b^ (p- 1):=by positivity
  refine le_of_mul_le_mul_left ?_ this
  simp only [K1];linarith
 have k2:(1:ℝ)≤ 2* K1:=by linarith
 have goal:g≤ 2* K1* S^ (1+ 2/p):=by
  rcases hb with rfl | rfl
  ·rw [← Real.rpow_le_rpow_iff hg.le (by positivity) (by linarith:0< p- 1),ck (by positivity) (by positivity),← bk S0.le]
   have a1:2* K1≤ (2* K1)^ (p- 1):=by simpa using a9 k2 (by linarith:(1:ℝ)≤ p- 1)
   have a2:S^ p≤ S^ ((1+ 2/p)* (p- 1)):=by
    refine a9 hS ?_
    have:(1+ 2/p)* (p- 1)= p+ 1- 2/p:=by field_simp;ring
    have:2/p≤ 1:=by rw [div_le_one (by linarith)];exact hp
    linarith
   calc
    g^ (p- 1)≤ 2* K1* S^ p:=by linarith
    _≤ _:=by gcongr
  ·rw [← Real.rpow_le_rpow_iff hg.le (by positivity) (by linarith:0< p),ck (by positivity) (by positivity),← bk S0.le]
   have a1:2* K1≤ (2* K1)^ p:=by simpa using a9 k2 (by linarith:(1:ℝ)≤ p)
   have a2:S^ ((1+ 2/p)* p)= S^ p* S^ 2:=by
    rw [show (1+ 2/p)* p= p+ (2:ℕ) by field_simp;norm_num,bM S0,aQ]
   have e:g^ p= g^ (p- 1)* g:=by rw [← Real.rpow_add_one hg.ne'];simp
   rw [db,bN (by positivity)] at key
   calc
    g^ p≤ 2* K1* (S^ p* S^ 2):=by rw [e];linarith
    _≤ _:=by rw [a2];gcongr
 simp only [K1] at goal;linarith
lemma dec (z:Pl) (t:ℝ):z= ap ℝ z (nV t)• nV t+ ap ℝ z (eV t)• eV t:=by
 have h:=bH t
 ext i;fin_cases i
 ·simp only [inn];simp [nV,eV];linear_combination (-z 0)* h
 ·simp only [inn];simp [nV,eV];linear_combination (-z 1)* h
lemma aT (L:Pl ≃L[ℝ] Pl) (z:Pl):aF (L.symm:Pl →L[ℝ] Pl) (aF (L:Pl →L[ℝ] Pl) z)= z:=by
 rw [← ContinuousLinearMap.comp_apply,← ContinuousLinearMap.adjoint_comp]
 have:(L:Pl →L[ℝ] Pl).comp (L.symm:Pl →L[ℝ] Pl)= ContinuousLinearMap.id ℝ Pl:=by ext x;simp
 rw [this,ContinuousLinearMap.adjoint_id];rfl
lemma seg0 {L:Pl ≃L[ℝ] Pl} {S g b:ℝ} (hS:0< S) (hd:av (L:Pl →ₗ[ℝ] Pl)= S^ 2) (hg:0< g) {x0 y0:Pl} (hx:‖x0‖= 1) (hy:‖y0‖= 1)
  (hL:L x0= g• y0) (b1:b≤ g/ (2* S^ 2)) (b2:2/ g≤ b) {p t:ℝ}
  (h1:|p| ≤ ‖aF (L.symm:Pl →L[ℝ] Pl) (nV t)‖)
  (h2:‖aF (L.symm:Pl →L[ℝ] Pl) (nV t)‖≤ 2* |ap ℝ (aF (L.symm:Pl →L[ℝ] Pl) (nV t)) y0|) :
  ∃ s0:ℝ,∀ s∈ Icc (s0- b) (s0+ b),|ap ℝ (L (p• nV t+ s• eV t)) y0| ≤ 3∧ ‖p• nV t+ s• eV t‖≤ 2* b:=by
 have n0:=aW.2 (adj0 L t)
 have e1:=adj (L:=L) (by rw [hd];positivity) t
 set ν:=aF (L.symm:Pl →L[ℝ] Pl) (nV t) with hν
 have a1:ap ℝ x0 (nV t)= g* ap ℝ ν y0:=by
  have:ap ℝ (L x0) ν= ap ℝ x0 (nV t):=by rw [hν,dc];simp
  rw [← this,hL,cA,real_inner_comm];rfl
 have a2:g* ‖ν‖≤ 2* |ap ℝ x0 (nV t)|:=by rw [a1,bc,aI hg];nlinarith
 have a3:|ap ℝ x0 (nV t)| ≤ 1:=by rw [← hx];exact ip_le4 _ _
 have a4:0< |ap ℝ x0 (nV t)|:=by nlinarith [mul_pos hg n0]
 set c:=p/ ap ℝ x0 (nV t)
 have c1:|c| * g≤ 2:=by
  rw [abs_div,db,bN a4];nlinarith
 have c2:|c| ≤ 2/ g:=by rw [cx hg];exact c1
 have a5:‖L (eV t)‖* g≤ 2* S^ 2:=by
  have:=congrArg norm e1
  rw [bR,rt_n,hd,norm_inv,aY (by positivity),inv_mul_eq_div,eq_div_iff (by positivity)] at this
  rw [← this];nlinarith [aU S]
 have e2:c• x0= p• nV t+ (c* ap ℝ x0 (eV t))• eV t:=by
  conv_lhs=> rw [dec x0 t]
  rw [smul_add,smul_smul,smul_smul,div_mul_cancel₀ _ (abs_pos.1 a4)]
 refine ⟨c* ap ℝ x0 (eV t),fun s hs=> ?_⟩
 set r:=s- c* ap ℝ x0 (eV t)
 have hr:|r| ≤ b:=b9.2 ⟨by linarith [hs.1],by linarith [hs.2]⟩
 have e3:p• nV t+ s• eV t= c• x0+ r• eV t:=by rw [e2,add_assoc,← add_smul];congr 2;simp only [r];ring
 rw [e3]
 constructor
 ·rw [map_add,map_smul,map_smul,hL,inner_add_left,cA,cA,cA,dJ,hy]
  refine (abs_add_le _ _).trans ?_
  simp only [conj_trivial,one_pow,bW,bc,aI hg]
  have k1:|ap ℝ (L (eV t)) y0| ≤ ‖L (eV t)‖:=by simpa [hy] using bC (L (eV t)) y0
  have k2:|r| * |ap ℝ (L (eV t)) y0| ≤ g/ (2* S^ 2)* ‖L (eV t)‖:=dw (hr.trans b1) k1 (al _) (by positivity)
  have k3:g/ (2* S^ 2)* ‖L (eV t)‖≤ 1:=by rw [db,div_le_one (by positivity)];linarith
  linarith
 ·refine (cQ _ _).trans ?_
  rw [bR,bR,hx,n_e,bW,bW,aP,aP];linarith
lemma nmax (L:Pl ≃L[ℝ] Pl):∃ x0:Pl,‖x0‖= 1∧ 0< ‖L x0‖∧ ∀ x,‖L x‖≤ ‖L x0‖* ‖x‖:=by
 obtain ⟨x0,h0,hm⟩:=(isCompact_sphere (0:Pl) 1).exists_isMaxOn ⟨eV 0,by simp [n_e]⟩ (f:=fun x=> ‖L x‖) (by fun_prop)
 have h1:‖x0‖= 1:=by simpa using h0
 refine ⟨x0,h1,?_,fun x=> ?_⟩
 ·rw [aW];intro h
  have:x0= 0:=by simpa using h
  simp [this] at h1
 ·rcases eq_or_ne x 0 with rfl | hx
  ·simp
  have hx':=aW.2 hx
  have:‖L (‖x‖⁻¹• x)‖≤ ‖L x0‖:=hm (by simp [bR,hx'.ne'])
  rw [map_smul,bR,norm_inv,norm_norm,inv_mul_eq_div,bN hx'] at this
  exact this
lemma nsymm {L:Pl ≃L[ℝ] Pl} {S g:ℝ} (hd:av (L:Pl →ₗ[ℝ] Pl)= S^ 2) (hg:∀ x,‖L x‖≤ g* ‖x‖) (y:Pl) :
  S^ 2* ‖L.symm y‖≤ g* ‖y‖:=by
 set z:=L.symm y with hz
 rcases (aJ z).eq_or_lt with h | h
 ·rw [← h,mul_zero];exact (aJ _).trans (hg y)
 have e:rt (-rt z)= z:=by ext i;fin_cases i<;>simp [rt]
 have:=det2 L z (-rt z)
 rw [hd,e,dJ,hz,L.apply_symm_apply,← hz] at this
 have h1:=(ch _).trans (bC y (rt (L (-rt z))))
 have h2:=hg (-rt z)
 rw [norm_neg,rt_n] at h2
 rw [this,rt_n] at h1
 have h3:=aw h2 (aJ y)
 exact le_of_mul_le_mul_right (by nlinarith) h
def Zz (L:Pl ≃L[ℝ] Pl) (y0:Pl) (b:ℝ):Set Pl:={x | |ap ℝ (L x) y0| ≤ 3∧ ‖x‖≤ 2* b}
lemma Zz_m (L:Pl ≃L[ℝ] Pl) (y0:Pl) (b:ℝ):MeasurableSet (Zz L y0 b):=by
 have g1:IsClosed {x:Pl | |ap ℝ (L x) y0| ≤ 3}:=bQ (by fun_prop) (by fun_prop)
 have g2:IsClosed {x:Pl | ‖x‖≤ 2* b}:=bQ (by fun_prop) (by fun_prop)
 exact (g1.inter g2).measurableSet
lemma Zz_v {L:Pl ≃L[ℝ] Pl} {y0 x0:Pl} {b g:ℝ} (hg:0< g) (hx:‖x0‖= 1) (hy:‖y0‖= 1) (hL:L x0= g• y0) :
  aE (Zz L y0 b)≤ aa (24* b/ g):=by
 set m:=aF (L:Pl →L[ℝ] Pl) y0 with hm
 have e1:∀ x,ap ℝ (L x) y0= ap ℝ x m:=fun x=> by rw [hm,dc];rfl
 have g1:g≤ ‖m‖:=by
  have h1:=e1 x0
  rw [hL,cA,dJ,hy] at h1
  have h2:=(ch _).trans (bC x0 m)
  rw [← h1,hx] at h2;simpa using h2
 have:=rec_ar 0 (angle m) (3/ g) (2* b)
 refine (bU fun x hx'=> ?_).trans (this.trans (bz ?_))
 ·refine ⟨?_,by rw [sub_zero];exact (ie_le _ _).trans hx'.2⟩
  have h:=hx'.1
  rw [e1,← nV_ang m,inner_smul_right,bc,abs_norm] at h
  rw [sub_zero,cx hg]
  nlinarith [al (ap ℝ x (nV (angle m)))]
 ·rw [← ad (by positivity)];congr 1;ring
lemma Zz_M {f:ℝ→ ℝ→ ℝ} (hf:LL f) (hn:Norm1 f) {L:Pl ≃L[ℝ] Pl} {S g b:ℝ} (hS:0< S) (hd:av (L:Pl →ₗ[ℝ] Pl)= S^ 2) (hg:0< g) {x0 y0:Pl} (hx:‖x0‖= 1) (hy:‖y0‖= 1)
  (hL:L x0= g• y0) (b0:0< b) (b1:b≤ g/ (2* S^ 2)) (b2:2/ g≤ b) :
  aa (b/ S)≤ ∫⁻ z in Zz L y0 b,aa (M (pull L f) z):=by
 set T:=aF (L.symm:Pl →L[ℝ] Pl) with hT
 have hf':=pull_LL hf L
 have Gm:MeasurableSet {q:ℝ × Pl | |q.1| ≤ ‖T q.2‖∧ ‖T q.2‖≤ 2* |ap ℝ (T q.2) y0|}:=by
  have g1:IsClosed {q:ℝ × Pl | |q.1| ≤ ‖T q.2‖}:=bQ (by fun_prop) (by fun_prop)
  have g2:IsClosed {q:ℝ × Pl | ‖T q.2‖≤ 2* |ap ℝ (T q.2) y0|}:=bQ (by fun_prop) (by fun_prop)
  exact (g1.inter g2).measurableSet
 set G:={q:ℝ × Pl | |q.1| ≤ ‖T q.2‖∧ ‖T q.2‖≤ 2* |ap ℝ (T q.2) y0|} with hG
 have h1:=mu_pull hf hS (by rw [hd,aI (by positivity)]) (G:=G.indicator 1) (bZ.indicator Gm) (fun r hr p ν=> by
  have:(r* p,r• ν)∈ G↔ (p,ν)∈ G:=by
   have:=abs_pos.2 hr
   simp only [hG,dg,map_smul,bR,cA,bc,aP,conj_trivial,mul_le_mul_iff_right₀ this,bO (2:ℝ)]
  by_cases h:(p,ν)∈ G
  ·rw [ag h,ag (this.2 h)];rfl
  ·rw [ai h,ai (fun h'=> h (this.1 h'))])
 have Tm:MeasurableSet {l:ℝ × ℝ | (l.1,nV l.2)∈ G}:=Gm.preimage (bh.prodMk (nV_c.measurable.comp ba))
 have h2:aa (1/2)≤ aa S* ∫⁻ l,G.indicator 1 (l.1,nV l.2) ∂(mu (pull L f)):=by
  rw [h1]
  have Nm:MeasurableSet {l:ℝ × ℝ | |l.1| ≤ 1∧ 1/2≤ |ap ℝ (nV l.2) y0|}:=by
   have:=nV_c
   have g1:IsClosed {l:ℝ × ℝ | |l.1| ≤ 1}:=bQ (by fun_prop) (by fun_prop)
   have g2:IsClosed {l:ℝ × ℝ | 1/2≤ |ap ℝ (nV l.2) y0|}:=bQ (by fun_prop) (by fun_prop)
   exact (g1.inter g2).measurableSet
  refine (hn y0 hy).trans ?_
  rw [← bw Nm]
  refine ah fun l=> ?_
  by_cases h:l∈ {l:ℝ × ℝ | |l.1| ≤ 1∧ 1/2≤ |ap ℝ (nV l.2) y0|}
  ·have:(l.1,aF (L:Pl →L[ℝ] Pl) (nV l.2))∈ G:=by
    simp only [hG,dg,hT,aT,n_n]
    exact ⟨h.1,by linarith [h.2]⟩
   rw [ag h,ag this];rfl
  ·rw [ai h];exact du
 have h3:=wp3_chord hf' ((Zz L y0 b).indicator 1) (bZ.indicator (Zz_m L y0 b)) 1 bZ
 have h4:∫⁻ z in Zz L y0 b,aa (M (pull L f) z)= ∫⁻ l,(1:ℝ × ℝ→ ENNReal) l* (∫⁻ s:ℝ,(Zz L y0 b).indicator 1 (l.1• nV l.2+ s• eV l.2)) ∂(mu (pull L f)):=by
  rw [← h3,← aM (Zz_m L y0 b)]
  refine aB fun z=> ?_
  by_cases h:z∈ Zz L y0 b
  ·simp [ag h,M_l hf']
  ·simp [ai h]
 have h5:aa (2* b)* ∫⁻ l,G.indicator 1 (l.1,nV l.2) ∂(mu (pull L f))≤ ∫⁻ z in Zz L y0 b,aa (M (pull L f) z):=by
  rw [h4,← aq _ _ au]
  refine ah fun l=> ?_
  by_cases h:(l.1,nV l.2)∈ G
  ·obtain ⟨s0,hs⟩:=seg0 hS hd hg hx hy hL b1 b2 h.1 h.2
   simp only [ag h,Pi.one_apply,bW,dh]
   calc
    aa (2* b)= ∫⁻ s:ℝ,(Icc (s0- b) (s0+ b)).indicator 1 s:=by
      rw [bw b8,Real.volume_Icc];congr 1;ring
    _≤ _:=ah fun s=> by
      by_cases h':s∈ Icc (s0- b) (s0+ b)
      ·rw [ag h',ag (show _∈ Zz L y0 b from hs s h')];rfl
      ·rw [ai h'];exact du
  ·simp [ai h]
 refine bD ?_ h5
 have e:aa (b/ S)= aa (2* b/ S)* aa (1/2):=by
  rw [← ad (by positivity)];congr 1;ring
 rw [e]
 refine (ax h2 _).trans (bz ?_)
 rw [← aL,← ad (by positivity),div_mul_cancel₀ _ hS.ne']
lemma Lx_le {p K:ℝ} (hp:2≤ p) (hK:1≤ K) (H:∀ f,LL1 f→ Norm1 f→ ∫ z in ac (0:Pl) 1,M f z^ p≤ K)
  {f:ℝ→ ℝ→ ℝ} (hf:LL1 f) (hn:Norm1 f) {L:Pl ≃L[ℝ] Pl} {S:ℝ} (hS:1≤ S) (hd:av (L:Pl →ₗ[ℝ] Pl)= S^ 2) (hn':Norm1 (pull L f)) (x:Pl) :
  ‖L x‖≤ (4+ 2* 24^ (p- 1)* K)* S^ (1+ 2/p)* ‖x‖:=by
 obtain ⟨x0,hx,hg,hm⟩:=nmax L
 set g:=‖L x0‖
 refine (hm x).trans (aC ?_ (aJ _))
 have S0:0< S:=by linarith
 have h2:0≤ 2/ p:=by positivity
 have s1:S≤ S^ (1+ 2/p):=by simpa using a9 hS (by linarith:(1:ℝ)≤ 1+ 2/p)
 have c0:0≤ 2* (24:ℝ)^ (p- 1)* K* S^ (1+ 2/p):=by positivity
 rw [add_mul]
 rcases le_total g (4* S) with h | h
 ·linarith
 suffices g≤ 2* 24^ (p- 1)* K* S^ (1+ 2/p) by nlinarith
 obtain ⟨b,hb,b1,b2,b3,b0⟩:∃ b:ℝ,(b= 1/2∨ b= g/ (2* S^ 2))∧ b≤ g/ (2* S^ 2)∧ 2/ g≤ b∧ b≤ 1/2∧ 0< b:=by
  have e1:2/ g≤ 1/2:=by rw [div_le_div_iff₀ hg two_pos];linarith
  have e2:2/ g≤ g/ (2* S^ 2):=by rw [div_le_div_iff₀ hg (by positivity)];nlinarith
  rcases le_total (1/2) (g/ (2* S^ 2)) with h' | h'
  ·exact ⟨1/2,.inl rfl,h',e1,bJ,by norm_num⟩
  ·exact ⟨_,.inr rfl,bJ,e2,h',by positivity⟩
 refine alg hp hS hg hK hb ?_
 have hy:‖g⁻¹• L x0‖= 1:=by rw [bR,norm_inv,norm_norm,inv_mul_cancel₀ hg.ne']
 have hL:L x0= g• (g⁻¹• L x0):=by rw [smul_smul,mul_inv_cancel₀ hg.ne',one_smul]
 have h1:=Zz_M hf.toLL hn S0 hd hg hx hy hL b0 b1 b2
 have h2:=Zz_v (b:=b) hg hx hy hL
 set Z:=Zz L (g⁻¹• L x0) b with hZ
 have hf':=(wp3_pull hf L).1
 have h3:=KJ (aE.restrict Z) (k:=1) aemeasurable_one (u:=fun z=> aa (M (pull L f) z)) (M_c hf'.toLL).measurable.ennreal_ofReal.aemeasurable (r:=p) (by linarith)
 simp only [Pi.one_apply,dh,lintegral_one,Measure.restrict_apply_univ] at h3
 have h4:∫⁻ z in Z,aa (M (pull L f) z)^ p≤ aa K:=by
  refine (bi (t:=ac (0:Pl) 1) fun z hz=> ?_).trans ?_
  ·rw [az];exact hz.2.trans (by linarith)
  ·rw [← M_q hf'.toLL (by linarith)];exact af (H _ hf' hn')
 have p1:0≤ p- 1:=by linarith
 rw [← cy (by positivity),ad (by positivity),← ao (by positivity) (by linarith),← ao (by positivity) p1]
 calc
  _≤ _:=a8 h1 (by linarith)
  _≤ _:=h3
  _≤ _:=bP (a8 h2 p1) h4
lemma wp6_ecc {p:ℝ} (hp:3< p) (hp':p< 6) (H:Hyp p):∃ C:ℝ,∀ f,LL1 f→ Norm1 f →
  ∀ (L:Pl ≃L[ℝ] Pl) (S:ℝ),1≤ S→ av (L:Pl →ₗ[ℝ] Pl)= S^ 2→ Norm1 (pull L f) →
  ∀ x,‖L x‖≤ C* S^ (1+ 2/p)* ‖x‖∧ ‖L.symm x‖≤ C* S^ (2/p- 1)* ‖x‖:=by
 obtain ⟨K,hK⟩:=H
 refine ⟨4+ 2* 24^ (p- 1)* max K 1,fun f hf hn L S hS hd hn' x=> ?_⟩
 have h:=Lx_le (by linarith) (bn K 1) (fun f a b=> (hK f a b).trans (bp _ _)) hf hn hS hd hn'
 refine ⟨h x,?_⟩
 have S0:0< S:=by linarith
 have e:S^ (1+ 2/p)= S^ (2/p- 1)* S^ 2:=by
  rw [← aQ,← bM S0];congr 1;push_cast;ring
 have h1:=nsymm hd h x
 rw [e] at h1
 exact le_of_mul_le_mul_left (by linarith) (by positivity:0< S^ 2)
lemma smallS {p:ℝ} (hp:2< p) {C e:ℝ} (he:0< e) (S₁:ℝ):∃ S,S₁≤ S∧ 1≤ S∧ ∀ S',S≤ S'→ C* S'^ (2/p- 1)≤ e:=by
 have h:0< 1- 2/p:=by rw [sub_pos,div_lt_one (by linarith)];exact hp
 have t:=(tendsto_rpow_neg_atTop h).const_mul C
 rw [mul_zero] at t
 obtain ⟨S,hS⟩:=Filter.eventually_atTop.1 (t.eventually (ge_mem_nhds he))
 exact ⟨max S (max S₁ 1),by simp,by simp,fun S' h'=> by simpa using hS S' ((bp _ _).trans h')⟩
lemma wp6_balls {p:ℝ} (hp:3< p) (hp':p< 6) (H:Hyp p) (ρ:ℝ) (hρ:1≤ ρ):∃ C:ℝ,∀ f,LL1 f→ Norm1 f →
  ∫ z in ac (0:Pl) ρ,(M f z)^ p≤ C:=by
 obtain ⟨C,hC⟩:=wp6_ecc hp hp' H
 obtain ⟨K,hK⟩:=H
 obtain ⟨S,-,hS,hs⟩:=smallS (by linarith:2< p) (C:=C* ρ) one_pos 1
 have S0:0< S:=by linarith
 refine ⟨(max C 0* S^ (2/p))^ p* S^ 2* K,fun f hf hn=> ?_⟩
 obtain ⟨L,hd,hn'⟩:=wp3_normal hf S0
 have h:=hC f hf hn L S hS hd hn'
 have hf':=(wp3_pull hf L).1
 refine (M_ball hf.toLL S0 (by linarith) hd (by positivity) (g:=max C 0* S^ (2/p)) (fun x=> (h x).1.trans ?_) fun z hz=> (h z).2.trans ?_).trans ?_
 ·rw [bM S0,dy]
  refine aC ?_ (aJ _)
  have:=aC (bp C 0) (by positivity:0≤ S* S^ (2/p));linarith
 ·have h1:=hs S bJ
  rcases le_total 0 C with c | c
  ·exact (aw hz (by positivity)).trans (by linarith)
  ·have:0< S^ (2/p- 1):=by positivity
   nlinarith [aJ z,aV this.le (aJ z)]
 ·exact aw (hK _ hf' hn') (by positivity)
lemma M4 {f:ℝ→ ℝ→ ℝ} (hf:LL f) {p:ℝ} (hp:4≤ p) :
  ∫ z in ac (0:Pl) 1,M f z^ (4:ℝ)≤ aE.real (ac (0:Pl) 1)+ ∫ z in ac (0:Pl) 1,M f z^ p:=by
 have c:∀ q:ℝ,cK (fun z=> M f z^ q) (ac (0:Pl) 1):=fun q =>
  ((M_c hf).rpow_const fun z=> .inl (M_pos hf z).ne').continuousOn.integrableOn_compact (bf _ _)
 have h1:cK (fun _:Pl=> (1:ℝ)) (ac (0:Pl) 1):=a7.continuousOn.integrableOn_compact (bf _ _)
 calc
  _≤ ∫ z in ac (0:Pl) 1,(1+ M f z^ p):=integral_mono (c 4) (h1.add (c p)) fun z=> ?_
  _= _:=by rw [integral_add h1 (c p)];simp
 have h0:=M_pos hf z
 change M f z^ (4:ℝ)≤ 1+ M f z^ p
 rcases le_total (M f z) 1 with h | h
 ·have:=Real.rpow_le_one h0.le h (by norm_num:(0:ℝ)≤ 4);have:=cN h0.le p;linarith
 ·have:=a9 h hp;linarith
lemma wp6_growth {p:ℝ} (hp:4≤ p) (hp':p< 6) (H:Hyp p):∃ C:ℝ,∀ f,LL1 f→ Norm1 f→ ∀ ρ,1≤ ρ →
  ∫ z in ac (0:Pl) ρ,(M f z)^ 4≤ C* ρ^ (4* ((1/2+ 2/p)/ (1- 2/p))):=by
 obtain ⟨C₀,hC⟩:=wp6_ecc (by linarith) hp' H
 obtain ⟨K,hK⟩:=H
 set C:=max C₀ 1
 have C1:1≤ C:=bn _ _
 have C0:0< C:=by linarith
 have h2:0< 1- 2/p:=by rw [sub_pos,div_lt_one (by linarith)];linarith
 set X:=4* ((1/2+ 2/p)/ (1- 2/p)) with hX
 refine ⟨C^ (4:ℝ)* C^ X* (aE.real (ac (0:Pl) 1)+ K),fun f hf hn ρ hρ=> ?_⟩
 have r0:0< C* ρ:=by positivity
 set S:=(C* ρ)^ (1/ (1- 2/p)) with hSd
 have hS:1≤ S:=Real.one_le_rpow (one_le_mul_of_one_le_of_one_le C1 hρ) (by positivity)
 have S0:0< S:=by linarith
 have e1:C* S^ (2/p- 1)* ρ= 1:=by
  rw [hSd,← bk r0.le,show 1/ (1- 2/p)* (2/p- 1)= -1 by rw [db,div_eq_iff h2.ne'];ring,Real.rpow_neg_one];field_simp
 have e2:(C* S^ (2/p))^ (4:ℝ)* S^ 2= C^ (4:ℝ)* C^ X* ρ^ X:=by
  rw [ck C0.le (by positivity),aL,aL,← ck C0.le (by linarith),← bk S0.le,← aQ,← bM S0,hSd,← bk r0.le,hX]
  congr 2;push_cast;field_simp;ring
 obtain ⟨L,hd,hn'⟩:=wp3_normal hf S0
 have h:=hC f hf hn L S hS hd hn'
 have hf':=(wp3_pull hf L).1
 have h3:=M_ball hf.toLL S0 (by norm_num:(0:ℝ)≤ 4) hd (by positivity) (g:=C* S^ (2/p)) (ρ:=ρ) (fun x=> (h x).1.trans ?_) fun z hz=> (h z).2.trans ?_
 ·have e4:∀ z,M f z^ (4:ℝ)= M f z^ 4:=fun z=> by rw [← aQ];norm_num
  simp only [e4] at h3
  refine h3.trans ?_
  rw [e2]
  have:=aw ((M4 hf'.toLL hp).trans (add_le_add_right (hK _ hf' hn') _)) (by positivity:0≤ C^ (4:ℝ)* C^ X* ρ^ X)
  linarith
 ·rw [bM S0,dy]
  refine aC ?_ (aJ _)
  have:=aC (bp C₀ 1) (by positivity:0≤ S* S^ (2/p));linarith
 ·refine le_of_le_of_eq ?_ e1
  exact dw (aC (bp C₀ 1) (cN S0.le _)) hz (aJ _) (by positivity)
lemma wp6_cover {p:ℝ} (hp:3< p) (hp':p< 6) (H:Hyp p):∃ b C:ℝ,0< b∧ 0< C∧ ∀ S₁:ℝ,∃ S₀≥ S₁,1≤ S₀ ∧
  ∀ f,LL1 f→ Norm1 f→ ∃ L:ℕ→ (Pl ≃L[ℝ] Pl),
   (∀ i,av (L i:Pl →ₗ[ℝ] Pl)= (S₀* 2^ i)^ 2∧ Norm1 (pull (L i) f)) ∧
   (∀ i x,‖(L i).symm x‖≤ b/ 16* ‖x‖)∧ ac 0 100⊆ L 0 '' ac 0 1 ∧
   (∀ i,ac 0 ((S₀* 2^ i)^ (1- 2/p)/ C)⊆ L i '' ac 0 1) ∧
   (∀ i z,‖(L i).symm z‖> 1→ ‖(L (i+1)).symm z‖≤ 1→ b≤ ‖(L (i+1)).symm z‖):=by
 obtain ⟨C₀,hC₀⟩:=wp6_ecc hp hp' H
 set C:=max C₀ 1
 have C0:0< C:=lt_of_lt_of_le one_pos (bn _ _)
 have b0:0< 1/ (C* 2^ (1+ 2/p)):=by positivity
 refine ⟨1/ (C* 2^ (1+ 2/p)),C,b0,C0,fun S₁=> ?_⟩
 set b:=1/ (C* 2^ (1+ 2/p)) with hb
 obtain ⟨S₀,h1,hS,hs⟩:=smallS (by linarith:2< p) (C:=C) (lt_min (by positivity:0< b/ 16) (by norm_num:(0:ℝ)< 1/100)) S₁
 refine ⟨S₀,h1,hS,fun f hf hn=> ?_⟩
 have hi:∀ i:ℕ,S₀≤ S₀* 2^ i:=fun i=> le_mul_of_one_le_right (by linarith) (one_le_pow₀ one_le_two)
 have ip:∀ i:ℕ,0< S₀* 2^ i:=fun i=> by positivity
 choose L hd hn' using fun i:ℕ=> wp3_normal hf (ip i)
 have ec:∀ i z,‖(L i).symm z‖≤ C* (S₀* 2^ i)^ (2/p- 1)* ‖z‖:=fun i z =>
  (hC₀ f hf hn (L i) _ (hS.trans (hi i)) (hd i) (hn' i) z).2.trans (by have:=ip i;gcongr;exact bp _ _)
 have sm:∀ i z,‖(L i).symm z‖≤ min (b/ 16) (1/100)* ‖z‖:=fun i z=> (ec i z).trans (aC (hs _ (hi i)) (aJ _))
 refine ⟨L,fun i=> ⟨hd i,hn' i⟩,fun i x=> (sm i x).trans (aC (min_le_left _ _) (aJ _)),fun z hz=> ?_,fun i z hz=> ?_,fun i z hz _=> ?_⟩
 ·refine ⟨(L 0).symm z,?_,by simp⟩
  rw [az] at *
  have:=(sm 0 z).trans (dw (min_le_right _ _) hz (aJ _) (by norm_num));linarith
 ·refine ⟨(L i).symm z,?_,by simp⟩
  rw [az] at *
  have:=ip i
  refine (ec i z).trans ((aw hz (by positivity)).trans (bz ?_))
  rw [show 2/p- 1= -(1- 2/p) by ring,di this.le];field_simp
 ·set T:=(L (i+1)).trans (L i).symm with hT
  have e1:T.trans (L i)= L (i+1):=by ext x;simp [hT]
  have d1:av (T:Pl →ₗ[ℝ] Pl)= 2^ 2:=by
   have e2:av (L (i+1):Pl →ₗ[ℝ] Pl)= av (L i:Pl →ₗ[ℝ] Pl)* av (T:Pl →ₗ[ℝ] Pl):=by
    rw [← LinearMap.det_comp];congr 1;ext x;simp [hT]
   rw [hd,hd] at e2
   have:=ip i
   refine mul_left_cancel₀ (by positivity:(S₀* 2^ i)^ 2≠ 0) (e2.symm.trans (by ring))
  have h4:=(hC₀ _ (wp3_pull hf (L i)).1 (hn' i) T 2 one_le_two d1 (by rw [wp3_comp hf.toLL,e1];exact hn' _) ((L (i+1)).symm z)).1
  have e3:T ((L (i+1)).symm z)= (L i).symm z:=by simp [hT]
  rw [e3] at h4
  have h5:=h4.trans (aC (aC (bp C₀ 1) (by positivity)) (aJ _))
  rw [hb,bN (by positivity)];linarith
open Classical in
lemma mstar_eq {f:ℝ→ ℝ→ ℝ} (hf:LL f) {L:Pl ≃L[ℝ] Pl} {S:ℝ} (hS:0< S) (hd:av (L:Pl →ₗ[ℝ] Pl)= S^ 2) (x:Pl) :
  mstar f L x= aa S* ∫⁻ t in Ico 0 π,aa ‖L.symm (eV t)‖ *
   (if ∃ s:ℝ,‖L x+ s• eV t‖≤ 5 then aa (A f (L x) t) else 0):=by
 set g:Pl→ ENNReal:=fun w=> aa ‖L.symm w‖ *
  (if |ap ℝ (L x) (rt w)| ≤ 5* ‖w‖ then aa (phi f (ap ℝ (L x) (rt w)) (rt w)) else 0) with hg
 have hc:Continuous fun w=> ap ℝ (L x) (rt w):=a7.inner rt_c
 have hm:Measurable g:=by
  refine L.symm.continuous.measurable.norm.ennreal_ofReal.mul (Measurable.ite ?_ ?_ an)
  ·exact bq hc.abs.measurable (measurable_norm.const_mul 5)
  ·exact ((phi_m hf).comp (hc.measurable.prodMk rt_c.measurable)).ennreal_ofReal
 have hr0:∀ z:Pl,z≠ 0→ rt z≠ 0:=fun z hz=> by rw [← aW,rt_n];exact aW.2 hz
 have hom:∀ (r:ℝ) (z:Pl),0< r→ z≠ 0→ g (r• z)= aa (r^ (-2:ℤ))* g z:=by
  intro r z hr hz
  have h1:|r* ap ℝ (L x) (rt z)| ≤ 5* (r* ‖z‖)↔ |ap ℝ (L x) (rt z)| ≤ 5* ‖z‖:=by
   rw [bc,aI hr,bO,mul_le_mul_iff_right₀ hr]
  simp only [hg,map_smul,bR,aY hr.le,rt_sm,inner_smul_right,phi_sm f hr,h1]
  split_ifs
  ·rw [← ad (by positivity),← ad (by positivity),← ad (by positivity)]
   congr 1;simp only [zpow_neg];field_simp
  ·simp
 have hev:∀ z,z≠ 0→ g (-z)= g z:=by
  intro z hz
  have h1:rt (-z)= -rt z:=by have:=rt_sm (-1) z;simpa using this
  simp only [hg,h1,map_neg,norm_neg,inner_neg_right,dC,phi_neg hf _ (hr0 z hz)]
 have h:=C2h hm hom hev L
 have hL0:∀ t,L (eV t)≠ 0:=fun t=> by simpa using eV_0 t
 have e1:∫⁻ t in Ico 0 π,g (eV t)= ∫⁻ t in Ico 0 π,aa ‖L.symm (eV t)‖ *
   (if ∃ s:ℝ,‖L x+ s• eV t‖≤ 5 then aa (A f (L x) t) else 0):=by
  refine cG co fun t ht=> ?_
  simp only [hg,meets (L x) (eV_0 t) 5,rt_e,phi_n f _ ht];rfl
 have e2:mstar f L x= aa (S^ 3)* ∫⁻ t in Ico 0 π,g (L (eV t)):=by
  refine Eq.trans ?_ (ay _ (hm.comp (L.continuous.comp eV_c).measurable))
  refine aB fun t=> ?_
  simp only [hg,map_add,map_smul,meets (L x) (hL0 t) 5,pullA f hS hd,L.symm_apply_apply,n_e]
  split_ifs
  ·rw [ad (by positivity)];simp
  ·simp
 rw [← e1,← h,e2,hd,aI (by positivity),← aL,← ad hS.le]
 congr 2;ring
lemma seg {b:ℝ} (hb:0< b) {r:ℕ} (hr:2≤ r) {v:ℝ} (hv:0< v) {g:ℝ→ ENNReal} (hg:Measurable g)
  (hs:∀ s,g s≠ 0→ 3* b/ 4≤ |s| * v∧ |s| * v≤ 1+ b/ 4) :
  (∫⁻ s,g s* aa (s^ (-2:ℤ)))^ r ≤
   aa ((16/ (9* b^ 2))^ r* (2+ b/ 2)^ (r- 1)* v^ (r+ 1))* ∫⁻ s,g s^ r:=by
 set J:=Icc (-((1+ b/ 4)/ v)) ((1+ b/ 4)/ v)
 have hk:Measurable (J.indicator (1:ℝ→ ENNReal)):=bZ.indicator b8
 have h1:∫⁻ s,g s* aa (s^ (-2:ℤ))≤ aa (16/ (9* b^ 2)* v^ 2)* ∫⁻ s,J.indicator 1 s* g s:=by
  rw [← ay _ (show Measurable fun s=> J.indicator (1:ℝ→ ENNReal) s* g s from hk.mul hg)]
  refine ah fun s=> ?_
  by_cases h0:g s= 0
  ·simp [h0]
  obtain ⟨h2,h3⟩:=hs s h0
  have hJ:s∈ J:=by rw [mem_Icc,← b9,cx hv];exact h3
  simp only [ag hJ,Pi.one_apply,dh]
  rw [bS];gcongr
  have hs0:0< |s|:=by by_contra h;have:|s| = 0:=le_antisymm (not_lt.1 h) (al _);rw [this] at h2;linarith
  have h4:(3* b/ 4)^ 2≤ (|s| * v)^ 2:=bY (by positivity) h2 2
  rw [cO,sq_abs] at h4
  have hs2:0< s^ 2:=by rw [← sq_abs];positivity
  rw [show s^ (-2:ℤ)= (s^ 2)⁻¹ by rw [zpow_neg];rfl,inv_le_iff_one_le_mul₀ hs2,db,db,cx (by positivity)]
  nlinarith
 have hr1:(1:ℝ)< r:=by exact_mod_cast hr
 have h2:=KJ aE hk.aemeasurable hg.aemeasurable hr1
 have hJv:∫⁻ s,J.indicator (1:ℝ→ ENNReal) s= aa ((2+ b/ 2)/ v):=by
  rw [bw b8,Real.volume_Icc];congr 1;ring
 rw [hJv,show (r:ℝ)- 1= ((r- 1:ℕ):ℝ) by rw [Nat.cast_sub (by omega)];simp] at h2
 simp only [bx] at h2
 calc
  _≤ _:=bY du h1 r
  _≤ aa (16/ (9* b^ 2)* v^ 2)^ r* (aa ((2+ b/ 2)/ v)^ (r- 1)* ∫⁻ s,g s^ r):=by
    rw [cO]
    refine ax (h2.trans <| ax (ah fun s=> ?_) _) _
    exact bv du (indicator_le_self' (by simp) s)
  _= _:=by
    rw [← aL,← bG (by positivity),← bG (by positivity),← ad (by positivity)]
    congr 2;obtain ⟨k,rfl⟩:∃ k,r= k+ 1:=⟨r- 1,by omega⟩
    simp only [Nat.add_sub_cancel];rw [cO,div_pow (2+ b/ 2)]
    generalize (16/ (9* b^ 2))^ (k+ 1)= c;generalize (2+ b/ 2)^ k= d;field_simp;ring
open Classical in
lemma ton {W:Pl→ ℝ→ ENNReal} (hW:Measurable (bF W)) (hi:∀ y t (s:ℝ),W (y+ s• eV t) t= W y t)
  {q:ℝ→ ENNReal} (hq:Measurable q) {U:Pl→ ENNReal} (hU:Measurable U) :
  ∫⁻ y in ac (0:Pl) 4,∫⁻ t in Ico 0 π,W y t* (q t* ∫⁻ s:ℝ,U (y+ s• eV t)) ≤
   16* ∫⁻ z,U z* ∫⁻ t in Ico 0 π,q t* (if ∃ s:ℝ,‖z+ s• eV t‖≤ 4 then W z t else 0):=by
 have hB:MeasurableSet (ac (0:Pl) 4):=be.measurableSet
 have hmv:Measurable fun p:(Pl × ℝ) × ℝ=> p.1.1+ p.2• eV p.1.2:=by
  have:=eV_c;exact (by fun_prop:Continuous _).measurable
 have hI:Measurable (bF fun (z:Pl) (t:ℝ)=> if ∃ s:ℝ,‖z+ s• eV t‖≤ 4 then W z t else 0):=by
  refine Measurable.ite ?_ hW an
  have:{a:Pl × ℝ | ∃ s:ℝ,‖a.1+ s• eV a.2‖≤ 4}= {a | |ap ℝ a.1 (nV a.2)| ≤ 4* ‖eV a.2‖}:=by
   ext a;rw [dg,meets _ (eV_0 _),rt_e];rfl
  rw [this]
  have h1:=eV_c;have h2:=nV_c
  exact (bQ (by fun_prop) (by fun_prop)).measurableSet
 have hS:Measurable fun p:Pl × ℝ=> ∫⁻ s:ℝ,U (p.1+ s• eV p.2):=(hU.comp hmv).lintegral_prod_right'
 have key:∀ t,∫⁻ y in ac (0:Pl) 4,W y t* (q t* ∫⁻ s:ℝ,U (y+ s• eV t)) ≤
   ∫⁻ z,16* (U z* (q t* (if ∃ s:ℝ,‖z+ s• eV t‖≤ 4 then W z t else 0))):=by
  intro t
  have hWt:Measurable fun z=> W z t:=hW.comp (dj.prodMk an)
  have hm1:Measurable fun p:Pl × ℝ=> p.1+ p.2• eV t:=(by fun_prop:Continuous _).measurable
  have hm2:Measurable fun p:Pl × ℝ=> p.1- p.2• eV t:=(by fun_prop:Continuous _).measurable
  set B:Pl→ ENNReal:=(ac (0:Pl) 4).indicator 1 with hBd
  have hBm:Measurable B:=bZ.indicator hB
  calc
   _= ∫⁻ y,∫⁻ s:ℝ,q t* (B y* (W (y+ s• eV t) t* U (y+ s• eV t))):=by
      rw [← aM hB]
      refine aB fun y=> ?_
      have hUy:Measurable fun s:ℝ=> U (y+ s• eV t):=hU.comp (hm1.comp (an.prodMk dj))
      simp only [hi]
      rw [ay _ ((hUy.const_mul _).const_mul _),ay _ (hUy.const_mul _),ay _ hUy]
      by_cases h:y∈ ac (0:Pl) 4
      ·simp only [hBd,ag h,Pi.one_apply,dh];exact bO _ _ _
      ·simp [hBd,ai h]
   _= ∫⁻ s:ℝ,∫⁻ y,q t* (B y* (W (y+ s• eV t) t* U (y+ s• eV t))):=
      bA (((hBm.comp bh).mul ((hWt.comp hm1).mul (hU.comp hm1))).const_mul _).aemeasurable
   _= ∫⁻ s:ℝ,∫⁻ z,q t* (B (z- s• eV t)* (W z t* U z)):=by
      refine aB fun s=> ?_
      rw [← lintegral_add_right_eq_self (fun z=> q t* (B (z- s• eV t)* (W z t* U z))) (s• eV t)]
      simp only [dm]
   _= ∫⁻ z,∫⁻ s:ℝ,q t* (B (z- s• eV t)* (W z t* U z)):=
      (bA (((hBm.comp hm2).mul ((hWt.comp bh).mul (hU.comp bh))).const_mul _).aemeasurable).symm
   _≤ _:=by
      refine ah fun z=> ?_
      have hBz:Measurable fun s:ℝ=> B (z- s• eV t):=hBm.comp (hm2.comp (an.prodMk dj))
      dsimp only
      rw [ay _ (hBz.mul_const _),bl _ hBz]
      split_ifs with h
      ·obtain ⟨s₀,h0⟩:=h
       have:∫⁻ s:ℝ,B (z- s• eV t)≤ 16:=by
        calc
         _≤ ∫⁻ s,(Icc (-s₀- 8) (-s₀+ 8)).indicator (1:ℝ→ ENNReal) s:=by
           refine ah fun s=> ?_
           by_cases hs:z- s• eV t∈ ac (0:Pl) 4
           ·have h2:‖(s₀+ s)• eV t‖≤ 8:=by
             rw [show (s₀+ s)• eV t= (z+ s₀• eV t)- (z- s• eV t) by module]
             have:=az.1 hs
             linarith [norm_sub_le (z+ s₀• eV t) (z- s• eV t)]
            rw [bR,n_e,bW,aP,b9] at h2
            rw [ag (by constructor<;>linarith)]
            exact indicator_le_self' (by simp) _
           ·simp [hBd,ai hs]
         _= 16:=by rw [bw b8,Real.volume_Icc];ring_nf;norm_num
       calc
        _≤ q t* (16* (W z t* U z)):=by gcongr
        _= _:=by ring
      ·have:∀ s:ℝ,B (z- s• eV t)= 0:=fun s=> by
        refine ai (fun hs=> h ⟨-s,?_⟩) _
        rw [neg_smul,← sub_eq_add_neg];exact az.1 hs
       simp [this]
 have hm3:Measurable (bF fun (z:Pl) (t:ℝ)=> 16* (U z* (q t* (if ∃ s:ℝ,‖z+ s• eV t‖≤ 4 then W z t else 0)))):=
  ((hU.comp bh).mul ((hq.comp ba).mul hI)).const_mul _
 calc
  _= ∫⁻ t in Ico 0 π,∫⁻ y in ac (0:Pl) 4,W y t* (q t* ∫⁻ s:ℝ,U (y+ s• eV t)):=
    bA (hW.mul ((hq.comp ba).mul hS)).aemeasurable
  _≤ _:=ah fun t=> key t
  _= _:=(bA hm3.aemeasurable).symm
  _= _:=by
    rw [← aq _ _ (by norm_num)]
    refine aB fun z=> ?_
    have h1:Measurable fun t=> q t* (if ∃ s:ℝ,‖z+ s• eV t‖≤ 4 then W z t else 0):=
     hq.mul hI.of_uncurry_left
    rw [← ay _ h1,← ay _ (h1.const_mul _)]
lemma wp7_far (b:ℝ) (hb:0< b) (r:ℕ) (hr:2≤ r):∃ C:ℝ,∀ f,LL f→ ∀ (h:Pl),‖h‖≤ 1 →
  ∀ (L:Pl ≃L[ℝ] Pl) (S τ:ℝ),0< S→ 1≤ τ→ av (L:Pl →ₗ[ℝ] Pl)= S^ 2 →
  (∀ x,‖L x‖≤ S* τ* ‖x‖)→ (∀ x,‖L.symm x‖≤ τ/ S* ‖x‖)→ (∀ x,‖L.symm x‖≤ b/ 16* ‖x‖) →
  ∀ (E:Set Pl),MeasurableSet E→ (∀ z∈ E,b≤ ‖L.symm z‖∧ ‖L.symm z‖≤ 1)→ ∀ u:Pl→ ENNReal,Measurable u →
  ∫⁻ y in ac (0:Pl) 4,∫⁻ t in Ico 0 π,aa (A f y t+ A f (y+ h) t) *
    (∫⁻ s:ℝ,E.indicator u (y+ s• eV t)* aa (s^ (-2:ℤ)))^ r
   ≤ aa (C* S^ (1- (r:ℤ))* τ^ r) *
    ∫⁻ x in ac (0:Pl) 1,u (L x)^ r* (mstar f L x+ mstar f L (x+ L.symm h)):=by
 classical
 set K:=(16/ (9* b^ 2))^ r* (2+ b/ 2)^ (r- 1) with hK
 have hK0:0≤ K:=by positivity
 refine ⟨16* K,fun f hf h hh L S τ hS hτ hd _ hL1 hL2 E hE hEb u hu=> ?_⟩
 have hτ0:0< τ:=by linarith
 set v:ℝ→ ℝ:=fun t=> ‖L.symm (eV t)‖ with hv
 have hv0:∀ t,0< v t:=fun t=> aW.2 (by simpa using eV_0 t)
 have hvm:Measurable v:=(L.symm.continuous.comp eV_c).norm.measurable
 have hv1:∀ t,v t≤ τ/ S:=fun t=> by have:=hL1 (eV t);rwa [n_e,bW] at this
 set W:Pl→ ℝ→ ENNReal:=fun y t=> aa (A f y t+ A f (y+ h) t) with hWd
 have hAc:Continuous fun p:Pl × ℝ=> A f p.1 p.2:=by
  have:=nV_c;exact hf.cont.comp (by fun_prop:Continuous fun p:Pl × ℝ=> ((ap ℝ p.1 (nV p.2):ℝ),p.2))
 have hA0:∀ y t,0≤ A f y t:=fun y t=> (hf.pos _ _).le
 have hWm:Measurable (bF W):=
  (hAc.add (hAc.comp (by fun_prop:Continuous fun p:Pl × ℝ=> (p.1+ h,p.2)))).measurable.ennreal_ofReal
 have hAi:∀ y t (s:ℝ),A f (y+ s• eV t) t= A f y t:=fun y t s=> by
  unfold A;rw [inner_add_left,cA,inn_e];simp
 have hWi:∀ y t (s:ℝ),W (y+ s• eV t) t= W y t:=fun y t s=> by
  simp only [hWd,hAi,add_right_comm y (s• eV t) h]
 set U:Pl→ ENNReal:=fun z=> E.indicator u z^ r with hUd
 have hUm:Measurable U:=(hu.indicator hE).pow_const r
 set q:ℝ→ ENNReal:=fun t=> aa (K* v t^ (r+ 1)) with hqd
 have hqm:Measurable q:=((hvm.pow_const _).const_mul _).ennreal_ofReal
 have hU0:∀ z,U z≠ 0→ z∈ E:=fun z hz=> by
  by_contra h';exact hz (by simp only [hUd,ai h'];exact zero_pow (by omega))
 have s1:∀ y∈ ac (0:Pl) 4,∀ t,(∫⁻ s:ℝ,E.indicator u (y+ s• eV t)* aa (s^ (-2:ℤ)))^ r
   ≤ q t* ∫⁻ s:ℝ,U (y+ s• eV t):=by
  intro y hy t
  refine seg hb hr (hv0 t) ((hu.indicator hE).comp (by fun_prop:Continuous fun s:ℝ=> y+ s• eV t).measurable) fun s hs=> ?_
  have hz:y+ s• eV t∈ E:=by by_contra h';exact hs (ai h' _)
  obtain ⟨h1,h2⟩:=hEb _ hz
  have h3:‖L.symm y‖≤ b/ 4:=(hL2 y).trans (by have:=az.1 hy;nlinarith)
  have h4:‖s• L.symm (eV t)‖= |s| * v t:=by rw [bR,aP]
  rw [map_add,map_smul] at h1 h2
  rw [← h4]
  have h5:=cQ (L.symm y) (s• L.symm (eV t))
  have h6:=norm_sub_le (L.symm y+ s• L.symm (eV t)) (L.symm y)
  rw [add_sub_cancel_left] at h6
  constructor<;>linarith
 have s2:∀ x,∫⁻ t in Ico 0 π,q t* (if ∃ s:ℝ,‖L x+ s• eV t‖≤ 4 then W (L x) t else 0) ≤
   aa (K* (τ/ S)^ r* S⁻¹)* (mstar f L x+ mstar f L (x+ L.symm h)):=by
  intro x
  set I:Pl→ ℝ→ ENNReal:=fun x t=> aa (v t)* (if ∃ s:ℝ,‖L x+ s• eV t‖≤ 5 then aa (A f (L x) t) else 0) with hI
  have hIm:∀ x,Measurable (I x):=fun x=> by
   refine hvm.ennreal_ofReal.mul (Measurable.ite ?_ (hAc.comp (by fun_prop:Continuous fun t:ℝ=> (L x,t))).measurable.ennreal_ofReal an)
   have:{t:ℝ | ∃ s:ℝ,‖L x+ s• eV t‖≤ 5}= {t | |ap ℝ (L x) (nV t)| ≤ 5* ‖eV t‖}:=by
    ext t;rw [dg,meets _ (eV_0 _),rt_e];rfl
   rw [this]
   have h1:=eV_c;have h2:=nV_c
   exact (bQ (by fun_prop) (by fun_prop)).measurableSet
  have hms:∀ x,∫⁻ t in Ico 0 π,I x t= aa S⁻¹* mstar f L x:=fun x=> by
   rw [mstar_eq hf hS hd,← aL,← ad (by positivity),inv_mul_cancel₀ hS.ne',ENNReal.ofReal_one,dh]
  calc
   _≤ ∫⁻ t in Ico 0 π,aa (K* (τ/ S)^ r)* (I x t+ I (x+ L.symm h) t):=by
     refine ah fun t=> ?_
     split_ifs with h4
     ·obtain ⟨s,h4⟩:=h4
      have h5:∃ s:ℝ,‖L x+ s• eV t‖≤ 5:=⟨s,by linarith⟩
      have h6:∃ s:ℝ,‖L (x+ L.symm h)+ s• eV t‖≤ 5:=⟨s,by
       rw [map_add,L.apply_symm_apply,add_right_comm];linarith [cQ (L x+ s• eV t) h]⟩
      simp only [hI,if_pos h5,if_pos h6]
      rw [← mul_add,← aR (hA0 _ _) (hA0 _ _),← aL,← ad (by positivity)]
      simp only [map_add,L.apply_symm_apply]
      rw [← ad (by have:=hv0 t;positivity),← ad (by have:=hv0 t;positivity)]
      refine af (aC ?_ (add_nonneg (hA0 _ _) (hA0 _ _)))
      rw [pow_succ,← aL]
      have:=hv0 t;have:=hv1 t
      gcongr
     ·simp
   _= _:=by
     rw [ay _ (show Measurable fun t=> I x t+ I (x+ L.symm h) t from (hIm _).add (hIm _)),aK (hIm _),hms,hms,← mul_add,← aL,← ad (by positivity)]
 set H:Pl→ ENNReal:=fun z=> ∫⁻ t in Ico 0 π,q t* (if ∃ s:ℝ,‖z+ s• eV t‖≤ 4 then W z t else 0) with hH
 have s3:∫⁻ z,U z* H z≤ aa (S^ 2)* ∫⁻ x in ac (0:Pl) 1,U (L x)* H (L x):=by
  have hB:MeasurableSet (ac (0:Pl) 1):=be.measurableSet
  have:=lintegral_image_eq_lintegral_abs_det_fderiv_mul (aE:dr Pl) hB
   (f':=fun _=> (L:Pl →L[ℝ] Pl)) (fun x _=> (L:Pl →L[ℝ] Pl).hasFDerivAt.hasFDerivWithinAt) L.injective.injOn (fun z=> U z* H z)
  simp only [ContinuousLinearEquiv.coe_coe] at this
  rw [aq _ _ au] at this
  have e:|av (L:Pl →ₗ[ℝ] Pl)| = S^ 2:=by rw [hd,aI (by positivity)]
  rw [← e];refine bD ?_ this.le
  rw [← aM (by rw [L.image_eq_preimage_symm];exact L.symm.continuous.measurable hB)]
  refine ah fun z=> ?_
  by_cases hz:U z= 0
  ·simp [hz]
  ·rw [ag]
   exact ⟨L.symm z,az.2 (hEb z (hU0 z hz)).2,by simp⟩
 calc
  _≤ ∫⁻ y in ac (0:Pl) 4,∫⁻ t in Ico 0 π,W y t* (q t* ∫⁻ s:ℝ,U (y+ s• eV t)):=by
    refine bb be.measurableSet fun y hy=> ah fun t=> ?_
    exact ax (s1 y hy t) _
  _≤ 16* ∫⁻ z,U z* H z:=ton hWm hWi hqm hUm
  _≤ 16* (aa (S^ 2)* ∫⁻ x in ac (0:Pl) 1,aa (K* (τ/ S)^ r* S⁻¹) *
     (u (L x)^ r* (mstar f L x+ mstar f L (x+ L.symm h)))):=by
    refine ax (s3.trans (ax (ah fun x=> ?_) _)) _
    rw [bO]
    exact bP (bY du (indicator_le_self' (by simp) _) r) (s2 x)
  _= _:=by
    rw [aq _ _ au,← aL,← aL]
    congr 1
    rw [show (16:ENNReal)= aa 16 by norm_num,← ad (by norm_num),← ad (by positivity)]
    congr 1
    rw [zpow_sub₀ hS.ne',zpow_one,zpow_natCast,div_pow];field_simp
open Filter Topology in
lemma ars_log:Tendsto (fun u:ℝ=> arsinh u- bL u) atTop (𝓝 (bL 2)):=by
 have h1:Tendsto (fun u:ℝ=> bL (1+ √(u⁻¹^ 2+ 1))) atTop (𝓝 (bL 2)):=by
  have h2:Tendsto (fun u:ℝ=> 1+ √(u⁻¹^ 2+ 1)) atTop (𝓝 (1+ √((0:ℝ)^ 2+ 1))):=
   ((tendsto_inv_atTop_zero.pow 2).add_const 1).sqrt.const_add 1
  have h3:(1+ √((0:ℝ)^ 2+ 1))= 2:=by norm_num
  rw [h3] at h2;exact h2.log two_ne_zero
 refine h1.congr' ?_
 filter_upwards [eventually_gt_atTop 0] with u hu
 have h4:0< u+ √(1+ u^ 2):=by positivity
 rw [arsinh,← Real.log_div h4.ne' hu.ne',add_div,div_self hu.ne']
 congr 2
 rw [← Real.sqrt_sq hu.le,← Real.sqrt_div' _ (by positivity),Real.sqrt_sq hu.le];congr 1;field_simp
open Filter Topology in
lemma ars_dif {a a':ℝ} (ha:0< a) (ha':0< a') (σ σ':ℝ) :
  Tendsto (fun s:ℝ=> arsinh ((s- σ')/ a')- arsinh ((s- σ)/ a)) atTop (𝓝 (bL (a/ a'))):=by
 have hl:∀ {b:ℝ},0< b→ ∀ τ:ℝ,Tendsto (fun s:ℝ=> (s- τ)/ b) atTop atTop:=fun hb τ =>
  (tendsto_atTop_add_const_right _ (-τ) tendsto_id).atTop_div_const hb
 have h1:Tendsto (fun s:ℝ=> bL ((1+ (σ- σ')* (s- σ)⁻¹)* (a/ a'))) atTop (𝓝 (bL ((1+ (σ- σ')* 0)* (a/ a')))):=by
  refine Tendsto.log (((tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ (-σ) tendsto_id)).const_mul _ |>.const_add 1).mul_const _) ?_
  have:a/ a'≠ 0:=by positivity
  simpa using this
 have h2:=((ars_log.comp (hl ha' σ')).sub (ars_log.comp (hl ha σ))).add h1
 simp only [mul_zero,add_zero,dh,sub_self,zero_add] at h2
 refine h2.congr' ?_
 filter_upwards [eventually_gt_atTop σ,eventually_gt_atTop σ'] with s h3 h4
 have h5:0< s- σ:=by linarith
 have h6:0< s- σ':=by linarith
 have h7:(1+ (σ- σ')* (s- σ)⁻¹)* (a/ a')= ((s- σ')/ a')/ ((s- σ)/ a):=by field_simp;ring
 simp only [Function.comp_apply]
 have h8:=Real.log_div (x:=(s- σ')/ a') (y:=(s- σ)/ a) (by positivity) (by positivity)
 rw [h7,h8];ring
open Filter Topology in
lemma lineint {a a':ℝ} (ha:0< a) (ha':0< a') (σ σ':ℝ)
  (hi:aN fun s:ℝ=> (√((s- σ')^ 2+ a'^ 2))⁻¹- (√((s- σ)^ 2+ a^ 2))⁻¹) :
  ∫ s:ℝ,((√((s- σ')^ 2+ a'^ 2))⁻¹- (√((s- σ)^ 2+ a^ 2))⁻¹)= -2* bL (a'/ a):=by
 have hd:∀ {b:ℝ},0< b→ ∀ τ s:ℝ,HasDerivAt (fun s:ℝ=> arsinh ((s- τ)/ b)) (√((s- τ)^ 2+ b^ 2))⁻¹ s:=by
  intro b hb τ s
  have h:=(((hasDerivAt_id s).sub_const τ).div_const b).arsinh
  refine h.congr_deriv ?_
  have:√((s- τ)^ 2+ b^ 2)= √(1+ ((s- τ)/ b)^ 2)* b:=by
   nth_rewrite 3 [← Real.sqrt_sq hb.le];rw [← Real.sqrt_mul (by positivity)];congr 1;field_simp;ring
  rw [this];simp only [id,smul_eq_mul,mul_inv,one_div]
 have hbot:Tendsto (fun s:ℝ=> arsinh ((s- σ')/ a')- arsinh ((s- σ)/ a)) atBot (𝓝 (-bL (a/ a'))):=by
  have:=((ars_dif ha ha' (-σ) (-σ')).comp tendsto_neg_atBot_atTop).neg
  refine this.congr fun s=> ?_
  simp only [Function.comp_apply]
  rw [show (-s- -σ')/ a'= -((s- σ')/ a') by ring,show (-s- -σ)/ a= -((s- σ)/ a) by ring,arsinh_neg,arsinh_neg];ring
 rw [integral_of_hasDerivAt_of_tendsto (fun s=> (hd ha' σ' s).sub (hd ha σ s)) hi hbot (ars_dif ha ha' σ σ'),
  Real.log_div ha.ne' ha'.ne',Real.log_div ha'.ne' ha.ne'];ring
def kr (k x w:Pl):ℝ:=1/(2*π*‖x+ k- w‖)- 1/(2*π*‖x- w‖)
lemma kr_eq (k x w:Pl):kr k x w= (2*π)⁻¹* (‖x+ k- w‖⁻¹- ‖x- w‖⁻¹):=by unfold kr;rw [one_div,one_div,mul_inv,mul_inv (2*π)];ring
lemma kr_m (k x:Pl):Measurable (kr k x):=by unfold kr;fun_prop
def mm (u:ℝ):ENNReal:=(aa √|u|)⁻¹
lemma mm_m:Measurable mm:=by unfold mm;fun_prop
lemma mm_neg (u:ℝ):mm (-u)= mm u:=by simp [mm]
lemma mm0 (u:ℝ):mm u≠ 0:=by simp [mm]
lemma mmD {T:ℝ} (hT:0< T):∫⁻ u in Icc (-T) T,mm u< ⊤:=by
 have h1:∫⁻ u in Ioc 0 T,mm u< ⊤:=by
  have h:=(bT hT.le).1 (cC (a:=0) (b:=T) (r:=-(1/2)) (by norm_num))
  refine lt_of_eq_of_lt (cG cn fun u hu=> ?_) h.lintegral_lt_top
  have hu:0< u:=hu.1
  simp only [mm]
  rw [aI hu,← ENNReal.ofReal_inv_of_pos (Real.sqrt_pos.2 hu),Real.sqrt_eq_rpow,di hu.le]
 have h2:∫⁻ u in Ico (-T) 0,mm u= ∫⁻ u in Ioc 0 T,mm u:=by
  have:=(Measure.measurePreserving_neg (aE:dr ℝ)).setLIntegral_comp_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding mm (Ioc 0 T)
  simp only [mm_neg] at this;rw [← this];simp
 have h3:Icc (-T) T⊆ (Ico (-T) 0∪ Ioc 0 T)∪ {0}:=by
  intro u hu;rcases lt_trichotomy u 0 with h | h | h
  ·exact Or.inl (Or.inl ⟨hu.1,h⟩)
  ·exact Or.inr h
  ·exact Or.inl (Or.inr ⟨h,hu.2⟩)
 calc
  _≤ _:=bi h3
  _≤ _:=lintegral_union_le _ _ _
  _≤ _:=add_le_add_left (lintegral_union_le _ _ _) _
  _< ⊤:=by rw [h2];simp [h1]
lemma mm_sh {ρ T σ:ℝ} (h:|σ| + ρ≤ T):∫⁻ s in Icc (-ρ) ρ,mm (s- σ)≤ ∫⁻ u in Icc (-T) T,mm u:=by
 rw [← aM b8,← aM b8,← lintegral_sub_right_eq_self ((Icc (-T) T).indicator mm) σ]
 refine ah fun s=> ?_
 by_cases hs:s∈ Icc (-ρ) ρ
 ·have:=b9.1 (le_refl |σ|)
  rw [ag hs,ag (by constructor<;>linarith [hs.1,hs.2])]
 ·simp [ai hs]
lemma mm_bd (d s:ℝ):aa (√(s^ 2+ d^ 2))⁻¹≤ mm d* mm s:=by
 by_cases hd:d= 0
 ·rw [show mm d= ⊤ by simp [mm,hd],ENNReal.top_mul (mm0 s)];exact le_top
 by_cases hs:s= 0
 ·rw [show mm s= ⊤ by simp [mm,hs],ENNReal.mul_top (mm0 d)];exact le_top
 have h1:=abs_pos.2 hd;have h2:=abs_pos.2 hs
 unfold mm
 rw [← ENNReal.ofReal_inv_of_pos (Real.sqrt_pos.2 h1),← ENNReal.ofReal_inv_of_pos (Real.sqrt_pos.2 h2),← ad (by positivity),
  ← mul_inv,← Real.sqrt_mul h1.le]
 gcongr;nlinarith [aU (|d| - |s|),sq_abs d,sq_abs s]
lemma nrm (y:Pl) (p s t:ℝ):‖y- (p• nV t+ s• eV t)‖= √((s- ap ℝ y (eV t))^ 2+ (ap ℝ y (nV t)- p)^ 2):=by
 rw [← Real.sqrt_sq (aJ _),nsq];congr 1
 have h1:=bH t
 rw [inn,inn];simp only [nV,eV,PiLp.sub_apply,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,Matrix.cons_val_zero,Matrix.cons_val_one]
 have h2:cos t^ 2= 1- sin t^ 2:=by linarith
 ring_nf;simp only [h2];ring
lemma ab_n (y:Pl) {w:Pl} (h:‖w‖= 1):|ap ℝ y w| ≤ ‖y‖:=by have:=bC y w;rwa [h,bW] at this
lemma kr_bd (k x:Pl) (p s t:ℝ):‖kr k x (p• nV t+ s• eV t)‖ₑ≤ aa (8* ‖k‖* (1+ s^ 2)⁻¹) +
  (Icc (-(2* (‖x‖+ ‖k‖+ 1))) (2* (‖x‖+ ‖k‖+ 1))).indicator (fun s=> mm (p- ap ℝ (x+ k) (nV t))* mm (s- ap ℝ (x+ k) (eV t))
   + mm (p- ap ℝ x (nV t))* mm (s- ap ℝ x (eV t))) s:=by
 set w:=p• nV t+ s• eV t with hw
 have hp:(2*π)⁻¹≤ 1:=inv_le_one_of_one_le₀ (by linarith [pi_gt_three])
 have h0:‖kr k x w‖ₑ≤ aa |‖x+ k- w‖⁻¹- ‖x- w‖⁻¹|:=by
  rw [c7,kr_eq,bc,aI (by positivity:0< (2*π)⁻¹)]
  exact af (bv (al _) hp)
 refine h0.trans ?_
 by_cases hs:s∈ Icc (-(2* (‖x‖+ ‖k‖+ 1))) (2* (‖x‖+ ‖k‖+ 1))
 ·rw [ag hs]
  refine bD ?_ df
  refine (af (abs_sub _ _)).trans ?_
  rw [bm (by positivity),bm (by positivity),aR (by positivity) (by positivity)]
  refine bu ?_ ?_<;>rw [hw,nrm,← mm_neg (p- _),neg_sub]<;>exact mm_bd _ _
 ·refine bD (af ?_) dl
  rw [mem_Icc,← b9,not_le] at hs
  have h1:|s| ≤ ‖w‖:=by
   have:ap ℝ w (eV t)= s:=by rw [hw,inn];simp [nV,eV];linear_combination s* bH t
   rw [← this];exact ab_n w (n_e t)
  have hx:=aJ x;have hk:=aJ k
  have h2:|s| / 2≤ ‖x+ k- w‖:=by have:=norm_sub_norm_le w (x+ k);rw [norm_sub_rev] at this;have:=cQ x k;linarith
  have h3:|s| / 2≤ ‖x- w‖:=by have:=norm_sub_norm_le w x;rw [norm_sub_rev] at this;linarith
  have hs1:1≤ |s|:=by linarith
  have h4:0< ‖x+ k- w‖:=by linarith
  have h5:0< ‖x- w‖:=by linarith
  have h6:|‖x- w‖- ‖x+ k- w‖| ≤ ‖k‖:=by
   have:=abs_norm_sub_norm_le (x- w) (x+ k- w);rwa [show x- w- (x+ k- w)= -k by abel,norm_neg] at this
  rw [inv_sub_inv h4.ne' h5.ne',abs_div,aI (mul_pos h4 h5),← dK]
  have h7:(1+ s^ 2)/ 8≤ ‖x+ k- w‖* ‖x- w‖:=by
   refine bD ?_ (dw h2 h3 (by positivity) h4.le);nlinarith [sq_abs s]
  calc
   _≤ ‖k‖/ ((1+ s^ 2)/ 8):=by gcongr
   _= _:=by field_simp
lemma kr_fin (k x:Pl):∃ C:ENNReal,C≠ ⊤∧ ∀ t,∫⁻ p in Icc (-8:ℝ) 8,∫⁻ s:ℝ,‖kr k x (p• nV t+ s• eV t)‖ₑ≤ C:=by
 set R:=‖x‖+ ‖k‖+ 1 with hR
 have hx:=aJ x;have hk:=aJ k
 set D:=∫⁻ u in Icc (-(8+ 3* R)) (8+ 3* R),mm u with hD
 have hDt:D< ⊤:=mmD (by positivity)
 set C₁:=∫⁻ s:ℝ,aa (8* ‖k‖* (1+ s^ 2)⁻¹) with hC
 have hC1:C₁< ⊤:=(integrable_inv_one_add_sq.const_mul _).lintegral_lt_top
 refine ⟨C₁* 16+ (D* D+ D* D),by finiteness,fun t=> ?_⟩
 have hin:∀ y:Pl,‖y‖≤ R→ ∀ {w:Pl},‖w‖= 1→ ∀ ρ,ρ≤ 8+ 2* R→ ∫⁻ s in Icc (-ρ) ρ,mm (s- ap ℝ y w)≤ D:=fun y hy w hw ρ hρ =>
  mm_sh (by have:=ab_n y hw;linarith)
 have hxk:‖x+ k‖≤ R:=(cQ x k).trans (by linarith)
 have hx':‖x‖≤ R:=by linarith
 have ms:∀ a:ℝ,Measurable fun s=> mm (s- a):=fun a=> mm_m.comp (dj.sub_const a)
 have h1:∀ p,∫⁻ s:ℝ,‖kr k x (p• nV t+ s• eV t)‖ₑ≤ C₁+ (mm (p- ap ℝ (x+ k) (nV t))* D+ mm (p- ap ℝ x (nV t))* D):=by
  intro p
  refine (ah fun s=> kr_bd k x p s t).trans ?_
  rw [aK (by fun_prop),aM b8,aK ((ms _).const_mul _),ay _ (ms _),ay _ (ms _)]
  gcongr
  ·exact hin _ hxk (n_e t) _ (by linarith)
  ·exact hin _ hx' (n_e t) _ (by linarith)
 refine (ah fun p=> h1 p).trans ?_
 rw [aK an,aK ((ms _).mul_const _),bl _ (ms _),bl _ (ms _),bB,Real.volume_Icc]
 gcongr
 ·norm_num
 ·exact hin _ hxk (n_n t) 8 (by linarith)
 ·exact hin _ hx' (n_n t) 8 (by linarith)
lemma wp7_potential {g c:ℝ→ ℝ→ ℝ} (hg:LL g) (hc:Continuous fun q:ℝ × ℝ=> c q.1 q.2)
  (hev:∀ p t,c (-p) (t+ π)= c p t) (h01:∀ p t,0≤ c p t∧ c p t≤ 1) (h8:∀ p t,8< |p| → c p t= 0)
  (k x:Pl) (hk:k≠ 0) :
  aN (fun w:Pl=> (1/(2*π*‖x+ k- w‖)- 1/(2*π*‖x- w‖))* Mc g c w) ∧
  Vc g c k x= ∫ w:Pl,(1/(2*π*‖x+ k- w‖)- 1/(2*π*‖x- w‖))* Mc g c w:=by
 change aN (fun w=> kr k x w* Mc g c w)∧ _= ∫ w,kr k x w* Mc g c w
 set ψ:ℝ→ ℝ→ ℝ:=fun p t=> c p t* g p t with hψ
 have hψc:Continuous fun q:ℝ × ℝ=> ψ q.1 q.2:=hc.mul hg.cont
 have hψ8:∀ p t,8< |p| → ψ p t= 0:=fun p t h=> by simp only [hψ,h8 p t h,zero_mul]
 obtain ⟨B,hB⟩:=(dx.prod dx:IsCompact (Icc (-8:ℝ) 8 ×ˢ Icc (0:ℝ) π)).exists_bound_of_continuousOn hψc.continuousOn
 obtain ⟨C,hC,hK⟩:=kr_fin k x
 have hnc:=nV_c;have hec:=eV_c
 set ν:dr ℝ:=aE.restrict (Ioc 0 π) with hν
 have hln:∀ t (p s:ℝ),ap ℝ (p• nV t+ s• eV t) (nV t)= p:=fun t p s=> by
  rw [inn];simp [nV,eV];linear_combination p* bH t
 set G:Pl × ℝ→ ℝ:=fun q=> kr k x q.1* ψ (ap ℝ q.1 (nV q.2)) q.2 with hG
 have hGm:Measurable G:=((kr_m k x).comp bh).mul
  (hψc.comp (by fun_prop:Continuous fun q:Pl × ℝ=> ((ap ℝ q.1 (nV q.2):ℝ),q.2))).measurable
 have hGt:∀ t∈ Ioc 0 π,∫⁻ w,‖G (w,t)‖ₑ≤ aa B* C:=by
  intro t ht
  obtain ⟨e,he,heq⟩:=lcoord t
  have hm:Measurable fun w=> ‖G (w,t)‖ₑ:=(hGm.comp (dj.prodMk an)).enorm
  rw [← he.lintegral_comp hm,Measure.volume_eq_prod,
   lintegral_prod (fun q=> ‖G (e q,t)‖ₑ) (hm.comp e.measurable).aemeasurable]
  calc
   _≤ ∫⁻ p in Icc (-8:ℝ) 8,aa B* ∫⁻ s:ℝ,‖kr k x (p• nV t+ s• eV t)‖ₑ:=by
     rw [← aM b8]
     refine ah fun p=> ?_
     simp only [hG,heq,hln]
     by_cases hp:p∈ Icc (-8:ℝ) 8
     ·rw [ag hp,← aq _ _ au]
      refine ah fun s=> ?_
      rw [enorm_mul,bS];gcongr
      rw [← cl]
      exact af (hB (p,t) ⟨hp,ht.1.le,ht.2⟩)
     ·rw [mem_Icc,← b9,not_le] at hp
      simp [hψ8 p t hp]
   _≤ _:=by
     rw [aq _ _ au];gcongr;exact hK t
 have hGi:aN G (aE.prod ν):=by
  refine ⟨hGm.aestronglyMeasurable,?_⟩
  rw [HasFiniteIntegral,lintegral_prod_symm _ hGm.enorm.aemeasurable]
  calc
   _≤ ∫⁻ _ in Ioc 0 π,aa B* C:=bb cn hGt
   _< ⊤:=by rw [bB,Real.volume_Ioc];finiteness
 have hMc:∀ w,kr k x w* Mc g c w= ∫ t,G (w,t) ∂ν:=fun w=> by
  simp only [hG];rw [aO,Mc,aS bI.le];rfl
 simp only [hMc]
 refine ⟨hGi.integral_prod_left,?_⟩
 rw [integral_integral_swap (f:=fun w t=> G (w,t)) hGi,Vc,aS bI.le,← aO]
 refine integral_congr_ae ?_
 filter_upwards [hGi.prod_left_ae] with t hGt'
 obtain ⟨e,he,heq⟩:=lcoord t
 have h1:aN (fun q:ℝ × ℝ=> G (e q,t)) (aE.prod aE):=(he.integrable_comp_emb e.measurableEmbedding).2 hGt'
 rw [← he.integral_comp' (fun w=> G (w,t)),Measure.volume_eq_prod,integral_prod _ h1,← aO]
 refine integral_congr_ae ?_
 have hne:∀ a:ℝ,∀ᵐ p:ℝ,p≠ a:=fun a=> by simp [ae_iff,measure_singleton]
 filter_upwards [h1.prod_right_ae,hne (ap ℝ (x+ k) (nV t)),hne (ap ℝ x (nV t))] with p hp h2 h3
 simp only [hG,heq,hln] at hp ⊢
 rw [integral_mul_const]
 change -(1/π)* (ψ p t* _)= _
 by_cases h0:ψ p t= 0
 ·simp [h0]
 have hp':=((integrable_mul_const_iff (IsUnit.mk0 _ h0) _).1 hp)
 simp only [kr_eq,nrm] at hp' ⊢
 have hp'':=(integrable_const_mul_iff (IsUnit.mk0 _ (by positivity:(2*π)⁻¹≠ 0)) _).1 hp'
 simp only [← sq_abs (ap ℝ (x+ k) (nV t)- p),← sq_abs (ap ℝ x (nV t)- p)] at hp'' ⊢
 rw [aO,lineint (abs_pos.2 (sub_ne_zero.2 h3.symm)) (abs_pos.2 (sub_ne_zero.2 h2.symm)) _ _ hp'']
 field_simp
lemma tail_int {a b:ℝ} (hb:0< b) (hab:a< b):∃ C:ℝ≥0,∀ (g:Pl→ ℝ≥0∞) (D:ℝ≥0∞),
  (∀ R:ℝ,1≤ R→ ∫⁻ w in ac 0 R,g w≤ D* aa (R^ a)) →
  ∫⁻ w in {w | 1/2≤ ‖w‖},g w* aa (‖w‖^ (-b))≤ C* D:=by
 set r:ℝ:=2^ (a- b) with hr
 have r0:0< r:=by positivity
 have r1:r< 1:=rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
 have hsum:Summable fun n:ℕ=> 2^ b* r^ n:=(summable_geometric_of_lt_one r0.le r1).mul_left _
 refine ⟨(∑' n:ℕ,2^ b* r^ n).toNNReal,fun g D h=> ?_⟩
 have hcov:{w:Pl | 1/2≤ ‖w‖}⊆ ⋃ n:ℕ,{w | (2:ℝ)^ n/ 2≤ ‖w‖∧ ‖w‖≤ 2^ n}:=by
  intro w hw
  simp only [dg] at hw
  by_cases h1:‖w‖≤ 1
  ·exact mem_iUnion.2 ⟨0,by simpa using hw,by simpa using h1⟩
  push Not at h1
  obtain ⟨n,h2,h3⟩:=exists_nat_pow_near h1.le (by norm_num:(1:ℝ)< 2)
  exact mem_iUnion.2 ⟨n+ 1,by rw [pow_succ];linarith,h3.le⟩
 calc
  _≤ ∫⁻ w in ⋃ n:ℕ,{w:Pl | (2:ℝ)^ n/ 2≤ ‖w‖∧ ‖w‖≤ 2^ n},g w* aa (‖w‖^ (-b)):=bi hcov
  _≤ ∑' n:ℕ,∫⁻ w in {w:Pl | (2:ℝ)^ n/ 2≤ ‖w‖∧ ‖w‖≤ 2^ n},g w* aa (‖w‖^ (-b)):=lintegral_iUnion_le _ _
  _≤ ∑' n:ℕ,aa (2^ b* r^ n)* D:=by
    refine ENNReal.tsum_le_tsum fun n=> ?_
    have hm:MeasurableSet {w:Pl | (2:ℝ)^ n/ 2≤ ‖w‖∧ ‖w‖≤ 2^ n}:=
     (bq an measurable_norm).inter (bq measurable_norm an)
    have p0:(0:ℝ)< 2^ n/ 2:=by positivity
    calc
     _≤ ∫⁻ w in {w:Pl | (2:ℝ)^ n/ 2≤ ‖w‖∧ ‖w‖≤ 2^ n},g w* aa ((2^ n/ 2)^ (-b)):=by
       refine bb hm fun w hw=> ?_
       exact ax (af (rpow_le_rpow_of_nonpos p0 hw.1 (by linarith))) _
     _= (∫⁻ w in {w:Pl | (2:ℝ)^ n/ 2≤ ‖w‖∧ ‖w‖≤ 2^ n},g w)* aa ((2^ n/ 2)^ (-b)):=lintegral_mul_const' _ _ au
     _≤ (D* aa (((2:ℝ)^ n)^ a))* aa ((2^ n/ 2)^ (-b)):=by
       gcongr
       exact (bi fun w hw=> by simpa using hw.2).trans (h _ (one_le_pow₀ (by norm_num)))
     _= _:=by
       rw [aL,← ad (by positivity),bS]
       congr 2
       rw [div_rpow (by positivity) (by norm_num),hr,← aQ (2^ (a- b)) n,← aQ 2 n,← bk (by norm_num),
        ← bk (by norm_num),← bk (by norm_num),di (by norm_num:(0:ℝ)≤ 2) b,div_inv_eq_mul,← aL,← bM (by norm_num),bS]
       congr 2;ring
  _= _:=by
    rw [ENNReal.tsum_mul_right,← ENNReal.ofReal_tsum_of_nonneg (fun n=> by positivity) hsum];rfl
lemma A_c8 {f:ℝ→ ℝ→ ℝ} (hf:LL f):Continuous fun q:Pl × ℝ=> A f q.1 q.2:=
 hf.cont.comp ((cF.inner (nV_c.comp bt)).prodMk bt)
lemma A_nn {f:ℝ→ ℝ→ ℝ} (hf:LL f) (z:Pl) (t:ℝ):0≤ A f z t:=(hf.pos _ _).le
lemma M_nn {f:ℝ→ ℝ→ ℝ} (hf:LL f) (z:Pl):0≤ M f z:=de bI.le fun t _=> A_nn hf z t
lemma sh_le (g:Pl→ ℝ≥0∞) (k:Pl) {ρ R:ℝ} (h:ρ+ ‖k‖≤ R) :
  ∫⁻ x in ac 0 ρ,g (x+ k)≤ ∫⁻ x in ac 0 R,g x:=by
 calc
  _≤ ∫⁻ x,(ac 0 R).indicator g (x+ k):=by
    rw [← aM aA]
    refine ah fun x=> ?_
    by_cases hx:x∈ ac (0:Pl) ρ
    ·have:x+ k∈ ac (0:Pl) R:=by simp at hx ⊢;linarith [cQ x k]
     rw [ag hx,ag this]
    ·rw [ai hx];exact du
  _= _:=by rw [lintegral_add_right_eq_self,aM aA]
structure CC (c:ℝ→ ℝ→ ℝ) (Λ:ℝ):Prop where
 cont:Continuous fun q:ℝ × ℝ=> c q.1 q.2
 even:∀ p t,c (-p) (t+ π)= c p t
 rg:∀ p t,0≤ c p t∧ c p t≤ 1
 sup:∀ p t,8< |p| → c p t= 0
 c1:∀ x:Pl,ContDiff ℝ 1 fun t=> c (ap ℝ x (nV t)) t
 dt:∀ x:Pl,‖x‖≤ 10→ ∀ t,|deriv (fun t=> c (ap ℝ x (nV t)) t) t| ≤ Λ
 lip:∀ (x y:Pl) t,|c (ap ℝ x (nV t)) t- c (ap ℝ y (nV t)) t| ≤ Λ* ‖x- y‖
lemma cx_c {f c:ℝ→ ℝ→ ℝ} (hf:LL f) {Λ:ℝ} (hc:CC c Λ):Continuous fun q:Pl × ℝ=> c (ap ℝ q.1 (nV q.2)) q.2* A f q.1 q.2:=
 (hc.cont.comp ((cF.inner (nV_c.comp bt)).prodMk bt)).mul (A_c8 hf)
lemma Mc_c {f c:ℝ→ ℝ→ ℝ} (hf:LL f) {Λ:ℝ} (hc:CC c Λ):Continuous (Mc f c):=
 aD (f:=fun x t=> c (ap ℝ x (nV t)) t* A f x t) (cx_c hf hc) 0 π
lemma Mc_l {f c:ℝ→ ℝ→ ℝ} (hf:LL f) {Λ:ℝ} (hc:CC c Λ) (x:Pl) :
  ‖Mc f c x‖ₑ= ∫⁻ t in Ico 0 π,aa (c (ap ℝ x (nV t)) t* A f x t):=by
 have h0:∀ t,0≤ c (ap ℝ x (nV t)) t* A f x t:=fun t=> aV (hc.rg _ _).1 (A_nn hf x t)
 have h1:0≤ Mc f c x:=de bI.le fun t _=> h0 t
 have h2:cK (fun t=> c (ap ℝ x (nV t)) t* A f x t) (Ico 0 π):=(((hc.c1 x).continuous.mul (LL.Ac hf x)).integrableOn_Icc (a:=0) (b:=π)).mono_set Ico_subset_Icc_self
 rw [← cl,aY h1,Mc,aS bI.le,← integral_Ico_eq_integral_Ioc,
  aH h2 (aX _ h0)]
lemma Mc_le {f c:ℝ→ ℝ→ ℝ} (hf:LL f) {Λ:ℝ} (hc:CC c Λ) (x:Pl):‖Mc f c x‖ₑ≤ aa (M f x):=by
 rw [Mc_l hf hc,M_l hf]
 exact ah fun t=> af (bv (A_nn hf x t) (hc.rg _ _).2)
lemma Mc_gr:∃ C:ℝ≥0,∀ f,LL1 f→ Norm1 f→ ∀ c Λ,CC c Λ→ ∀ R:ℝ,1≤ R →
  ∫⁻ w in ac 0 R,‖Mc f c w‖ₑ≤ C* aa R:=by
 obtain ⟨C,hC⟩:=wp4_N
 refine ⟨2* (C* (8+ 8^ (2/3:ℝ))).toNNReal,fun f hf hn c Λ hc R hR=> ?_⟩
 have hf0:=hf.toLL
 let u:Pl→ ℝ≥0∞:=(ac 0 R).indicator 1
 let w:ℝ × ℝ→ ℝ≥0∞:={l | |l.1| ≤ 8}.indicator 1
 have mu':Measurable u:=bZ.indicator aA
 have mS:MeasurableSet {l:ℝ × ℝ | |l.1| ≤ 8}:=bq bh.abs an
 have mw:Measurable w:=bZ.indicator mS
 have e1:∫⁻ x in ac 0 R,‖Mc f c x‖ₑ≤ ∫⁻ z,∫⁻ t in Ico 0 π,u z* w (ap ℝ z (nV t),t)* aa (A f z t):=by
  rw [← aM aA]
  refine ah fun x=> ?_
  by_cases hx:x∈ ac (0:Pl) R
  ·rw [ag hx,Mc_l hf0 hc]
   refine ah fun t=> ?_
   simp only [u,ag hx,Pi.one_apply,dh]
   by_cases h8:|ap ℝ x (nV t)| ≤ 8
   ·simp only [w,ag (show ((ap ℝ x (nV t),t):ℝ × ℝ)∈ {l:ℝ × ℝ | |l.1| ≤ 8} from h8),Pi.one_apply,dh]
    exact af (bv (A_nn hf0 x t) (hc.rg _ _).2)
   ·rw [hc.sup _ _ (not_le.1 h8)];simp
  ·rw [ai hx];exact du
 have e2:∀ l:ℝ × ℝ,∫⁻ s:ℝ,u (l.1• nV l.2+ s• eV l.2)≤ aa (2* R):=by
  intro l
  calc
   _≤ ∫⁻ s:ℝ,(Icc (-R) R).indicator 1 s:=by
     refine ah fun s=> ?_
     by_cases h:l.1• nV l.2+ s• eV l.2∈ ac (0:Pl) R
     ·have h1:|s| ≤ R:=by
       rw [az] at h
       refine bD ?_ h
       have hn1:‖eV l.2‖= 1:=by rw [← sq_eq_sq₀ (aJ _) c6,EuclideanSpace.norm_sq_eq];simp [eV]
       have h0:ap ℝ (l.1• nV l.2+ s• eV l.2) (eV l.2)= s:=by
        simp [eV,nV,PiLp.inner_apply];linear_combination s* bH l.2
       have:=bC (l.1• nV l.2+ s• eV l.2) (eV l.2)
       rwa [h0,hn1,bW] at this
      have h2:s∈ Icc (-R) R:=b9.1 h1
      rw [ag h2];exact indicator_le_self' (fun _ _=> du) _
     ·simp only [u,ai h];exact du
   _= _:=by rw [bw b8,Real.volume_Icc];congr 1;ring
 refine e1.trans ?_
 rw [wp3_chord hf0 u mu' w mw]
 calc
  _≤ ∫⁻ l,w l* aa (2* R) ∂(mu f):=ah fun l=> ax (e2 l) _
  _= mu f {l | |l.1| ≤ 8}* aa (2* R):=by
    rw [bl _ mw,bw mS]
  _≤ aa (C* (8+ 8^ (2/3:ℝ)))* aa (2* R):=by
    gcongr;have:=hC f hf hn 0 8 (by simp) (by norm_num) (by norm_num);simpa using this
  _= _:=by rw [ad dk];push_cast;rw [aa,cW];ring
def Kh (k w:Pl):ℝ:=1/(2*π*‖w+ k‖)- 1/(2*π*‖w‖)
def ph (w:Pl):ℝ:=max 0 (min 1 (2- ‖w‖))
lemma ph_nn (w:Pl):0≤ ph w:=bp _ _
lemma ph_le (w:Pl):ph w≤ 1:=max_le c6 (min_le_left _ _)
lemma ph_one {w:Pl} (h:‖w‖≤ 1):ph w= 1:=by
 unfold ph;rw [min_eq_left (by linarith),max_eq_right c6]
lemma ph_zero {w:Pl} (h:2≤ ‖w‖):ph w= 0:=by
 unfold ph;rw [max_eq_left];exact (min_le_right _ _).trans (by linarith)
lemma ph_cont:Continuous ph:=by unfold ph;fun_prop
lemma ph_lip (w k:Pl):|ph (w+ k)- ph w| ≤ ‖k‖:=by
 unfold ph
 have h1:|‖w+ k‖- ‖w‖| ≤ ‖k‖:=by simpa using abs_norm_sub_norm_le (w+ k) w
 refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
 refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) ?_)
 rw [show 2- ‖w+ k‖- (2- ‖w‖)= -(‖w+ k‖- ‖w‖) by ring,dC];exact h1
lemma Kh_meas (k:Pl):Measurable (Kh k):=by unfold Kh;fun_prop
lemma Kh_le (k w:Pl) (h0:w≠ 0) (h1:w+ k≠ 0):|Kh k w| ≤ ‖k‖* (‖w‖⁻¹* ‖w+ k‖⁻¹):=by
 have a:=aW.2 h0;have b:=aW.2 h1
 have h3:|‖w‖- ‖w+ k‖| ≤ ‖k‖:=by rw [abs_sub_comm];simpa using abs_norm_sub_norm_le (w+ k) w
 have e:Kh k w= (‖w‖- ‖w+ k‖)* (‖w‖⁻¹* ‖w+ k‖⁻¹)* (1/(2*π)):=by unfold Kh;field_simp
 rw [e,bc,bc,aI (show 0< ‖w‖⁻¹* ‖w+ k‖⁻¹ by positivity),aI (show 0< 1/(2*π) by positivity)]
 have h4:1/(2*π)≤ 1:=by rw [div_le_one (by positivity)];linarith [pi_gt_three]
 calc
  _≤ ‖k‖* (‖w‖⁻¹* ‖w+ k‖⁻¹)* 1:=by gcongr
  _= _:=bW _
lemma two_sing {g x y:ℝ} (hg:g≤ 1) (hx:0< x) (hy:0< y) :
  x^ (g- 1)* y⁻¹≤ x^ (g- 2)+ y^ (g- 2):=by
 have k1:∀ z:ℝ,0< z→ z^ (g- 2)= z^ (g- 1)* z⁻¹:=fun z hz=> by
  rw [← rpow_neg_one,← bM hz];congr 1;ring
 rcases le_total x y with h | h
 ·have:x^ (g- 1)* y⁻¹≤ x^ (g- 2):=by rw [k1 x hx];gcongr
  linarith [cN hy.le (g- 2)]
 ·have:x^ (g- 1)* y⁻¹≤ y^ (g- 2):=by
   rw [k1 y hy];gcongr ?_* _
   exact rpow_le_rpow_of_nonpos hy h (by linarith)
  linarith [cN hx.le (g- 2)]
lemma ne_aw (c:Pl):∀ᵐ w:Pl,w≠ c:=by
 rw [ae_iff];simp
lemma rad_int {g:ℝ} (hg:0< g) (R:ℝ):∫⁻ w in ac (0:Pl) R,aa (‖w‖^ (g- 2))< ⊤:=by
 have h:cK (fun w:Pl=> ‖w‖^ (g- 2)) (Metric.ball 0 (R+ 1)):=by
  refine integrableOn_ball_of_norm_le_rpow (C:=1) (α:=2- g) (by simp) (by simp;linarith) (aX _ fun w=> ?_)
   (by fun_prop:Measurable fun w:Pl=> ‖w‖^ (g- 2)).aestronglyMeasurable
  rw [dh,neg_sub,aY (by positivity)]
 have:=(h.mono_set (Metric.closedBall_subset_ball (lt_add_one R))).2
 unfold HasFiniteIntegral at this
 refine lt_of_le_of_lt (ah fun w=> ?_) this
 rw [← cl];exact af (ch _)
lemma ker_mass {g:ℝ} (hg:0< g) (hg1:g≤ 1):∃ C:ℝ≥0,∀ k:Pl,‖k‖≤ 1/8 →
  ∫⁻ w,‖ph w* Kh k w‖ₑ* aa (‖w‖^ g)≤ C* ‖k‖ₑ:=by
 set I:=∫⁻ w in ac (0:Pl) 3,aa (‖w‖^ (g- 2)) with hI
 have hIt:I < ⊤:=rad_int hg 3
 refine ⟨(2* I).toNNReal,fun k hk=> ?_⟩
 rw [aZ (by finiteness)]
 let F:Pl→ ℝ≥0∞:=(ac (0:Pl) 3).indicator fun w=> aa (‖w‖^ (g- 2))
 have hF:Measurable F:=Measurable.indicator (by fun_prop) aA
 have hs:∫⁻ w,F (w+ k)= I:=by rw [lintegral_add_right_eq_self F k,aM aA]
 have h0:∫⁻ w,F w= I:=by rw [aM aA]
 calc
  _≤ ∫⁻ w,‖k‖ₑ* (F w+ F (w+ k)):=by
    refine lintegral_mono_ae ?_
    filter_upwards [ne_aw 0,ne_aw (-k)] with w h1 h2
    have h2:w+ k≠ 0:=fun h=> h2 (eq_neg_of_add_eq_zero_left h)
    by_cases h3:2≤ ‖w‖
    ·simp [ph_zero h3]
    push Not at h3
    have m1:w∈ ac (0:Pl) 3:=by simp;linarith
    have m2:w+ k∈ ac (0:Pl) 3:=by simp;linarith [cQ w k]
    simp only [F,ag m1,ag m2]
    have a:=aW.2 h1;have b:=aW.2 h2
    rw [← cl,← cl,← ad (aJ _),← aR (by positivity) (by positivity),← ad (aJ _)]
    apply af
    rw [aP,bc,bm (ph_nn w)]
    calc
     ph w* |Kh k w| * ‖w‖^ g≤ 1* (‖k‖* (‖w‖⁻¹* ‖w+ k‖⁻¹))* ‖w‖^ g:=by gcongr;exacts [ph_le w,Kh_le k w h1 h2]
     _= ‖k‖* (‖w‖^ (g- 1)* ‖w+ k‖⁻¹):=by rw [rpow_sub_one a.ne'];field_simp
     _≤ _:=by gcongr;exact two_sing hg1 a b
  _= _:=by
    rw [ay _ (by fun_prop),aK hF,hs,h0];ring
lemma G_int:aN ((ac (0:Pl) 3).indicator fun w=> 1/(2*π*‖w‖)):=by
 rw [integrable_indicator_iff aA]
 refine ⟨(by fun_prop:Measurable fun w:Pl=> 1/(2*π*‖w‖)).aestronglyMeasurable,?_⟩
 refine lt_of_le_of_lt (ah fun w=> ?_) (rad_int one_pos 3)
 rw [← cl];apply af
 rw [aY (by positivity),show (1:ℝ)- 2= -1 by norm_num,rpow_neg_one]
 change 1/(2*π*‖w‖)≤ _;rw [one_div,mul_inv]
 refine bv (by positivity) (inv_le_one_of_one_le₀ (by linarith [pi_gt_three]))
lemma phG_int (k:Pl) (hk:‖k‖≤ 1/8):aN fun w=> ph (w- k)* (1/(2*π*‖w‖)):=by
 refine G_int.mono' (by have:=ph_cont.measurable;fun_prop) (aX _ fun w=> ?_)
 rw [aY (aV (ph_nn _) (by positivity))]
 by_cases h:w∈ ac (0:Pl) 3
 ·rw [ag h];exact bv (by positivity) (ph_le _)
 ·rw [ai h,ph_zero,zero_mul]
  simp only [Metric.mem_closedBall,dist_zero_right,not_le] at h
  linarith [norm_sub_norm_le w k]
lemma Kh_split (k:Pl):(fun w=> ph w* Kh k w) =
  fun w=> (fun w=> ph (w- k)* (1/(2*π*‖w‖))) (w+ k)- ph (w- 0)* (1/(2*π*‖w‖)):=by
 ext w;simp only [Kh,dm,sub_zero];ring
lemma Kh_int (k:Pl) (hk:‖k‖≤ 1/8):aN fun w=> ph w* Kh k w:=by
 rw [Kh_split];exact ((phG_int k hk).comp_add_right k).sub (phG_int 0 (by simp))
lemma ker_tot:∃ C:ℝ≥0,∀ k:Pl,‖k‖≤ 1/8→ ‖∫ w,ph w* Kh k w‖ₑ≤ C* ‖k‖ₑ:=by
 set J:=(ac (0:Pl) 3).indicator (fun w=> 1/(2*π*‖w‖)) with hJ
 have J0:∀ w,0≤ J w:=fun w=> indicator_nonneg (fun w _=> by positivity) w
 refine ⟨(∫ w,J w).toNNReal,fun k hk=> ?_⟩
 rw [Kh_split,cI ((phG_int k hk).comp_add_right k) (phG_int 0 (by simp)),
  integral_add_right_eq_self (fun w=> ph (w- k)* (1/(2*π*‖w‖))) k,← cI (phG_int k hk) (phG_int 0 (by simp)),
  ← cl,← cl]
 change _≤ aa _* _
 rw [← ad (integral_nonneg J0)]
 apply af
 rw [← integral_mul_const]
 refine norm_integral_le_of_norm_le (G_int.mul_const _) (aX _ fun w=> ?_)
 rw [← sub_mul,norm_mul,aY (show 0≤ 1/(2*π*‖w‖) by positivity),bS,sub_zero,aP]
 by_cases h:w∈ ac (0:Pl) 3
 ·rw [hJ,ag h];gcongr
  simpa [abs_sub_comm] using ph_lip (w- k) k
 ·simp only [Metric.mem_closedBall,dist_zero_right,not_le] at h
  rw [ph_zero (by linarith [norm_sub_norm_le w k]),ph_zero (by linarith)]
  simp only [sub_self,abs_zero,mul_zero];exact aV (J0 w) (aJ _)
lemma JT {α β:Type*} [MeasurableSpace α] [MeasurableSpace β] (l:dr α) [SFinite l] (σ:dr β) [SFinite σ] {k:β→ ℝ≥0∞} {X:α→ β→ ℝ≥0∞}
  (hk:Measurable k) (hX:Measurable (bF X)) {r:ℝ} (hr:1< r) :
  ∫⁻ q,(∫⁻ s,k s* X q s ∂σ)^ r ∂l≤ (∫⁻ s,k s ∂σ)^ (r- 1)* ∫⁻ s,k s* ∫⁻ q,X q s^ r ∂l ∂σ:=by
 have mj:Measurable (bF fun q s=> k s* X q s^ r):=(hk.comp ba).mul (hX.pow_const r)
 have m1:Measurable fun q=> ∫⁻ s,k s* X q s^ r ∂σ:=cU mj
 refine (ah fun q=> KJ σ (u:=X q) hk.aemeasurable (hX.comp measurable_prodMk_left).aemeasurable hr).trans (bz ?_)
 rw [ay _ m1,bA mj.aemeasurable]
 congr 1;exact aB fun s=> ay _ ((hX.comp measurable_prodMk_right).pow_const r)
lemma adq {α:Type*} [MeasurableSpace α] {μ:dr α} {q:ℝ} (hq:1≤ q) {a b:α→ ℝ≥0∞} (hb:Measurable b) {A B:ℝ≥0∞} (h1:∫⁻ x,a x^ q ∂μ≤ A) (h2:∫⁻ x,b x^ q ∂μ≤ B) :
  ∫⁻ x,(a x+ b x)^ q ∂μ≤ 2^ (q- 1)* (A+ B):=by
 refine (ah fun x=> dA _ _ hq).trans ?_
 rw [aq _ _ (by finiteness),lintegral_add_right _ (by fun_prop)];gcongr
lemma Yng {q b:ℝ} (hq:1< q) (hb:0< b) (hbq:b≤ q):∃ C:ℝ≥0,∀ (v:Pl→ ℝ) (B:Set Pl) (D:ℝ≥0∞) (k:Pl),
  Measurable v→ ‖k‖≤ 1/8→ (∀ w:Pl,‖w‖≤ 2→ ∫⁻ x in B,‖v (x- w)- v x‖ₑ^ q≤ D* aa (‖w‖^ b)) →
  ∫⁻ x in B,‖v x‖ₑ^ q≤ D→ (∀ x,aN fun w=> ph w* Kh k w* v (x- w)) →
  ∫⁻ x in B,‖∫ w,ph w* Kh k w* v (x- w)‖ₑ^ q≤ C* (D* ‖k‖ₑ^ q):=by
 have hq0:0< q:=by linarith
 obtain ⟨C1,h1⟩:=ker_mass (g:=b/q) (by positivity) ((div_le_one hq0).2 hbq)
 obtain ⟨C2,h2⟩:=ker_tot
 refine ⟨2^ (q- 1)* (C1^ q+ C2^ q),fun v B D k hv hk hD hD0 hi=> ?_⟩
 have mph:=ph_cont.measurable
 have mK:=Kh_meas k
 let a:Pl→ ℝ≥0∞:=fun w=> ‖ph w* Kh k w‖ₑ* aa (‖w‖^ (b/q))
 let U:Pl→ Pl→ ℝ≥0∞:=fun x w=> ‖v (x- w)- v x‖ₑ* aa (‖w‖^ (-(b/q)))
 have ma:Measurable a:=by fun_prop
 have mU:Measurable (bF U):=by unfold U;simp only [Function.uncurry_def];fun_prop
 have one:∀ (w:Pl) (e:ℝ),w≠ 0→ aa (‖w‖^ e)* aa (‖w‖^ (-e))= 1:=fun w e hw=> by
  rw [← ad (by positivity),← bM (aW.2 hw)];simp
 have p1:∀ x,‖∫ w,ph w* Kh k w* v (x- w)‖ₑ≤ (∫⁻ w,a w* U x w)+ ‖v x‖ₑ* (C2* ‖k‖ₑ):=by
  intro x
  have i:=(Kh_int k hk).mul_const (v x)
  have e:∫ w,ph w* Kh k w* v (x- w)= (∫ w,ph w* Kh k w* (v (x- w)- v x))+ v x* ∫ w,ph w* Kh k w:=by
   simp_rw [mul_sub];rw [cI (hi x) i,integral_mul_const];ring
  rw [e]
  refine (enorm_add_le _ _).trans (bu ((enorm_integral_le_lintegral_enorm _).trans (lintegral_mono_ae ?_)) ?_)
  ·filter_upwards [ne_aw 0] with w hw
   rw [enorm_mul,← bW (_* _),← one w (b/q) hw];simp only [a,U];exact bz (by ring)
  ·rw [enorm_mul];gcongr;exact h2 k hk
 have p2:∫⁻ x in B,(∫⁻ w,a w* U x w)^ q≤ (C1* ‖k‖ₑ)^ q* D:=by
  refine (JT _ aE ma mU hq).trans ?_
  calc
   _≤ (∫⁻ w,a w)^ (q- 1)* ∫⁻ w,a w* D:=by
     refine ax (lintegral_mono_ae ?_) _
     filter_upwards [ne_aw 0] with w hw
     by_cases h:2≤ ‖w‖
     ·simp [a,ph_zero h]
     have n:aa (‖w‖^ (-(b/q)))^ q= aa (‖w‖^ (-b)):=by
      rw [ao (by positivity) hq0.le,← bk (aJ w)];congr 2;field_simp
     simp only [U,ak _ _ hq0.le,n]
     rw [lintegral_mul_const' _ _ au]
     refine ax ((mul_le_mul_left (hD w (not_le.1 h).le) _).trans ?_) _
     rw [aL,one w b hw,bW]
   _= (∫⁻ w,a w)^ q* D:=by
     rw [bl _ ma,← aL];congr 1
     nth_rw 2 [← ENNReal.rpow_one (∫⁻ w,a w)]
     rw [← ci _ _ (by linarith) c6,sub_add_cancel]
   _≤ _:=by gcongr;exact h1 k hk
 refine (ah fun x=> a8 (p1 x) hq0.le).trans ((adq hq.le (by fun_prop) p2 (B:=D* (C2* ‖k‖ₑ)^ q) ?_).trans (bz ?_))
 ·simp_rw [ak _ _ hq0.le];rw [bl _ (by fun_prop)];gcongr
 ·push_cast [da _ (show 0≤ q- 1 by linarith),da _ hq0.le]
  rw [ak _ _ hq0.le,ak _ _ hq0.le];ring
lemma sd_alg {A B A' B' H J:ℝ} (hA:0< A) (hB:0< B) (hA':0< A') (hB':0< B')
  (hn:|(B'^2- A'^2)- (B^2- A^2)| ≤ 2*J*H) (h1:|A'- A| ≤ J) (h2:|B'- B| ≤ J) (h3:|A- B| ≤ H) :
  |(1/B'- 1/A')- (1/B- 1/A)| ≤ J*H*(4*A'⁻¹*A'⁻¹*B'⁻¹+ A'⁻¹*B⁻¹*B'⁻¹+ A⁻¹*A'⁻¹*B⁻¹):=by
 have hH:0≤ H:=(al _).trans h3
 have hJ:0≤ J:=(al _).trans h1
 have e1:(A'- B')- (A- B)= -((B'^2- A'^2)- (B^2- A^2))* (A'+ B')⁻¹+ (B- A)* ((A'- A)+ (B'- B))* (A'+ B')⁻¹:=by
  field_simp;ring
 have b1:|(A'- B')- (A- B)| ≤ 4*J*H* (A'+ B')⁻¹:=by
  rw [e1];refine (abs_add_le _ _).trans ?_
  rw [bc,bc,bc,dC,aI (by positivity:0< (A'+ B')⁻¹),abs_sub_comm B A]
  have:|A'- A+ (B'- B)| ≤ J+ J:=(abs_add_le _ _).trans (bu h1 h2)
  calc
   _≤ 2*J*H* (A'+ B')⁻¹+ H* (J+ J)* (A'+ B')⁻¹:=by gcongr
   _= _:=by ring
 have b2:(A'+ B')⁻¹≤ A'⁻¹:=by gcongr;linarith
 have b3:|A* B- A'* B'| ≤ J* (A+ B'):=by
  rw [show A*B- A'*B'= -(A*(B'- B))- (A'- A)*B' by ring]
  refine (abs_sub _ _).trans ?_
  rw [dC,bc,bc,aI hA,aI hB'];nlinarith
 have e2:(1/B'- 1/A')- (1/B- 1/A)= ((A'- B')- (A- B))* (A'⁻¹*B'⁻¹)+ (A- B)* (A*B- A'*B')* (A⁻¹*A'⁻¹*B⁻¹*B'⁻¹):=by
  field_simp;ring
 rw [e2];refine (abs_add_le _ _).trans ?_
 rw [bc _ (A'⁻¹*B'⁻¹),bc _ (A⁻¹*A'⁻¹*B⁻¹*B'⁻¹),bc (A- B),aI (by positivity:0< A'⁻¹*B'⁻¹),aI (by positivity:0< A⁻¹*A'⁻¹*B⁻¹*B'⁻¹)]
 calc
  _≤ 4*J*H* A'⁻¹* (A'⁻¹*B'⁻¹)+ H* (J* (A+ B'))* (A⁻¹*A'⁻¹*B⁻¹*B'⁻¹):=by
    gcongr;exact b1.trans (by gcongr)
  _= _:=by field_simp;ring
def Kf (k w:Pl):ℝ:=(1- ph w)* Kh k w
lemma Kh_far {k w:Pl} (hk:‖k‖≤ 1/8) (hw:1/2≤ ‖w‖):|Kh k w| ≤ 2* ‖k‖* ‖w‖^ (-2:ℝ):=by
 have h1:‖w‖/ 2≤ ‖w+ k‖:=by have:=norm_sub_le (w+ k) k;rw [dm] at this;linarith
 have a:0< ‖w‖:=by linarith
 have b:0< ‖w+ k‖:=by linarith
 refine (Kh_le k w (aW.1 a) (aW.1 b)).trans ?_
 have:‖w+ k‖⁻¹≤ 2* ‖w‖⁻¹:=by rw [show 2* ‖w‖⁻¹= (‖w‖/2)⁻¹ by field_simp];gcongr
 calc
  _≤ ‖k‖* (‖w‖⁻¹* (2* ‖w‖⁻¹)):=by gcongr
  _= _:=by rw [di a.le,rpow_two];field_simp
lemma Kf_le {k:Pl} (hk:‖k‖≤ 1/8) (w:Pl):|Kf k w| ≤ {w:Pl | 1/2≤ ‖w‖}.indicator (fun w=> 2* ‖k‖* ‖w‖^ (-2:ℝ)) w:=by
 by_cases h:1/2≤ ‖w‖
 ·rw [ag (by exact h),Kf,bc,bm (by linarith [ph_le w])]
  exact (bv (al _) (by linarith [ph_nn w])).trans (Kh_far hk h)
 ·rw [ai (by exact h),Kf,ph_one (by push Not at h;linarith)];simp
lemma Kf_diff {k j:Pl} (hk:‖k‖≤ 1/8) (hj:‖j‖≤ 1/2) (w:Pl) :
  |Kf k (w+ j)- Kf k w| ≤ {w:Pl | 1/2≤ ‖w‖}.indicator (fun w=> 130* (‖k‖* ‖j‖)* ‖w‖^ (-2:ℝ)) w:=by
 by_cases h:1/2≤ ‖w‖
 swap
 ·push Not at h
  have h1:‖w+ j‖≤ 1:=by linarith [cQ w j]
  rw [ai (by simpa using h),Kf,Kf,ph_one h1,ph_one (by linarith)];simp
 rw [ag (by exact h)]
 have a:0< ‖w‖:=by linarith
 have e:Kf k (w+ j)- Kf k w= (1- ph (w+ j))* (Kh k (w+ j)- Kh k w)- (ph (w+ j)- ph w)* Kh k w:=by unfold Kf;ring
 have t2:|(ph (w+ j)- ph w)* Kh k w| ≤ ‖j‖* (2* ‖k‖* ‖w‖^ (-2:ℝ)):=by
  rw [bc];gcongr;exacts [ph_lip w j,Kh_far hk h]
 have t1:|(1- ph (w+ j))* (Kh k (w+ j)- Kh k w)| ≤ 128* (‖k‖* ‖j‖)* ‖w‖^ (-2:ℝ):=by
  by_cases h1:‖w+ j‖≤ 1
  ·rw [ph_one h1];simp;positivity
  push Not at h1
  rw [bc,bm (by linarith [ph_le (w+ j)])]
  refine (bv (al _) (by linarith [ph_nn (w+ j)])).trans ?_
  have n1:‖w‖≤ ‖w+ j‖+ ‖j‖:=by have:=norm_sub_le (w+ j) j;rwa [dm] at this
  have n2:‖w‖≤ ‖w+ k‖+ ‖k‖:=by have:=norm_sub_le (w+ k) k;rwa [dm] at this
  have n3:‖w+ j‖≤ ‖w+ j+ k‖+ ‖k‖:=by have:=norm_sub_le (w+ j+ k) k;rwa [dm] at this
  have lA':‖w‖/2≤ ‖w+ j‖:=by linarith
  have lB:‖w‖/2≤ ‖w+ k‖:=by linarith
  have lB':‖w‖/3≤ ‖w+ j+ k‖:=by linarith
  have hB:0< ‖w+ k‖:=by linarith
  have hA':0< ‖w+ j‖:=by linarith
  have hB':0< ‖w+ j+ k‖:=by linarith
  have q:∀ x y:Pl,‖x+ y‖^2- ‖x‖^2= 2* ap ℝ x y+ ‖y‖^2:=fun x y=> by rw [norm_add_sq_real];ring
  have key:=sd_alg (H:=‖k‖) (J:=‖j‖) a hB hA' hB' (by
    rw [q,q,inner_add_left];ring_nf
    rw [bc,abs_two];have:=bC j k;nlinarith)
   (by simpa using abs_norm_sub_norm_le (w+ j) w)
   (by have:=abs_norm_sub_norm_le (w+ j+ k) (w+ k);rwa [show w+ j+ k- (w+ k)= j by abel] at this)
   (by rw [abs_sub_comm];simpa using abs_norm_sub_norm_le (w+ k) w)
  have i1:‖w+ j‖⁻¹≤ 2* ‖w‖⁻¹:=by rw [show 2* ‖w‖⁻¹= (‖w‖/2)⁻¹ by field_simp];gcongr
  have i2:‖w+ k‖⁻¹≤ 2* ‖w‖⁻¹:=by rw [show 2* ‖w‖⁻¹= (‖w‖/2)⁻¹ by field_simp];gcongr
  have i3:‖w+ j+ k‖⁻¹≤ 3* ‖w‖⁻¹:=by rw [show 3* ‖w‖⁻¹= (‖w‖/3)⁻¹ by field_simp];gcongr
  have i4:‖w‖⁻¹≤ 2:=by rw [inv_le_comm₀ a (by norm_num)];linarith
  have e3:Kh k (w+ j)- Kh k w= ((1/‖w+ j+ k‖- 1/‖w+ j‖)- (1/‖w+ k‖- 1/‖w‖))* (1/(2*π)):=by unfold Kh;field_simp
  rw [e3,bc,aI (show 0< 1/(2*π) by positivity)]
  have h4:1/(2*π)≤ 1:=by rw [div_le_one (by positivity)];linarith [pi_gt_three]
  refine (mul_le_of_le_one_right (al _) h4).trans (key.trans ?_)
  calc
   _≤ ‖j‖*‖k‖*(4*(2*‖w‖⁻¹)*(2*‖w‖⁻¹)*(3*‖w‖⁻¹)+ (2*‖w‖⁻¹)*(2*‖w‖⁻¹)*(3*‖w‖⁻¹)+ ‖w‖⁻¹*(2*‖w‖⁻¹)*(2*‖w‖⁻¹)):=by gcongr
   _= 64* (‖k‖*‖j‖)* (‖w‖⁻¹)^2* ‖w‖⁻¹:=by ring
   _≤ 64* (‖k‖*‖j‖)* (‖w‖⁻¹)^2* 2:=by gcongr
   _= _:=by rw [di a.le,rpow_two,inv_pow];ring
 rw [e];refine (abs_sub _ _).trans ((bu t1 t2).trans (bz ?_));ring
lemma far_core (ρ:ℝ) (hρ:0≤ ρ):∃ C:ℝ≥0,∀ (u:Pl→ ℝ) (D:ℝ≥0∞) (K:Pl→ ℝ) (c:ℝ) (x:Pl),‖x‖≤ ρ→ 0≤ c →
  (∀ R:ℝ,1≤ R→ ∫⁻ w in ac 0 R,‖u w‖ₑ≤ D* aa R) →
  (∀ w,|K w| ≤ {w:Pl | 1/2≤ ‖w‖}.indicator (fun w=> c* ‖w‖^ (-2:ℝ)) w) →
  ‖∫ w,K w* u (x- w)‖ₑ≤ C* D* aa c:=by
 obtain ⟨C,hC⟩:=tail_int (a:=1) (b:=2) (by norm_num) (by norm_num)
 refine ⟨C* (1+ ρ).toNNReal,fun u D K c x hx hc hu hK=> ?_⟩
 have g1:∀ R:ℝ,1≤ R→ ∫⁻ w in ac 0 R,‖u (x- w)‖ₑ≤ (D* aa (1+ ρ))* aa (R^ (1:ℝ)):=fun R hR=> by
  refine (bb aA fun w hw=> (?_:_≤ (ac 0 (R+ ρ)).indicator (fun w=> ‖u w‖ₑ) (x- w))).trans ((c4 _ _).trans ?_)
  ·rw [ag];simp at hw ⊢;linarith [norm_sub_le x w]
  rw [lintegral_sub_left_eq_self,aM aA,aL,← ad (by linarith),dy]
  refine (hu _ (by linarith)).trans ?_;gcongr;nlinarith
 have hm:MeasurableSet {w:Pl | 1/2≤ ‖w‖}:=bq an measurable_norm
 calc
  _≤ ∫⁻ w,‖K w* u (x- w)‖ₑ:=enorm_integral_le_lintegral_enorm _
  _≤ ∫⁻ w,{w:Pl | 1/2≤ ‖w‖}.indicator (fun w=> aa c* (‖u (x- w)‖ₑ* aa (‖w‖^ (-2:ℝ)))) w:=by
    refine ah fun w=> ?_
    have:=hK w
    by_cases h:1/2≤ ‖w‖
    ·rw [ag (by exact h)] at this ⊢
     rw [enorm_mul,bO,← ad hc,bS];gcongr
     rw [← cl];exact af this
    ·rw [ai (by exact h)] at this ⊢
     have:K w= 0:=abs_nonpos_iff.1 this
     simp [this]
  _= aa c* ∫⁻ w in {w:Pl | 1/2≤ ‖w‖},‖u (x- w)‖ₑ* aa (‖w‖^ (-2:ℝ)):=by
    rw [aM hm,aq _ _ au]
  _≤ aa c* (C* (D* aa (1+ ρ))):=by gcongr;exact hC _ _ g1
  _= _:=by push_cast;rw [show aa (1+ ρ)= ((1+ ρ).toNNReal:ℝ≥0∞) from rfl];ring
def Pq (k:Pl) (u:Pl→ ℝ) (x:Pl):ℝ:=∫ w,Kh k w* u (x- w)
lemma cut_int {k:Pl} {u:Pl→ ℝ} {x:Pl} (h:aN fun w=> Kh k w* u (x- w)) :
  aN (fun w=> ph w* Kh k w* u (x- w))∧ aN fun w=> Kf k w* u (x- w):=by
 have h1:aN fun w=> ph w* (Kh k w* u (x- w)):=h.bdd_mul (c:=1) ph_cont.aestronglyMeasurable
  (aX _ fun w=> by rw [aY (ph_nn w)];exact ph_le w)
 refine ⟨h1.congr (aX _ fun w=> by ring),(h.sub h1).congr (aX _ fun w=> ?_)⟩
 simp only [Pi.sub_apply,Kf];ring
lemma Pt_split {k:Pl} {u:Pl→ ℝ} {x:Pl} (h:aN fun w=> Kh k w* u (x- w)) :
  Pq k u x= (∫ w,ph w* Kh k w* u (x- w))+ ∫ w,Kf k w* u (x- w):=by
 rw [Pq,← integral_add (cut_int h).1 (cut_int h).2];congr 1;ext w;unfold Kf;ring
lemma Pt0 {q b:ℝ} (hq:1< q) (hb:0< b) (hbq:b≤ q) (ρ:ℝ) (hρ:0≤ ρ):∃ C:ℝ≥0,∀ (u v F K:Pl→ ℝ) (D D0:ℝ≥0∞) (k:Pl) (c:ℝ),
  Measurable v→ ‖k‖≤ 1/8→ 0≤ c→ (∀ x,aN fun w=> ph w* Kh k w* v (x- w)) →
  (∀ x,F x= (∫ w,ph w* Kh k w* v (x- w))+ ∫ w,K w* u (x- w)) →
  (∀ R:ℝ,1≤ R→ ∫⁻ w in ac 0 R,‖u w‖ₑ≤ D0* aa R) →
  (∀ w,|K w| ≤ {w:Pl | 1/2≤ ‖w‖}.indicator (fun w=> c* ‖w‖^ (-2:ℝ)) w) →
  (∀ w:Pl,‖w‖≤ 2→ ∫⁻ x in ac 0 ρ,‖v (x- w)- v x‖ₑ^ q≤ D* aa (‖w‖^ b)) →
  ∫⁻ x in ac 0 ρ,‖v x‖ₑ^ q≤ D →
  ∫⁻ x in ac 0 ρ,‖F x‖ₑ^ q≤ C* (D* ‖k‖ₑ^ q+ (D0* aa c)^ q):=by
 have hq0:0< q:=by linarith
 obtain ⟨C1,h1⟩:=Yng hq hb hbq
 obtain ⟨C2,h2⟩:=far_core ρ hρ
 set V:=aE (ac (0:Pl) ρ) with hV
 have hv:V≠ ⊤:=c5.ne
 refine ⟨(2^ (q- 1)* (C1+ C2^ q* V)).toNNReal,fun u v F K D D0 k c mv hk hc hi hF h0 hK hD hD0=> ?_⟩
 rw [aZ (by finiteness)]
 refine (bb aA fun x hx=> a8 ((hF x ▸ enorm_add_le _ _).trans (bu bJ (h2 u D0 K c x (by simpa using hx) hc h0 hK))) hq0.le).trans
  ((adq hq.le an (h1 v _ D k mv hk hD hD0 hi) (bB _ _).le).trans ?_)
 rw [aL (C2:ℝ≥0∞),ak _ _ hq0.le,← hV,mul_right_comm _ _ V,aL ((2:ℝ≥0∞)^ (q- 1)),add_mul]
 gcongr<;>simp
lemma Pt_dj {k j:Pl} {u:Pl→ ℝ} (hi:∀ x,aN fun w=> Kh k w* u (x- w)) (x:Pl) :
  (aN fun w=> ph w* Kh k w* (u (x- w+ j)- u (x- w))) ∧
  Pq k u (x+ j)- Pq k u x= (∫ w,ph w* Kh k w* (u (x- w+ j)- u (x- w)))+ ∫ w,(Kf k (w+ j)- Kf k w)* u (x- w):=by
 have a1:=cut_int (hi (x+ j));have a2:=cut_int (hi x)
 have es:∀ w,x+ j- w= x- w+ j:=fun w=> by abel
 have et:∀ w,x- (w+ j)+ j= x- w:=fun w=> by abel
 have a3:=a1.2.comp_add_right j
 rw [Pt_split (hi (x+ j)),Pt_split (hi x),← integral_add_right_eq_self (fun w=> Kf k w* u (x+ j- w)) j]
 simp only [es,et] at a1 a3 ⊢
 simp_rw [mul_sub,sub_mul]
 rw [cI a1.1 a2.1,cI a3 a2.2]
 exact ⟨a1.1.sub a2.1,by ring⟩
lemma adB {q:ℝ} (hq:1≤ q) {u:Pl→ ℝ≥0∞} (hu:Measurable u) {ρ R:ℝ} (k:Pl) (h:ρ+ ‖k‖≤ R) {A:ℝ≥0∞} (hA:∫⁻ x in ac 0 R,u x^ q≤ A) :
  ∫⁻ x in ac 0 ρ,(u x+ u (x+ k))^ q≤ 2^ (q- 1)* (A+ A):=
 adq hq (by fun_prop) ((bi (aG (by linarith [aJ k]))).trans hA) ((sh_le (fun x=> u x^ q) k h).trans hA)
lemma adD {q:ℝ} (hq:1≤ q) {u:Pl→ ℝ} (hu:Measurable u) {ρ R:ℝ} (k:Pl) (h:ρ+ ‖k‖≤ R) {A:ℝ≥0∞} (hA:∫⁻ x in ac 0 R,‖u x‖ₑ^ q≤ A) :
  ∫⁻ x in ac 0 ρ,‖u (x+ k)- u x‖ₑ^ q≤ 2^ (q- 1)* (A+ A):=
 (ah fun x=> a8 (enorm_sub_le.trans (add_comm _ _).le) (by linarith)).trans (adB hq hu.enorm k h hA)
lemma Mle (H:Hyp (53/10)) (ρ:ℝ) {e:ℝ} (e0:0≤ e) (e1:e≤ 53/10):∃ C:ℝ≥0,∀ f,LL1 f→ Norm1 f →
  ∫⁻ x in ac 0 ρ,aa (M f x)^ e≤ C:=by
 obtain ⟨C,hC⟩:=wp6_balls (p:=53/10) (by norm_num) (by norm_num) H (max 1 ρ) (bp _ _)
 have hv:aE (ac (0:Pl) ρ)≠ ⊤:=c5.ne
 refine ⟨(aE (ac (0:Pl) ρ)+ aa C).toNNReal,fun f hf hn=> ?_⟩
 rw [aZ (by finiteness)]
 have hc:Continuous fun z=> M f z^ (53/10:ℝ):=(M_c hf.toLL).rpow_const fun _=> Or.inr (by norm_num)
 have:=af (hC f hf hn)
 rw [aH (hc.continuousOn.integrableOn_compact (bf _ _)) (aX _ fun z=> cN (M_nn hf.toLL z) _)] at this
 calc
  _≤ ∫⁻ x in ac 0 ρ,(1+ aa (M f x^ (53/10:ℝ))):=by
    refine ah fun x=> ?_
    rw [← ao (M_nn hf.toLL x) (by norm_num)]
    rcases le_total (aa (M f x)) 1 with h | h
    ·exact (ENNReal.rpow_le_one h e0).trans dl
    ·exact (ENNReal.rpow_le_rpow_of_exponent_le h e1).trans df
  _≤ _:=by rw [aK an,bB,dh];exact bu bJ ((bi (aG (bn 1 ρ))).trans this)
lemma Mc_pt {f c:ℝ→ ℝ→ ℝ} (hf:LL1 f) {Λ:ℝ} (hc:CC c Λ) (h1:1≤ Λ) (x k:Pl) (hx:‖x‖≤ 10) :
  |Mc f c (x+ k)- Mc f c x| ≤ Λ* ‖k‖* M f (x+ k)+ 3* Λ* (√(del f k x/ (2+ del f k x))* (M f x+ M f (x+ k))):=by
 have hf0:=hf.toLL
 have hd:=(wp1_mass hf x k).1
 have hcx:∀ y:Pl,Continuous fun t=> c (ap ℝ y (nV t)) t:=fun y=> (hc.c1 y).continuous
 have e:Mc f c (x+ k)- Mc f c x= (∫ t in (0:ℝ)..π,(c (ap ℝ (x+ k) (nV t)) t- c (ap ℝ x (nV t)) t)* A f (x+ k) t)
   + ∫ t in (0:ℝ)..π,c (ap ℝ x (nV t)) t* (A f (x+ k) t- A f x t):=by
  have i1:∀ y z:Pl,IntervalIntegrable (fun t=> c (ap ℝ y (nV t)) t* A f z t) aE 0 π:=fun y z=> ((hcx y).mul (LL.Ac hf0 z)).intervalIntegrable _ _
  simp only [sub_mul,mul_sub]
  rw [c9 (i1 _ _) (i1 _ _),c9 (i1 _ _) (i1 _ _)];unfold Mc;ring
 have a1:|∫ t in (0:ℝ)..π,(c (ap ℝ (x+ k) (nV t)) t- c (ap ℝ x (nV t)) t)* A f (x+ k) t| ≤ Λ* ‖k‖* M f (x+ k):=by
  rw [M,← bg]
  have hi:IntervalIntegrable (fun t=> Λ* ‖k‖* A f (x+ k) t) aE 0 π:=(a7.mul (LL.Ac hf0 (x+ k))).intervalIntegrable _ _
  rw [← aP]
  refine dF bI.le (aX _ fun t _=> ?_) hi
  rw [norm_mul,aY (A_nn hf0 _ t)]
  exact aC (by simpa using hc.lip (x+ k) x t) (A_nn hf0 _ t)
 have a2:|∫ t in (0:ℝ)..π,c (ap ℝ x (nV t)) t* (A f (x+ k) t- A f x t)| ≤ 3* Λ* (√(del f k x/ (2+ del f k x))* (M f x+ M f (x+ k))):=by
  have m0:0≤ M f x+ M f (x+ k):=add_nonneg (M_nn hf0 _) (M_nn hf0 _)
  have hp:∀ t,(fun t=> c (ap ℝ x (nV t)) t) (t+ π)= (fun t=> c (ap ℝ x (nV t)) t) t:=fun t=> by
   have:ap ℝ x (nV (t+ π))= -ap ℝ x (nV t):=by rw [← inner_neg_right];congr 1;ext i;fin_cases i<;>simp [nV]
   simp only [this,hc.even]
  have h:=wp8_reg hf x k _ (hc.c1 x) hp (fun t=> by rw [bm (hc.rg _ _).1];exact (hc.rg _ _).2.trans h1) (hc.dt x hx)
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  have h2:0< 2+ del f k x:=by linarith
  rw [cO,cO √_,Real.sq_sqrt (by positivity),← mul_le_mul_iff_left₀ h2]
  refine h.trans ?_
  have:(3* Λ)^ 2* (del f k x/ (2+ del f k x)* (M f x+ M f (x+ k))^ 2)* (2+ del f k x)= 9* Λ^2* del f k x* (M f x+ M f (x+ k))^ 2:=by
   field_simp;ring
  rw [this];gcongr;norm_num
 rw [e];exact (abs_add_le _ _).trans (bu a1 a2)
lemma del_c8 {f:ℝ→ ℝ→ ℝ} (hf:LL f) (k:Pl):Continuous (del f k):=by
 have h1:Continuous fun q:Pl × ℝ=> P (A f (q.1+ k)) q.2:=by
  refine aD (f:=fun (q:Pl × ℝ) s=> |sin (q.2- s)| * A f (q.1+ k) s) ?_ 0 π
  exact (by fun_prop:Continuous fun q:(Pl × ℝ) × ℝ=> |sin (q.1.2- q.2)|).mul
   (hf.cont.comp (((by fun_prop:Continuous fun q:(Pl × ℝ) × ℝ=> q.1.1+ k).inner (nV_c.comp bt)).prodMk bt))
 exact (aD (f:=fun z t=> A f z t* P (A f (z+ k)) t) ((A_c8 hf).mul h1) 0 π).sub a7
lemma rpow_split {X A B:ℝ≥0∞} {θ:ℝ} (h0:0≤ θ) (h1:θ≤ 1) (hA:X≤ A) (hB:X≤ B):X≤ A^ (1- θ)* B^ θ:=by
 calc
  X= X^ (1- θ)* X^ θ:=by rw [← ci _ _ (by linarith) h0];simp
  _≤ _:=by gcongr
lemma Mc_lq (H:Hyp (53/10)) (ρ:ℝ):∃ C:ℝ≥0,∀ f,LL1 f→ Norm1 f→ ∀ c Λ,CC c Λ →
  ∫⁻ x in ac 0 ρ,‖Mc f c x‖ₑ^ (21/4:ℝ)≤ C:=by
 obtain ⟨C,hC⟩:=Mle H ρ (e:=21/4) (by norm_num) (by norm_num)
 exact ⟨C,fun f hf hn c Λ hc=> (ah fun x=> a8 (Mc_le hf.toLL hc x) (by norm_num)).trans (hC f hf hn)⟩
lemma grow {S C:ℝ} (hS:1≤ S) (hC:0< C) (r:ℝ):∃ i:ℕ,r≤ (S* 2^ i)^ (1- 2/(53/10):ℝ)/ C:=
 ((((tendsto_rpow_atTop (by norm_num)).comp ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num:(1:ℝ)< 2)).const_mul_atTop (by linarith))).atTop_div_const hC).eventually_ge_atTop r).exists
lemma ecc1 (H:Hyp (53/10)):∃ K:ℝ,∀ f,LL1 f→ Norm1 f→ ∀ (L:Pl ≃L[ℝ] Pl) (S:ℝ),1≤ S→ K≤ S →
  av (L:Pl →ₗ[ℝ] Pl)= S^ 2→ Norm1 (pull L f)→ ∀ x,‖L.symm x‖≤ ‖x‖:=by
 obtain ⟨C4,k4⟩:=wp6_ecc (p:=53/10) (by norm_num) (by norm_num) H
 have c0:0< |C4| + 1:=by positivity
 refine ⟨(|C4| + 1)^ (53/33:ℝ),fun f hf hn L S S1 hS hd hN x=> (k4 f hf hn L S S1 hd hN x).2.trans (bv (aJ _) ?_)⟩
 rw [show (2/(53/10)- 1:ℝ)= -(33/53) by norm_num,di (by linarith),← dK,div_le_one (by positivity)]
 calc
  C4≤ |C4| + 1:=by linarith [ch C4]
  _= ((|C4| + 1)^ (53/33:ℝ))^ (33/53:ℝ):=by rw [← bk c0.le];norm_num
  _≤ _:=rpow_le_rpow (by positivity) hS (by norm_num)
lemma H1loc (H':Stage (89/100)):∃ C:ℝ≥0,∀ f,LL1 f→ Norm1 f→ ∀ k:Pl,
  ∫⁻ x in ac 0 1,aa (del f k x/ (2+ del f k x))≤ C* aa (‖k‖^ (89/100:ℝ)):=by
 obtain ⟨C,hC⟩:=H'
 obtain ⟨D,hD⟩:=wp2_E2
 set v:=aE (ac (0:Pl) 1) with hv
 have v0:v≠ ⊤:=c5.ne
 let a:ℝ≥0∞:=aa (D/1^4)* (aa |C| + (v+ aa |C|))+ 8* v
 refine ⟨a.toNNReal,fun f hf hn k=> ?_⟩
 rw [aZ (by simp only [a];finiteness)]
 have hd:∀ x,0≤ del f k x:=fun x=> (wp1_mass hf x k).1
 rcases eq_or_ne k 0 with rfl | k0
 ·have:∀ x,del f 0 x= 0:=fun x=> by unfold del;rw [add_zero,hf.unit,sub_self]
  simp [this]
 have n0:=aW.2 k0
 rcases le_or_gt ‖k‖ (1/8) with k1 | k1
 ·set l:ℝ≥0∞:=aa (‖k‖^ (89/100:ℝ)) with hl
  have l0:l≠ 0:=(ENNReal.ofReal_pos.2 (by positivity)).ne'
  have lt:l≠ ⊤:=au
  have l1:l≤ 1:=ENNReal.ofReal_le_one.2 (rpow_le_one n0.le (by linarith) (by norm_num))
  have t2:∀ ρ≤ (3:ℝ),∫⁻ y in ac 0 ρ,TT f k y^ 2≤ aa |C| * l^ 2:=fun ρ hρ=> by
   refine (bi (aG hρ)).trans ((hC f hf hn k k0 k1).trans ?_)
   rw [hl,← bG (by positivity),← ad (al _),← aQ,← bk n0.le]
   refine af ?_
   rw [show (89/100:ℝ)* (2:ℕ)= 2* (89/100) by norm_num];exact aC (ch C) (by positivity)
  have t1:∫⁻ y in ac 0 1,TT f k y≤ (v+ aa |C|)* l:=by
   calc
    _≤ ∫⁻ y in ac 0 1,(l+ l⁻¹* TT f k y^ 2):=by
      refine ah fun y=> ?_
      rcases le_total (TT f k y) l with h | h
      ·exact h.trans dl
      ·refine bD ?_ df
       calc
        _= l⁻¹* (l* TT f k y):=by rw [← aL,ENNReal.inv_mul_cancel l0 lt,dh]
        _≤ _:=by rw [sq];exact ax (mul_le_mul_left h _) _
    _≤ l* v+ l⁻¹* (aa |C| * l^ 2):=by
      rw [aK an,bB,aq _ _ (ENNReal.inv_ne_top.2 l0)]
      exact bu bJ (ax (t2 1 (by norm_num)) _)
    _= l* v+ (l⁻¹* l)* (aa |C| * l):=by ring
    _= _:=by rw [ENNReal.inv_mul_cancel l0 lt];ring
  calc
   _≤ ∫⁻ x in ac 0 1,aa (del f k x):=ah fun x=> af (div_le_self (hd x) (by linarith [hd x]))
   _≤ _:=(hD 1 1 bJ one_pos bJ (by norm_num) f hf k k0 (by linarith)).2
   _≤ aa (D/1^4)* (aa |C| * l+ (v+ aa |C|)* l):=by
     refine ax (bu ((t2 _ (by norm_num)).trans (ax ?_ _)) t1) _
     rw [sq];exact mul_le_of_le_one_left' l1
   _= aa (D/1^4)* (aa |C| + (v+ aa |C|))* l:=by ring
   _≤ _:=mul_le_mul_left dl _
 ·have e:1≤ 8* aa (‖k‖^ (89/100:ℝ)):=by
   rw [← cW 8,← ad (by norm_num),← ENNReal.ofReal_one]
   refine af ?_
   have h1:(1/8:ℝ)^ (1:ℝ)≤ (1/8)^ (89/100:ℝ):=bX (by norm_num) (by norm_num) (by norm_num)
   have h2:=rpow_le_rpow (z:=89/100) (by norm_num) k1.le (by norm_num)
   rw [dy] at h1;linarith
  calc
   _≤ ∫⁻ x in ac (0:Pl) 1,1:=ah fun x=> ENNReal.ofReal_le_one.2 (div_le_one_of_le₀ (by linarith) (by linarith [hd x]))
   _= v* 1:=by rw [bB,bS]
   _≤ v* (8* aa (‖k‖^ (89/100:ℝ))):=ax e _
   _= 8* v* aa (‖k‖^ (89/100:ℝ)):=by ring
   _≤ _:=mul_le_mul_left df _
lemma H1bd (H:Hyp (53/10)) (H':Stage (89/100)) (ρ:ℝ):∃ C:ℝ≥0,∀ f,LL1 f→ Norm1 f→ ∀ k:Pl,
  ∫⁻ x in ac 0 ρ,aa (del f k x/ (2+ del f k x))≤ C* aa (‖k‖^ (89/100:ℝ)):=by
 obtain ⟨D,hD⟩:=H1loc H'
 obtain ⟨K,hK⟩:=ecc1 H
 obtain ⟨b,C,-,C0,k6⟩:=wp6_cover (p:=53/10) (by norm_num) (by norm_num) H
 obtain ⟨S₀,h1,S1,h2⟩:=k6 K
 obtain ⟨i,hi⟩:=grow S1 C0 ρ
 set S:=S₀* 2^ i
 have T1:S₀≤ S:=le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by norm_num))
 refine ⟨(aa (S^ 2)* D).toNNReal,fun f hf hn k=> ?_⟩
 rw [aZ (by finiteness)]
 obtain ⟨L,a1,-,-,a4,-⟩:=h2 f hf hn
 obtain ⟨p1,p2⟩:=wp3_pull hf (L i)
 have hm:Measurable fun x=> aa (del f k x/ (2+ del f k x)):=by have:=(del_c8 hf.toLL k).measurable;fun_prop
 calc
  _≤ ∫⁻ x in L i '' ac 0 1,aa (del f k x/ (2+ del f k x)):=bi ((aG hi).trans (a4 i))
  _= aa (S^ 2)* ∫⁻ x in ac 0 1,aa (del (pull (L i) f) ((L i).symm k) x/ (2+ del (pull (L i) f) ((L i).symm k) x)):=by
    rw [lin_cov (L i) _ hm _ aA,(a1 i).1,bm (by positivity)]
    simp only [p2,ContinuousLinearEquiv.apply_symm_apply];rfl
  _≤ aa (S^ 2)* (D* aa (‖k‖^ (89/100:ℝ))):=by
    refine ax ((hD _ p1 (a1 i).2 _).trans (ax (af (rpow_le_rpow (aJ _) ?_ (by norm_num))) _)) _
    exact hK f hf hn (L i) S (S1.trans T1) (h1.le.trans T1) (a1 i).1 (a1 i).2 k
  _= _:=by ring
lemma Mc_mod (H:Hyp (53/10)) (H':Stage (89/100)) (ρ:ℝ) (hρ:ρ≤ 10):∃ C:ℝ≥0,∀ f,LL1 f→ Norm1 f→ ∀ c Λ,CC c Λ→ 1≤ Λ→ ∀ k:Pl,‖k‖≤ 2 →
  ∫⁻ x in ac 0 ρ,‖Mc f c (x+ k)- Mc f c x‖ₑ^ (21/4:ℝ)≤ C* aa (Λ^ (21/4:ℝ))* aa (‖k‖^ (89/10600:ℝ)):=by
 obtain ⟨C1,h1⟩:=Mle H (ρ+ 2) (e:=21/4) (by norm_num) (by norm_num)
 obtain ⟨C2,h2⟩:=Mle H (ρ+ 2) (e:=53/10) (by norm_num) bJ
 obtain ⟨C3,h3⟩:=H1bd H H' ρ
 set q:ℝ:=21/4 with hq
 have hq0:0< q:=by norm_num [hq]
 let K:ℝ≥0∞:=C3^ (1/106:ℝ)* (2^ (53/10- 1:ℝ)* (C2+ C2))^ (105/106:ℝ)
 have hK:K≠ ⊤:=by finiteness
 refine ⟨(2^ (q- 1)* (2^ q* C1+ 3^ q* K)).toNNReal,fun f hf hn c Λ hc hΛ k hk=> ?_⟩
 rw [aZ (by finiteness)]
 have hf0:=hf.toLL
 let m:Pl→ ℝ≥0∞:=fun x=> aa (M f x)
 let r:Pl→ ℝ≥0∞:=fun x=> aa (del f k x/ (2+ del f k x))
 have hd:∀ x,0≤ del f k x:=fun x=> (wp1_mass hf x k).1
 have mm:Measurable m:=(M_c hf0).measurable.ennreal_ofReal
 have mr:Measurable r:=by have:=(del_c8 hf0 k).measurable;fun_prop
 have b3:∫⁻ x in ac 0 ρ,(r x^ (1/2:ℝ)* (m x+ m (x+ k)))^ q≤ K* aa (‖k‖^ (89/10600:ℝ)):=by
  have hc:(106:ℝ).HolderConjugate (106/105):=by rw [Real.holderConjugate_iff];norm_num
  refine bD (bz (aB fun x=> ak _ _ hq0.le)) ((ENNReal.lintegral_mul_le_Lp_mul_Lq _ hc (by fun_prop) (by fun_prop)).trans ?_)
  simp_rw [← bV]
  calc
   _≤ (C3* aa (‖k‖^ (89/100:ℝ)))^ (1/106:ℝ)* (2^ (53/10- 1:ℝ)* (C2+ C2))^ (1/(106/105):ℝ):=by
     gcongr
     ·refine bD (ah fun x=> ?_) (h3 f hf hn k)
      refine (ENNReal.rpow_le_rpow_of_exponent_ge (ENNReal.ofReal_le_one.2 (div_le_one_of_le₀ ?_ ?_)) (z:=1) (by norm_num [hq])).trans (by rw [ENNReal.rpow_one])<;>linarith [hd x]
     ·rw [show q* (106/105)= 53/10 by norm_num [hq]];exact adB (by norm_num) mm k (by linarith) (h2 f hf hn)
   _= _:=by
     rw [ak _ _ (by norm_num),ao (by positivity) (by norm_num),← bk (aJ _),
      show (89/100:ℝ)* (1/106)= 89/10600 by norm_num,show (1/(106/105):ℝ)= 105/106 by norm_num];ring
 have pt:∀ x∈ ac (0:Pl) ρ,‖Mc f c (x+ k)- Mc f c x‖ₑ^ q≤ aa (Λ^ q)* (aa ‖k‖* m (x+ k)+ 3* (r x^ (1/2:ℝ)* (m x+ m (x+ k))))^ q:=by
  intro x hx
  have a0:=M_nn hf0 x;have a1:=M_nn hf0 (x+ k)
  rw [← ao (by linarith) hq0.le,← ak _ _ hq0.le,← cl]
  refine a8 ((af (Mc_pt hf hc hΛ x k ((az.1 hx).trans hρ))).trans (bz ?_)) hq0.le
  simp only [m,r]
  rw [ao (div_nonneg (hd x) (by linarith [hd x])) (by norm_num),← sqrt_eq_rpow,← aR a0 a1,
   ← ad (aJ _),← ad (dz _),← cW 3,← ad (by norm_num),← aR (by positivity) (by positivity),
   ← ad (by linarith)]
  congr 1;ring
 have kq:aa ‖k‖^ q≤ 2^ q* aa (‖k‖^ (89/10600:ℝ)):=by
  rw [show (2:ℝ≥0∞)^ q= aa (2^ q) by rw [← ao dk hq0.le,cW],ao (aJ _) hq0.le,← ad (by positivity)]
  refine af ?_
  have n:=aJ k
  calc
   ‖k‖^ q= 2^ q* (‖k‖/2)^ q:=by rw [← ck dk (by positivity)];congr 1;ring
   _≤ 2^ q* (‖k‖/2)^ (89/10600:ℝ):=by gcongr ?_* ?_;exact rpow_le_rpow_of_exponent_ge' (by positivity) (by linarith) (by norm_num) (by norm_num)
   _≤ _:=by gcongr;linarith
 refine (bb aA pt).trans ?_
 rw [aq _ _ au]
 refine (ax (adq (by norm_num) (by fun_prop) (A:=2^ q* aa (‖k‖^ (89/10600:ℝ))* C1) (B:=3^ q* (K* aa (‖k‖^ (89/10600:ℝ)))) ?_ ?_) _).trans (bz (by ring))
 ·simp_rw [ak _ _ hq0.le];rw [aq _ _ (by finiteness)];exact bP kq ((sh_le (fun x=> m x^ q) k (by linarith)).trans (h1 f hf hn))
 ·simp_rw [ak 3 _ hq0.le];rw [aq _ _ (by finiteness)];exact ax b3 _
lemma wS (w:Pl) (x:Pl):x- w= x+ -w:=sub_eq_add_neg x w
lemma Mc_I (H:Hyp (53/10)) (H':Stage (89/100)) (ρ:ℝ) (hρ:ρ≤ 10) {θ:ℝ} (h0:0< θ) (h1:θ≤ 1):∃ C:ℝ≥0,∀ f,LL1 f→ Norm1 f→ ∀ c Λ,CC c Λ→ 1≤ Λ →
  ∀ w:Pl,‖w‖≤ 2→ ∫⁻ x in ac 0 ρ,‖Mc f c (x- w)- Mc f c x‖ₑ^ (21/4:ℝ)≤ C* aa (Λ^ (21/4*θ))* aa (‖w‖^ (89/10600*θ)):=by
 obtain ⟨C1,k1⟩:=Mc_mod H H' ρ hρ
 obtain ⟨C2,k2⟩:=Mc_lq H (ρ+ 2)
 refine ⟨((2^ (21/4- 1:ℝ)* (C2+ C2):ℝ≥0∞)^ (1- θ)* (C1:ℝ≥0∞)^ θ).toNNReal,fun f hf hn c Λ hc hΛ w hw=> ?_⟩
 have t0:0≤ 1- θ:=by linarith
 have hw:‖-w‖≤ 2:=by rwa [norm_neg]
 rw [aZ (by finiteness),← norm_neg w]
 simp_rw [wS w]
 refine (rpow_split h0.le h1 (adD (by norm_num) (Mc_c hf.toLL hc).measurable (-w) (by linarith) (k2 f hf hn c Λ hc)) (k1 f hf hn c Λ hc hΛ (-w) hw)).trans (bz ?_)
 rw [ak _ _ h0.le,ak _ _ h0.le,ao (by positivity) h0.le,ao (by positivity) h0.le,
  ← bk (by linarith),← bk (aJ _)];ring
lemma Mc_II (H:Hyp (53/10)) (H':Stage (89/100)) (ρ:ℝ) (hρ:ρ≤ 8) (Λ:ℝ) (hΛ:1≤ Λ):∃ C:ℝ≥0,∀ f,LL1 f→ Norm1 f→ ∀ c,CC c Λ →
  ∀ w j:Pl,‖w‖≤ 2→ ‖j‖≤ 2→ ∫⁻ x in ac 0 ρ,‖(Mc f c (x- w+ j)- Mc f c (x- w))- (Mc f c (x+ j)- Mc f c x)‖ₑ^ (21/4:ℝ) ≤
   C* aa (‖j‖^ (89/21200:ℝ))* aa (‖w‖^ (89/21200:ℝ)):=by
 obtain ⟨C1,k1⟩:=Mc_mod H H' (ρ+ 2) (by linarith)
 let K:ℝ≥0∞:=2^ (21/4- 1:ℝ)* (C1* aa (Λ^ (21/4:ℝ))+ C1* aa (Λ^ (21/4:ℝ)))
 have hK:K≠ ⊤:=by finiteness
 refine ⟨K.toNNReal,fun f hf hn c hc w j hw hj=> ?_⟩
 have hw:‖-w‖≤ 2:=by rwa [norm_neg]
 rw [aZ hK,← norm_neg w]
 have mc:=(Mc_c hf.toLL hc).measurable
 have gen:∀ k s:Pl,‖k‖≤ 2→ ‖s‖≤ 2→ ∫⁻ x in ac 0 ρ,‖(Mc f c (x+ s+ k)- Mc f c (x+ s))- (Mc f c (x+ k)- Mc f c x)‖ₑ^ (21/4:ℝ)≤ K* aa (‖k‖^ (89/10600:ℝ)):=fun k s hk hs =>
  (adD (u:=fun x=> Mc f c (x+ k)- Mc f c x) (by norm_num) (by fun_prop) s (by linarith) (k1 f hf hn c Λ hc hΛ k hk)).trans (bz (by simp only [K];ring))
 have b:=gen (-w) j hw hj
 simp_rw [fun x=> show Mc f c (x+ j+ -w)- Mc f c (x+ j)- (Mc f c (x+ -w)- Mc f c x)= Mc f c (x+ -w+ j)- Mc f c (x+ -w)- (Mc f c (x+ j)- Mc f c x) by rw [add_right_comm];ring] at b
 simp_rw [wS w]
 refine (rpow_split (θ:=1/2) (by norm_num) (by norm_num) (gen j (-w) hj hw) b).trans (bz ?_)
 rw [ak K _ (by norm_num),ak K _ (by norm_num),ao (by positivity) (by norm_num),ao (by positivity) (by norm_num),
  ← bk (aJ _),← bk (aJ _),show (89/10600:ℝ)* (1- 1/2)= 89/21200 by norm_num,show (89/10600:ℝ)* (1/2)= 89/21200 by norm_num,mul_mul_mul_comm,← ci _ _ (by norm_num) (by norm_num),aL]
 norm_num
lemma Vc_Pt {f c:ℝ→ ℝ→ ℝ} (hf:LL f) {Λ:ℝ} (hc:CC c Λ) {k:Pl} (hk:k≠ 0) (x:Pl) :
  Vc f c k x= Pq k (Mc f c) x∧ aN fun w=> Kh k w* Mc f c (x- w):=by
 obtain ⟨h1,h2⟩:=wp7_potential hf hc.cont hc.even hc.rg hc.sup k x hk
 have e:∀ w:Pl,Kh k w* Mc f c (x- w)= (fun w=> (1/(2*π*‖x+ k- w‖)- 1/(2*π*‖x- w‖))* Mc f c w) (x- w):=by
  intro w;simp only [Kh];rw [show x+ k- (x- w)= w+ k by abel,show x- (x- w)= w by abel]
 refine ⟨?_,?_⟩
 ·rw [h2,Pq];simp_rw [e];exact (integral_sub_left_eq_self _ aE x).symm
 ·simp_rw [e];exact h1.comp_sub_left x
lemma H4c (H:Hyp (53/10)) (H':Stage (89/100)) (ρ:ℝ) (h0:0≤ ρ) (hρ:ρ≤ 10) {θ:ℝ} (t0:0< θ) (t1:θ≤ 1):∃ C:ℝ≥0,∀ f,LL1 f→ Norm1 f→ ∀ c Λ,CC c Λ→ 1≤ Λ →
  ∀ k:Pl,k≠ 0→ ‖k‖≤ 1/8→ ∫⁻ x in ac 0 ρ,‖Vc f c k x‖ₑ^ (21/4:ℝ)≤ C* aa (Λ^ (21/4*θ))* ‖k‖ₑ^ (21/4:ℝ):=by
 obtain ⟨C1,k1⟩:=Mc_I H H' ρ hρ t0 t1
 obtain ⟨C2,k2⟩:=Mc_lq H ρ
 obtain ⟨C3,k3⟩:=Mc_gr
 obtain ⟨C4,k4⟩:=Pt0 (q:=21/4) (b:=89/10600*θ) (by norm_num) (by positivity) (by linarith) ρ h0
 refine ⟨C4* (C1+ C2+ (C3* 2)^ (21/4:ℝ)),fun f hf hn c Λ hc hΛ k hk hk1=> ?_⟩
 have L1:1≤ aa (Λ^ (21/4*θ)):=ENNReal.one_le_ofReal.2 (one_le_rpow hΛ (by positivity))
 have V:=Vc_Pt hf.toLL hc hk
 refine (k4 (Mc f c) (Mc f c) _ (Kf k) ((C1+ C2)* aa (Λ^ (21/4*θ))) C3 k (2* ‖k‖) (Mc_c hf.toLL hc).measurable hk1 (by positivity) (fun x=> (cut_int (V x).2).1)
  (fun x=> (V x).1.trans (Pt_split (V x).2)) (k3 f hf hn c Λ hc) (Kf_le hk1) (fun w hw=> (k1 f hf hn c Λ hc hΛ w hw).trans (by gcongr;exact dl))
  ((k2 f hf hn c Λ hc).trans (bD df (le_mul_of_one_le_right du L1)))).trans ?_
 rw [ad dk,cl,cW,← aL (C3:ℝ≥0∞),ak _ _ (by norm_num)]
 calc
  _≤ C4* ((C1+ C2)* aa (Λ^ (21/4*θ))* ‖k‖ₑ^ (21/4:ℝ)+ (C3* 2)^ (21/4:ℝ)* aa (Λ^ (21/4*θ))* ‖k‖ₑ^ (21/4:ℝ)):=by
    gcongr;exact le_mul_of_one_le_right du L1
  _= _:=by push_cast [da _ (show (0:ℝ)≤ 21/4 by norm_num)];ring
lemma H6c (H:Hyp (53/10)) (H':Stage (89/100)) (ρ:ℝ) (h0:0≤ ρ) (hρ:ρ≤ 8) (Λ:ℝ) (hΛ:1≤ Λ):∃ C:ℝ≥0,∀ f,LL1 f→ Norm1 f→ ∀ c,CC c Λ →
  ∀ k j:Pl,k≠ 0→ ‖k‖≤ 1/8→ ‖j‖≤ 2 →
  ∫⁻ x in ac 0 ρ,‖Vc f c k (x+ j)- Vc f c k x‖ₑ^ (21/4:ℝ)≤ C* aa (‖j‖^ (89/21200:ℝ))* ‖k‖ₑ^ (21/4:ℝ):=by
 obtain ⟨C1,k1⟩:=Mc_II H H' ρ hρ Λ hΛ
 obtain ⟨C2,k2⟩:=Mc_mod H H' ρ (by linarith)
 obtain ⟨C3,k3⟩:=Mc_gr
 obtain ⟨C4,k4⟩:=Pt0 (q:=21/4) (b:=89/21200) (by norm_num) (by norm_num) (by norm_num) ρ h0
 obtain ⟨C5,k5⟩:=H4c H H' (ρ+ 2) (by linarith) (by linarith) one_pos bJ
 let K1:ℝ≥0∞:=C4* (C1+ C2* aa (Λ^ (21/4:ℝ))+ (C3* 130)^ (21/4:ℝ))
 let K2:ℝ≥0∞:=2^ (21/4- 1:ℝ)* (C5* aa (Λ^ (21/4*1:ℝ))+ C5* aa (Λ^ (21/4*1:ℝ)))* 2
 have hK1:K1≠ ⊤:=by finiteness
 have hK2:K2≠ ⊤:=by finiteness
 refine ⟨(K1+ K2).toNNReal,fun f hf hn c hc k j hk hk1 hj=> ?_⟩
 rw [aZ (by finiteness)]
 set J:=aa (‖j‖^ (89/21200:ℝ)) with hJ
 have V:=Vc_Pt hf.toLL hc hk
 have mc:=(Mc_c hf.toLL hc).measurable
 by_cases h:‖j‖≤ 1/2
 ·have p1:∀ e:ℝ,89/21200≤ e→ aa (‖j‖^ e)≤ J:=fun e he =>
   af (rpow_le_rpow_of_exponent_ge' (aJ _) (by linarith) (by norm_num) he)
  have p2:‖j‖ₑ^ (21/4:ℝ)≤ J:=by
   rw [← cl,ao (aJ _) (by norm_num)];exact p1 _ (by norm_num)
  have T:=Pt_dj (j:=j) fun x=> (V x).2
  refine (k4 (Mc f c) (fun x=> Mc f c (x+ j)- Mc f c x) _ (fun w=> Kf k (w+ j)- Kf k w) ((C1+ C2* aa (Λ^ (21/4:ℝ)))* J) C3 k (130* (‖k‖* ‖j‖)) (by fun_prop) hk1 (by positivity)
   (fun x=> (T x).1) (fun x=> by rw [(V _).1,(V _).1];exact (T x).2) (k3 f hf hn c Λ hc) (Kf_diff hk1 h)
   (fun w hw=> (k1 f hf hn c hc w j hw hj).trans (by gcongr;exact dl))
   ((k2 f hf hn c Λ hc hΛ j hj).trans (bP df (p1 _ (by norm_num))))).trans ?_
  rw [ad (by norm_num),ad (aJ _),cl,cl,cW,← aL (C3:ℝ≥0∞),ak _ _ (by norm_num),ak ‖k‖ₑ _ (by norm_num)]
  calc
   _≤ C4* ((C1+ C2* aa (Λ^ (21/4:ℝ)))* J* ‖k‖ₑ^ (21/4:ℝ)+ (C3* 130)^ (21/4:ℝ)* (‖k‖ₑ^ (21/4:ℝ)* J)):=by gcongr
   _= K1* J* ‖k‖ₑ^ (21/4:ℝ):=by simp only [K1];ring
   _≤ _:=by gcongr;exact dl
 ·have p1:1≤ 2* J:=by
   rw [← cW 2,← ad dk]
   refine ENNReal.one_le_ofReal.2 ?_
   have:=(bX (by norm_num) (by norm_num) (by norm_num:(89/21200:ℝ)≤ 1)).trans (rpow_le_rpow (by norm_num:(0:ℝ)≤ 1/2) (not_le.1 h).le (by norm_num:(0:ℝ)≤ 89/21200))
   rw [dy] at this;linarith
  have mv:Measurable (Vc f c k):=by
   rw [show Vc f c k= Pq k (Mc f c) from funext fun x=> (V x).1]
   exact (((Kh_meas k).comp ba).mul (mc.comp (bh.sub ba))).stronglyMeasurable.integral_prod_right.measurable
  refine (adD (by norm_num) mv j (by linarith) (k5 f hf hn c Λ hc hΛ k hk hk1)).trans ?_
  calc
   _= 2^ (21/4- 1:ℝ)* (C5* aa (Λ^ (21/4*1:ℝ))+ C5* aa (Λ^ (21/4*1:ℝ)))* 1* ‖k‖ₑ^ (21/4:ℝ):=by ring
   _≤ 2^ (21/4- 1:ℝ)* (C5* aa (Λ^ (21/4*1:ℝ))+ C5* aa (Λ^ (21/4*1:ℝ)))* (2* J)* ‖k‖ₑ^ (21/4:ℝ):=by gcongr
   _= K2* J* ‖k‖ₑ^ (21/4:ℝ):=by simp only [K2];ring
   _≤ _:=by gcongr;exact df
def clp (u:ℝ):ℝ:=max 0 (min 1 u)
def sg (v:ℝ):ℝ:=1- 10*v^3+ 15*v^4- 6*v^5
lemma clp_c:Continuous clp:=by unfold clp;fun_prop
lemma clp_r (u:ℝ):0≤ clp u∧ clp u≤ 1:=⟨bp _ _,max_le c6 (min_le_left _ _)⟩
lemma clp0 {u:ℝ} (h:u≤ 0):clp u= 0:=by unfold clp;rw [min_eq_right (by linarith),max_eq_left h]
lemma clp1 {u:ℝ} (h:1≤ u):clp u= 1:=by unfold clp;rw [min_eq_left h];simp
lemma clpm {u:ℝ} (h:0≤ u) (h1:u≤ 1):clp u= u:=by unfold clp;rw [min_eq_right h1,max_eq_right h]
lemma sg_int (u:ℝ):sg (clp u)= 1- ∫ s in (0:ℝ)..u,30* clp s^ 2* (1- clp s)^ 2:=by
 have h:=integral_eq_of_hasDerivAt_off_countable (fun u=> -sg (clp u)) (fun s=> 30* clp s^ 2* (1- clp s)^ 2) (a:=0) (b:=u) (s:={0,1}) (by simp)
  (by have:=clp_c;unfold sg;fun_prop) (fun x hx=> ?_) ((by have:=clp_c;fun_prop:Continuous fun s=> 30* clp s^ 2* (1- clp s)^ 2).intervalIntegrable _ _)
 ·rw [h,clp0 bJ];unfold sg;ring
 ·have hx0:x≠ 0∧ x≠ 1:=by simpa using hx.2
  rcases lt_or_gt_of_ne hx0.1 with h | h
  ·rw [clp0 h.le]
   refine ((hasDerivAt_const x (-sg 0)).congr_of_eventuallyEq ?_).congr_deriv (by ring)
   filter_upwards [Iio_mem_nhds h] with y hy;rw [clp0 (le_of_lt hy)]
  rcases lt_or_gt_of_ne hx0.2 with h1 | h1
  ·rw [clpm h.le h1.le]
   have d:HasDerivAt (fun v:ℝ=> -sg v) (30* x^ 2* (1- x)^ 2) x:=by
    have:=((((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_pow 3 x).const_mul 10)).add ((hasDerivAt_pow 4 x).const_mul 15)).sub ((hasDerivAt_pow 5 x).const_mul 6)).neg
    refine this.congr_deriv ?_;norm_num;ring
   refine d.congr_of_eventuallyEq ?_
   filter_upwards [Ioo_mem_nhds h h1] with y hy;rw [clpm hy.1.le hy.2.le]
  ·rw [clp1 h1.le]
   refine ((hasDerivAt_const x (-sg 1)).congr_of_eventuallyEq ?_).congr_deriv (by ring)
   filter_upwards [Ioi_mem_nhds h1] with y hy;rw [clp1 (le_of_lt hy)]
lemma sg_d (u:ℝ):HasDerivAt (fun u=> sg (clp u)) (-(30* clp u^ 2* (1- clp u)^ 2)) u:=by
 have hc:Continuous fun s=> 30* clp s^ 2* (1- clp s)^ 2:=by have:=clp_c;fun_prop
 rw [funext sg_int]
 simpa using (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 u) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_sub 1
lemma sg_r (u:ℝ):0≤ sg (clp u)∧ sg (clp u)≤ 1:=by
 obtain ⟨h0,h1⟩:=clp_r u
 set v:=clp u
 constructor
 ·have:sg v= (1- v)^ 3* (1+ 3* v+ 6* v^ 2):=by unfold sg;ring
  rw [this];have:0≤ 1- v:=by linarith
  positivity
 ·have:sg v= 1- v^ 3* (1+ 3* (1- v)+ 6* (1- v)^ 2):=by unfold sg;ring
  rw [this];have:0≤ 1- v:=by linarith
  have:0≤ v^ 3* (1+ 3* (1- v)+ 6* (1- v)^ 2):=by positivity
  linarith
lemma chi_eq (p:ℝ):chi p= sg (clp ((p- 4)/ 4))* sg (clp ((-p- 4)/ 4)):=by
 have s0:∀ u:ℝ,u≤ 0→ sg (clp u)= 1:=fun u h=> by rw [clp0 h];unfold sg;ring
 rcases le_total 0 p with h | h
 ·rw [s0 ((-p- 4)/ 4) (by linarith),bW];unfold chi sg clp;rw [bm h]
 ·rw [s0 ((p- 4)/ 4) (by linarith),dh];unfold chi sg clp;rw [abs_of_nonpos h]
lemma chi_ev (p:ℝ):chi (-p)= chi p:=by unfold chi;rw [dC]
def chd (p:ℝ):ℝ:=-(30* clp ((p- 4)/ 4)^ 2* (1- clp ((p- 4)/ 4))^ 2)* (1/ 4)* sg (clp ((-p- 4)/ 4))
  + sg (clp ((p- 4)/ 4))* (-(30* clp ((-p- 4)/ 4)^ 2* (1- clp ((-p- 4)/ 4))^ 2)* (-1/ 4))
lemma chi_d (p:ℝ):HasDerivAt chi (chd p) p:=by
 rw [funext chi_eq]
 have a:=(sg_d ((p- 4)/ 4)).comp p (((hasDerivAt_id p).sub_const 4).div_const 4)
 have b:=(sg_d ((-p- 4)/ 4)).comp p (((hasDerivAt_id p).neg.sub_const 4).div_const 4)
 exact a.mul b
lemma chi_C:ContDiff ℝ 1 chi:=by
 rw [contDiff_one_iff_deriv]
 refine ⟨fun p=> (chi_d p).differentiableAt,?_⟩
 rw [funext fun p=> (chi_d p).deriv]
 have:=clp_c;unfold chd sg;fun_prop
lemma chi_L (p q:ℝ):|chi p- chi q| ≤ |p- q|:=by
 have h:∀ p,‖deriv chi p‖₊≤ 1:=fun p=> by
  rw [(chi_d p).deriv,← NNReal.coe_le_coe,coe_nnnorm,NNReal.coe_one,aP]
  have k:∀ u:ℝ,0≤ 30* clp u^ 2* (1- clp u)^ 2∧ 30* clp u^ 2* (1- clp u)^ 2≤ 2:=fun u=> by
   obtain ⟨h0,h1⟩:=clp_r u
   refine ⟨by positivity,?_⟩
   have h3:0≤ clp u* (1- clp u):=aV h0 (by linarith)
   have h4:clp u* (1- clp u)≤ 1/4:=by nlinarith [aU (clp u- 1/2)]
   calc
    _= 30* (clp u* (1- clp u))^ 2:=by ring
    _≤ 30* (1/4)^ 2:=by gcongr
    _≤ 2:=by norm_num
  have a:=k ((p- 4)/ 4);have b:=k ((-p- 4)/ 4);have c:=sg_r ((p- 4)/ 4);have d:=sg_r ((-p- 4)/ 4)
  unfold chd
  rw [b9];constructor<;>nlinarith [aV a.1 d.1,aV b.1 c.1,dw a.2 d.2 d.1 dk,dw b.2 c.2 c.1 dk]
 simpa [Real.dist_eq] using (lipschitzWith_of_nnnorm_deriv_le chi_C.differentiable_one h).dist_le_mul p q
structure FR (L:Pl ≃L[ℝ] Pl) (S:ℝ):Prop where
 one:1≤ S
 det:av (L:Pl →ₗ[ℝ] Pl)= S^ 2
 inv:∀ x,‖L.symm x‖≤ ‖x‖
lemma FR.up {L:Pl ≃L[ℝ] Pl} {S:ℝ} (h:FR L S) (v:Pl):‖L v‖≤ S^ 2* ‖v‖:=by
 have h1:=det2 L (L.symm (rt (L v))) v
 rw [L.apply_symm_apply,dJ,h.det,rt_n] at h1
 have h2:=real_inner_le_norm (L.symm (rt (L v))) (rt v)
 have h3:=h.inv (rt (L v))
 rw [rt_n] at h2 h3
 rcases (aJ (L v)).eq_or_lt with h0 | h0
 ·rw [← h0];positivity
 ·refine le_of_mul_le_mul_left ?_ h0
  calc
   ‖L v‖* ‖L v‖= S^ 2* ap ℝ (L.symm (rt (L v))) (rt v):=by rw [← h1];ring
   _≤ S^ 2* (‖L v‖* ‖v‖):=by gcongr;exact h2.trans (by gcongr)
   _= _:=by ring
lemma FR.lo {L:Pl ≃L[ℝ] Pl} {S:ℝ} (h:FR L S) (v:Pl):‖v‖≤ ‖L v‖:=by simpa using h.inv (L v)
def cL (L:Pl ≃L[ℝ] Pl) (S p t:ℝ):ℝ:=chi (p* (S^ 2/ ‖L (eV t)‖))
lemma eV_L (t s:ℝ):‖eV t- eV s‖≤ |t- s| ∧ ‖nV t- nV s‖≤ |t- s|:=by
 have h:(cos t- cos s)^ 2+ (sin t- sin s)^ 2≤ |t- s| ^ 2:=by
  have:=Real.one_sub_sq_div_two_le_cos (x:=t- s)
  rw [cos_sub] at this;rw [sq_abs]
  nlinarith [bH t,bH s]
 constructor<;>refine abs_le_of_sq_le_sq' ?_ (al _) |>.2<;>rw [nsq]<;>simp [eV,nV]<;>simp at h<;>nlinarith
lemma cL_CC {L:Pl ≃L[ℝ] Pl} {S:ℝ} (h:FR L S):CC (cL L S) (20* S^ 4):=by
 have hS:=h.one
 have hS2:1≤ S^ 2:=one_le_pow₀ hS
 have n1:∀ t,1≤ ‖L (eV t)‖:=fun t=> by simpa [n_e] using h.lo (eV t)
 have n2:∀ t,‖L (eV t)‖≤ S^ 2:=fun t=> by simpa [n_e] using h.up (eV t)
 have n0:∀ t,0< ‖L (eV t)‖:=fun t=> by linarith [n1 t]
 have g1:∀ t,S^ 2/ ‖L (eV t)‖≤ S^ 2:=fun t=> div_le_self (by positivity) (n1 t)
 have g0:∀ t,0≤ S^ 2/ ‖L (eV t)‖:=fun t=> by positivity
 have hLc:Continuous fun t=> L (eV t):=L.continuous.comp eV_c
 have gl:∀ t s,|S^ 2/ ‖L (eV t)‖- S^ 2/ ‖L (eV s)‖| ≤ S^ 4* |t- s|:=fun t s=> by
  have a:=n0 t;have b:=n0 s
  have e:S^ 2/ ‖L (eV t)‖- S^ 2/ ‖L (eV s)‖= S^ 2* (‖L (eV s)‖- ‖L (eV t)‖)/ (‖L (eV t)‖* ‖L (eV s)‖):=by field_simp
  rw [e,abs_div,bc,aI (mul_pos a b),aI (by positivity:0< S^ 2)]
  refine (div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le (n1 t) (n1 s))).trans ?_
  calc
   _≤ S^ 2* (S^ 2* |t- s|):=by
     gcongr;rw [abs_sub_comm];refine (abs_norm_sub_norm_le _ _).trans ?_
     rw [← map_sub];exact (h.up _).trans (by gcongr;exact (eV_L t s).1)
   _= _:=by ring
 refine ⟨?_,fun p t=> ?_,fun p t=> chi01 _,fun p t hp=> chi8 ?_,fun x=> ?_,fun x hx t=> ?_,fun x y t=> ?_⟩
 ·refine chi_C.continuous.comp (cF.mul (a7.div (hLc.norm.comp bt) fun q=> (n0 q.2).ne'))
 ·unfold cL;rw [eV_pi,map_neg,norm_neg,neg_mul,chi_ev]
 ·rw [bc,bm (g0 t)]
  have:1≤ S^ 2/ ‖L (eV t)‖:=(one_le_div (n0 t)).2 (n2 t)
  nlinarith [al p]
 ·have e1:ContDiff ℝ 1 fun t=> L (eV t):=by
   have:(fun t=> L (eV t))= fun t=> cos t• L (EuclideanSpace.single 0 1)+ sin t• L (EuclideanSpace.single 1 1):=by
    ext1 t;rw [← map_smul,← map_smul,← map_add];congr 1;ext i;fin_cases i<;>simp [eV]
   rw [this];exact (contDiff_cos.smul cZ).add (contDiff_sin.smul cZ)
  have e2:ContDiff ℝ 1 fun t=> ap ℝ x (nV t):=by
   have:(fun t=> ap ℝ x (nV t))= fun t=> x 0* (-sin t)+ x 1* cos t:=by ext t;rw [inn];simp [nV]
   rw [this];exact (cZ.mul contDiff_sin.neg).add (cZ.mul contDiff_cos)
  exact chi_C.comp (e2.mul (cZ.div (e1.norm ℝ fun t=> aW.1 (n0 t)) fun t=> (n0 t).ne'))
 ·have hl:LipschitzWith (20* S^ 4).toNNReal fun t=> cL L S (ap ℝ x (nV t)) t:=by
   refine LipschitzWith.of_dist_le_mul fun t s=> ?_
   rw [Real.coe_toNNReal _ (by positivity),Real.dist_eq,Real.dist_eq]
   refine (chi_L _ _).trans ?_
   have i1:|ap ℝ x (nV t)| ≤ 10:=by
    have:=bC x (nV t);rw [← rt_e,rt_n,n_e,bW] at this;rw [← rt_e];linarith
   have i2:|ap ℝ x (nV t)- ap ℝ x (nV s)| ≤ 10* |t- s|:=by
    rw [← inner_sub_right];exact (bC _ _).trans (by gcongr;exact (eV_L t s).2)
   rw [show ∀ a b c d:ℝ,a* b- c* d= a* (b- d)+ (a- c)* d by intros;ring]
   refine (abs_add_le _ _).trans ?_
   rw [bc,bc,bm (g0 s)]
   calc
    _≤ 10* (S^ 4* |t- s|)+ 10* |t- s| * S^ 2:=by gcongr;exacts [gl t s,g1 s]
    _≤ 10* (S^ 4* |t- s|)+ 10* |t- s| * S^ 4:=by gcongr<;>linarith
    _= _:=by ring
  have:=norm_deriv_le_of_lipschitz (x₀:=t) hl
  rwa [Real.coe_toNNReal _ (by positivity),aP] at this
 ·refine (chi_L _ _).trans ?_
  rw [← sub_mul,bc,bm (g0 t),← inner_sub_left]
  have:=bC (x- y) (nV t);rw [← rt_e,rt_n,n_e,bW] at this;rw [← rt_e]
  have h4:S^ 2≤ 20* S^ 4:=by nlinarith
  calc
   _≤ ‖x- y‖* S^ 2:=by gcongr;exact g1 t
   _≤ ‖x- y‖* (20* S^ 4):=by gcongr
   _= _:=by ring
lemma chi_CC:CC (fun p _=> chi p) 20:=by
 have h:FR (ContinuousLinearEquiv.refl ℝ Pl) 1:=⟨bJ,by rw [one_pow];exact LinearMap.det_id,fun x=> bJ⟩
 have:=cL_CC h
 have e:cL (ContinuousLinearEquiv.refl ℝ Pl) 1= fun p _=> chi p:=by ext p t;simp [cL,n_e]
 rw [e] at this;simpa using this
lemma C2r {g:Pl→ ℝ} (hg:Measurable g) (hom:∀ (r:ℝ) (z:Pl),0< r→ z≠ 0→ g (r• z)= r^ (-2:ℤ)* g z)
  (hev:∀ z,z≠ 0→ g (-z)= g z) (L:Pl ≃L[ℝ] Pl) (hd:av (L:Pl →ₗ[ℝ] Pl)≠ 0) :
  |av (L:Pl →ₗ[ℝ] Pl)| * ∫ t in Ico 0 π,g (L (eV t))= ∫ t in Ico 0 π,g (eV t):=by
 set D:=|av (L:Pl →ₗ[ℝ] Pl)| with hD
 have D0:0< D:=abs_pos.2 hd
 have mL:Measurable fun t=> g (L (eV t)):=hg.comp (L.continuous.comp eV_c).measurable
 have me:Measurable fun t=> g (eV t):=hg.comp eV_c.measurable
 have key:∀ F:ℝ→ ENNReal,Measurable F→ (∀ (r x:ℝ),0< r→ F (r* x)= aa r* F x) →
   aa D* ∫⁻ t in Ico 0 π,F (g (L (eV t)))= ∫⁻ t in Ico 0 π,F (g (eV t)):=fun F hF hr =>
  C2h (g:=fun z=> F (g z)) (hF.comp hg) (fun r z h h0=> by rw [hom r z h h0,hr _ _ (by positivity)]) (fun z hz=> by rw [hev z hz]) L
 have k1:=key (fun x=> ‖x‖ₑ) (by fun_prop) (fun r x hr=> by rw [enorm_mul,← cl r,aY hr.le])
 have k2:=key (fun x=> aa x) (by fun_prop) (fun r x hr=> by rw [ad hr.le])
 have k3:=key (fun x=> aa (-x)) (by fun_prop) (fun r x hr=> by rw [← ad hr.le];congr 1;ring)
 by_cases hi:cK (fun t=> g (L (eV t))) (Ico 0 π)
 ·have hi2:cK (fun t=> g (eV t)) (Ico 0 π):=⟨me.aestronglyMeasurable,by
   unfold HasFiniteIntegral;rw [← k1];exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hi.2⟩
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi,integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi2,← k2,← k3,
   ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal D0.le];ring
 ·have hi2:¬ cK (fun t=> g (eV t)) (Ico 0 π):=fun h=> hi ⟨mL.aestronglyMeasurable,by
   have h2:=h.2
   unfold HasFiniteIntegral at h2 ⊢;rw [← k1] at h2
   exact lt_top_iff_ne_top.2 fun h3=> by rw [h3,ENNReal.mul_top (by simpa using D0)] at h2;exact lt_irrefl _ h2⟩
  rw [integral_undef hi,integral_undef hi2,mul_zero]
lemma Gm {f:ℝ→ ℝ→ ℝ} (hf:LL f) (z h:Pl):Measurable fun q:Pl × ℝ =>
  chi (q.2/ ‖q.1‖)* phi f q.2 (rt q.1)* bL (|ap ℝ (z+ h) (rt q.1)- q.2| / |ap ℝ z (rt q.1)- q.2|):=by
 have mr:Measurable fun q:Pl × ℝ=> rt q.1:=rt_c.measurable.comp bh
 have a1:Measurable fun q:Pl × ℝ=> chi (q.2/ ‖q.1‖):=chi_C.continuous.measurable.comp (ba.div bh.norm)
 have p2:Measurable fun q:Pl × ℝ=> ((q.2,rt q.1):ℝ × Pl):=ba.prodMk mr
 have a2:=(phi_m hf).comp p2
 have a3:∀ y:Pl,Measurable fun q:Pl × ℝ=> |ap ℝ y (rt q.1)- q.2|:=fun y=> ((an.inner mr).sub ba).abs
 exact (a1.mul a2).mul ((a3 _).div (a3 _)).log
lemma Vh_pull {f:ℝ→ ℝ→ ℝ} (hf:LL f) {L:Pl ≃L[ℝ] Pl} {S:ℝ} (hS:0< S) (hd:av (L:Pl →ₗ[ℝ] Pl)= S^ 2) (h x:Pl) :
  Vh f h (L x)= S* Vc (pull L f) (cL L S) (L.symm h) x:=by
 have h2:0< S^ 2:=by positivity
 set z:=L x with hz
 let G:Pl→ ℝ→ ℝ:=fun w p=> chi (p/ ‖w‖)* phi f p (rt w)* bL (|ap ℝ (z+ h) (rt w)- p| / |ap ℝ z (rt w)- p|)
 let g:Pl→ ℝ:=fun w=> ∫ p,G w p
 have mg:Measurable g:=(Gm hf z h).stronglyMeasurable.integral_prod_right.measurable
 have hom:∀ (r:ℝ) (w:Pl),0< r→ w≠ 0→ g (r• w)= r^ (-2:ℤ)* g w:=by
  intro r w hr hw
  have e:∀ p,G (r• w) (r* p)= r^ (-3:ℤ)* G w p:=fun p=> by
   simp only [G]
   rw [rt_sm,phi_sm f hr,bR,aY hr.le,mul_div_mul_left _ _ hr.ne',inner_smul_right,inner_smul_right,← mul_sub,← mul_sub,bc,bc,
    mul_div_mul_left _ _ (abs_pos.2 hr.ne').ne'];ring
  have:=Measure.integral_comp_mul_left (G (r• w)) r
  simp_rw [e] at this
  rw [aO,aI (inv_pos.2 hr),smul_eq_mul] at this
  simp only [g]
  have h3:∫ p,G (r• w) p= r* (r^ (-3:ℤ)* ∫ p,G w p):=by rw [this];field_simp
  rw [h3,← aL];congr 1;simp only [zpow_neg];field_simp
 have hev:∀ w,w≠ 0→ g (-w)= g w:=by
  intro w hw
  have h1:rt (-w)= -rt w:=by have:=rt_sm (-1) w;simpa using this
  have hr0:rt w≠ 0:=by rw [← aW,rt_n];exact aW.2 hw
  simp only [g]
  rw [← integral_neg_eq_self]
  congr 1;ext p
  simp only [G]
  rw [h1,phi_neg hf p hr0,norm_neg,neg_div,chi_ev,inner_neg_right,inner_neg_right,show ∀ a b:ℝ,-a- -b= -(a- b) by intros;ring,show ∀ a b:ℝ,-a- -b= -(a- b) by intros;ring,dC,dC]
 have H:=C2r mg hom hev L (by rw [hd];exact h2.ne')
 have e1:Vh f h z= -(1/π)* ∫ t in Ico 0 π,g (eV t):=by
  unfold Vh;rw [aS bI.le,← integral_Ico_eq_integral_Ioc];congr 1
  refine setIntegral_congr_fun co fun t ht=> ?_
  simp only [g,G,rt_e,n_e,div_one,phi_n f _ ht]
 have e2:∀ t,∫ p,cL L S p t* pull L f p t* bL (|ap ℝ (x+ L.symm h) (nV t)- p| / |ap ℝ x (nV t)- p|)= S* g (L (eV t)):=by
  intro t
  have ip:∀ y:Pl,ap ℝ y (nV t)= (S^ 2)⁻¹* ap ℝ (L y) (rt (L (eV t))):=fun y=> by
   rw [det2,hd,rt_e,inv_mul_cancel_left₀ h2.ne']
  have pp:∀ p,pull L f p t= S^ 3* phi f (S^ 2* p) (rt (L (eV t))):=fun p=> by
   have e2:(S^ 2)^ (-(3/2):ℝ)= (S^ 3)⁻¹:=by
    rw [← aQ S 2,← bk hS.le,← aQ S 3,← di hS.le];congr 1;norm_num
   unfold pull
   rw [adj (by rw [hd];exact h2.ne'),hd,aI h2,e2]
   nth_rw 1 [show p= (S^ 2)⁻¹* (S^ 2* p) by field_simp]
   rw [phi_sm f (inv_pos.2 h2),← aL];congr 1;field_simp
  have e:∀ p,cL L S p t* pull L f p t* bL (|ap ℝ (x+ L.symm h) (nV t)- p| / |ap ℝ x (nV t)- p|)= S^ 3* G (L (eV t)) (S^ 2* p):=fun p=> by
   have k:∀ a:ℝ,|(S^ 2)⁻¹* a- p| = (S^ 2)⁻¹* |a- S^ 2* p|:=fun a=> by
    rw [← aI (inv_pos.2 h2),← bc,aI (inv_pos.2 h2)];congr 1;field_simp
   simp only [G,cL]
   rw [pp,ip,ip,k,k,mul_div_mul_left _ _ (inv_pos.2 h2).ne',map_add,L.apply_symm_apply,← hz,show p* (S^ 2/ ‖L (eV t)‖)= S^ 2* p/ ‖L (eV t)‖ by ring];ring
  simp_rw [e]
  rw [aO,Measure.integral_comp_mul_left (G (L (eV t))) (S^ 2),aI (inv_pos.2 h2),smul_eq_mul]
  simp only [g];field_simp
 rw [e1,← H,hd,aI h2]
 unfold Vc;rw [aS bI.le,← integral_Ico_eq_integral_Ioc]
 simp_rw [e2]
 rw [aO];ring
lemma mstar_eq' {f:ℝ→ ℝ→ ℝ} (hf:LL f) {L:Pl ≃L[ℝ] Pl} {S:ℝ} (hS:0< S) (hd:av (L:Pl →ₗ[ℝ] Pl)= S^ 2) (x:Pl) :
  mstar f L x= aa S* ∫⁻ t in Ico 0 π,{l:ℝ × ℝ | |l.1| ≤ 5}.indicator (fun l=> aa ‖L.symm (eV l.2)‖) (ap ℝ (L x) (nV t),t)* aa (A f (L x) t):=by
 rw [mstar_eq hf hS hd];congr 1
 refine aB fun t=> ?_
 have:=meets (L x) (eV_0 t) 5
 rw [rt_e,n_e,bW] at this
 by_cases h:|ap ℝ (L x) (nV t)| ≤ 5
 ·rw [if_pos (this.2 h),ag (by exact h)]
 ·rw [if_neg (fun h'=> h (this.1 h')),ai (by exact h)];simp
lemma wst_m (L:Pl ≃L[ℝ] Pl):Measurable ({l:ℝ × ℝ | |l.1| ≤ 5}.indicator (fun l=> aa ‖L.symm (eV l.2)‖)):=
 ((L.symm.continuous.comp (eV_c.comp bt)).norm.measurable.ennreal_ofReal).indicator (bq bh.abs an)
def mst (f:ℝ→ ℝ→ ℝ) (L:Pl ≃L[ℝ] Pl) (z:Pl):ENNReal:=
 ∫⁻ t in Ico 0 π,{l:ℝ × ℝ | |l.1| ≤ 5}.indicator (fun l=> aa ‖L.symm (eV l.2)‖) (ap ℝ z (nV t),t)* aa (A f z t)
lemma mst_m {f:ℝ→ ℝ→ ℝ} (hf:LL f) (L:Pl ≃L[ℝ] Pl):Measurable (mst f L):=by
 have h1:Measurable fun q:Pl × ℝ=> ((ap ℝ q.1 (nV q.2),q.2):ℝ × ℝ):=((cF.inner (nV_c.comp bt)).prodMk bt).measurable
 exact cU (((wst_m L).comp h1).mul (A_c8 hf).measurable.ennreal_ofReal)
lemma mstar_m {f:ℝ→ ℝ→ ℝ} (hf:LL f) {L:Pl ≃L[ℝ] Pl} {S:ℝ} (hS:0< S) (hd:av (L:Pl →ₗ[ℝ] Pl)= S^ 2):Measurable (mstar f L):=by
 rw [funext (mstar_eq' hf hS hd)]
 exact ((mst_m hf L).comp L.continuous.measurable).const_mul _
lemma mstar_int:∃ C:ℝ≥0,∀ f,LL1 f→ Norm1 f→ ∀ (L:Pl ≃L[ℝ] Pl) (S:ℝ),0< S→ av (L:Pl →ₗ[ℝ] Pl)= S^ 2 →
  ∫⁻ x in ac 0 2,mstar f L x≤ C* aa S⁻¹:=by
 obtain ⟨C,hC⟩:=wp4_N
 refine ⟨4* (C* (5+ 5^ (2/3:ℝ))).toNNReal,fun f hf hn L S hS hd=> ?_⟩
 have hf0:=hf.toLL
 have h2:0< S^ 2:=by positivity
 let u:Pl→ ℝ≥0∞:=(L '' ac 0 2).indicator 1
 let w:ℝ × ℝ→ ℝ≥0∞:={l:ℝ × ℝ | |l.1| ≤ 5}.indicator (fun l=> aa ‖L.symm (eV l.2)‖)
 have mE:MeasurableSet (L '' ac (0:Pl) 2):=((bf 0 2).image L.continuous).measurableSet
 have mu':Measurable u:=bZ.indicator mE
 have mS:MeasurableSet {l:ℝ × ℝ | |l.1| ≤ 5}:=bq bh.abs an
 have e1:aa (S^ 2)* ∫⁻ x in ac 0 2,mst f L (L x)= ∫⁻ z,∫⁻ t in Ico 0 π,u z* w (ap ℝ z (nV t),t)* aa (A f z t):=by
  have:=lin_cov L (mst f L) (mst_m hf0 L) (ac 0 2) aA
  rw [hd,aI h2] at this
  rw [← this,← aM mE]
  refine aB fun z=> ?_
  by_cases hz:z∈ L '' ac (0:Pl) 2
  ·rw [ag hz];simp only [u,ag hz,Pi.one_apply,dh];rfl
  ·rw [ai hz];simp [u,ai hz]
 have e2:∀ l:ℝ × ℝ,aa ‖L.symm (eV l.2)‖* ∫⁻ s:ℝ,u (l.1• nV l.2+ s• eV l.2)≤ 4:=by
  intro l
  have b0:0< ‖L.symm (eV l.2)‖:=aW.2 (by simpa using eV_0 l.2)
  set T:Set ℝ:={s | l.1• nV l.2+ s• eV l.2∈ L '' ac (0:Pl) 2} with hT
  have mT:MeasurableSet T:=mE.preimage (by fun_prop:Measurable fun s:ℝ=> l.1• nV l.2+ s• eV l.2)
  have:∫⁻ s:ℝ,u (l.1• nV l.2+ s• eV l.2)= aE T:=by rw [← bw mT];rfl
  rw [this]
  have hv:aE T≤ aa (4/ ‖L.symm (eV l.2)‖):=by
   refine (Real.volume_le_diam T).trans (Metric.ediam_le fun s hs s' hs'=> ?_)
   rw [edist_dist,Real.dist_eq]
   apply af
   have k:∀ s∈ T,‖L.symm (l.1• nV l.2+ s• eV l.2)‖≤ 2:=by
    rintro s ⟨x,hx,hs⟩;rw [← hs,L.symm_apply_apply];simpa using hx
   rw [cx b0]
   calc
    |s- s'| * ‖L.symm (eV l.2)‖= ‖L.symm (l.1• nV l.2+ s• eV l.2)- L.symm (l.1• nV l.2+ s'• eV l.2)‖:=by
      rw [← map_sub,show l.1• nV l.2+ s• eV l.2- (l.1• nV l.2+ s'• eV l.2)= (s- s')• eV l.2 by module,map_smul,bR,aP]
    _≤ 2+ 2:=(norm_sub_le _ _).trans (bu (k s hs) (k s' hs'))
    _= 4:=by norm_num
  calc
   _≤ aa ‖L.symm (eV l.2)‖* aa (4/ ‖L.symm (eV l.2)‖):=by gcongr
   _= 4:=by rw [← ad b0.le,mul_div_cancel₀ _ b0.ne'];simp
 have e3:aa (S^ 2)* ∫⁻ x in ac 0 2,mst f L (L x)≤ 4* aa (C* (5+ 5^ (2/3:ℝ))):=by
  rw [e1,wp3_chord hf0 u mu' w (wst_m L)]
  calc
   _≤ ∫⁻ l,{l:ℝ × ℝ | |l.1| ≤ 5}.indicator (fun _=> 4) l ∂(mu f):=by
     refine ah fun l=> ?_
     by_cases h:l∈ {l:ℝ × ℝ | |l.1| ≤ 5}
     ·simp only [w,ag h];exact e2 l
     ·simp only [w,ai h];simp
   _= 4* mu f {l | |l.1| ≤ 5}:=by rw [aM mS,bB]
   _≤ _:=by gcongr;have:=hC f hf hn 0 5 (by simp) (by norm_num) (by norm_num);simpa using this
 have e4:∀ x,mstar f L x= aa S* mst f L (L x):=mstar_eq' hf0 hS hd
 simp_rw [e4]
 rw [aq _ _ au]
 calc
  _= aa S⁻¹* (aa (S^ 2)* ∫⁻ x in ac 0 2,mst f L (L x)):=by
    rw [← aL,← ad (by positivity)];congr 2;field_simp
  _≤ aa S⁻¹* (4* aa (C* (5+ 5^ (2/3:ℝ)))):=by gcongr
  _= _:=by push_cast;rw [aa,aa];ring
lemma mstar_le {f:ℝ→ ℝ→ ℝ} {L:Pl ≃L[ℝ] Pl} (hf:LL (pull L f)) (x:Pl):mstar f L x≤ aa (M (pull L f) x):=by
 rw [M_l hf];exact ah fun t=> by split_ifs;exacts [bJ,du]
lemma mstar_73 (H:Hyp (53/10)):∃ C:ℝ≥0,∀ f,LL1 f→ Norm1 f→ ∀ (L:Pl ≃L[ℝ] Pl) (S:ℝ),0< S→ av (L:Pl →ₗ[ℝ] Pl)= S^ 2→ Norm1 (pull L f) →
  ∫⁻ x in ac 0 2,mstar f L x^ (7/3:ℝ)≤ C* aa (S^ (-(89/129):ℝ)):=by
 obtain ⟨C1,h1⟩:=mstar_int
 obtain ⟨C2,h2⟩:=Mle H 2 (e:=53/10) (by norm_num) bJ
 refine ⟨C1^ (89/129:ℝ)* C2^ (40/129:ℝ),fun f hf hn L S hS hd hn'=> ?_⟩
 have hp:=(wp3_pull hf L).1
 have mm:=mstar_m hf.toLL hS hd
 have hc:(129/89:ℝ).HolderConjugate (129/40):=by rw [Real.holderConjugate_iff];norm_num
 have e:∀ x,mstar f L x^ (7/3:ℝ)= mstar f L x^ (89/129:ℝ)* mstar f L x^ (53/10*(40/129):ℝ):=fun x=> by
  rw [← ci _ _ (by norm_num) (by norm_num)];norm_num
 simp_rw [e]
 refine (ENNReal.lintegral_mul_le_Lp_mul_Lq _ hc (by fun_prop) (by fun_prop)).trans ?_
 simp_rw [← bV]
 calc
  _≤ (C1* aa S⁻¹)^ (1/(129/89):ℝ)* C2^ (1/(129/40):ℝ):=by
    gcongr
    ·refine bD (bz (aB fun x=> ?_)) (h1 f hf hn L S hS hd)
     norm_num
    ·refine bD (ah fun x=> ?_) (h2 _ hp hn')
     rw [show (53/10*(40/129)*(129/40):ℝ)= 53/10 by norm_num]
     exact a8 (mstar_le hp.toLL x) (by norm_num)
  _= _:=by
    rw [ak _ _ (by norm_num),ao (by positivity) (by norm_num),show (1/(129/89):ℝ)= 89/129 by norm_num,show (1/(129/40):ℝ)= 40/129 by norm_num,
     inv_rpow hS.le,← di hS.le]
    push_cast [da _ (show (0:ℝ)≤ 89/129 by norm_num),da _ (show (0:ℝ)≤ 40/129 by norm_num)];ring
lemma wp8_H4 (H:Hyp (53/10)) (H':Stage (89/100)) {θ:ℝ} (t0:0< θ) (t1:θ≤ 1):∃ C:ℝ≥0,∀ f,LL1 f→ Norm1 f→ ∀ (L:Pl ≃L[ℝ] Pl) (S:ℝ),FR L S→ Norm1 (pull L f) →
  ∀ h:Pl,h≠ 0→ ‖h‖≤ 1/8→ ∫⁻ x in ac 0 1,‖Vh f h (L x)‖ₑ^ (21/4:ℝ)≤ C* aa (S^ (21*θ))* (aa S* ‖L.symm h‖ₑ)^ (21/4:ℝ):=by
 obtain ⟨C,hC⟩:=H4c H H' 1 c6 (by norm_num) t0 t1
 refine ⟨C* ((20:ℝ)^ (21/4*θ)).toNNReal,fun f hf hn L S hL hn' h h0 h1=> ?_⟩
 have S0:0< S:=by linarith [hL.one]
 have:=hC _ (wp3_pull hf L).1 hn' _ _ (cL_CC hL) (by have:=one_le_pow₀ (n:=4) hL.one;linarith) (L.symm h) (by simpa using h0) ((hL.inv h).trans h1)
 simp_rw [Vh_pull hf.toLL S0 hL.det,enorm_mul,ak _ _ (show (0:ℝ)≤ 21/4 by norm_num)]
 rw [aq _ _ (by finiteness),← cl S,aY S0.le]
 calc
  _≤ aa S^ (21/4:ℝ)* (C* aa ((20* S^ 4)^ (21/4*θ))* ‖L.symm h‖ₑ^ (21/4:ℝ)):=by gcongr
  _= _:=by
    rw [ck (by norm_num) (by positivity),ad (by positivity),← aQ S 4,← bk S0.le,show ((4:ℕ):ℝ)* (21/4*θ)= 21*θ by push_cast;ring]
    push_cast;simp only [aa];ring
lemma Vh_m {f:ℝ→ ℝ→ ℝ} (hf:LL f) {h:Pl} (h0:h≠ 0):Measurable (Vh f h):=by
 have:Vh f h= Pq h (Mc f fun p _=> chi p):=funext fun x=> (Vc_Pt hf chi_CC h0 x).1
 rw [this]
 exact (((Kh_meas h).comp ba).mul ((Mc_c hf chi_CC).measurable.comp (bh.sub ba))).stronglyMeasurable.integral_prod_right.measurable
lemma hol {μ:dr Pl} {u m:Pl→ ℝ≥0∞} (hu:Measurable u) (hm:Measurable m) :
  ∫⁻ x,u x^ 3* m x ∂μ≤ (∫⁻ x,u x^ (21/4:ℝ) ∂μ)^ (4/7:ℝ)* (∫⁻ x,m x^ (7/3:ℝ) ∂μ)^ (3/7:ℝ):=by
 have hc:(7/4:ℝ).HolderConjugate (7/3):=by rw [Real.holderConjugate_iff];norm_num
 have:=ENNReal.lintegral_mul_le_Lp_mul_Lq μ hc (f:=fun x=> u x^ 3) (g:=m) (by fun_prop) hm.aemeasurable
 refine this.trans (bz ?_)
 rw [show (1/(7/4):ℝ)= 4/7 by norm_num,show (1/(7/3):ℝ)= 3/7 by norm_num];congr 2
 refine aB fun x=> ?_
 rw [← bx,← bV];norm_num
lemma pwh (a:ℝ≥0∞):(a^ (21/4:ℝ))^ (4/7:ℝ)= a^ 3:=by rw [← bV,← bx];norm_num
lemma H5p (H:Hyp (53/10)) (H':Stage (89/100)) (b:ℝ) (hb:0< b):∃ C:ℝ≥0,∀ f,LL1 f→ Norm1 f→ ∀ (L:Pl ≃L[ℝ] Pl) (S:ℝ),FR L S →
  (∀ x,‖L.symm x‖≤ b/ 16* ‖x‖)→ Norm1 (pull L f)→ ∀ h:Pl,h≠ 0→ ‖h‖≤ 1/8→ ∀ E:Set Pl,MeasurableSet E→ (∀ z∈ E,b≤ ‖L.symm z‖∧ ‖L.symm z‖≤ 1) →
  ∫⁻ y in ac (0:Pl) 4,∫⁻ t in Ico 0 π,aa (A f y t+ A f (y+ h) t) *
   (∫⁻ s:ℝ,E.indicator (fun z=> ‖Vh f h z‖ₑ) (y+ s• eV t)* aa (s^ (-2:ℤ)))^ 3≤ C* aa (S^ (-(1/100):ℝ))* ‖h‖ₑ^ 3:=by
 obtain ⟨C1,k1⟩:=wp7_far b hb 3 (by norm_num)
 obtain ⟨C2,k2⟩:=wp8_H4 H H' (θ:=1/1000) (by norm_num) (by norm_num)
 obtain ⟨C3,k3⟩:=mstar_73 H
 obtain ⟨C4,k4⟩:=wp6_ecc (p:=53/10) (by norm_num) (by norm_num) H
 set c:=max 1 C4 with hc
 have c1:1≤ c:=bp _ _
 let K:ℝ≥0∞:=aa (|C1| * c^ 6)* (C2^ (4/7:ℝ)* (2^ (7/3- 1:ℝ)* (C3+ C3))^ (3/7:ℝ))
 have hK:K≠ ⊤:=by finiteness
 refine ⟨K.toNNReal,fun f hf hn L S hL hb16 hn' h h0 h1 E mE hE=> ?_⟩
 rw [aZ hK]
 have S1:=hL.one
 have S0:0< S:=by linarith
 have p2:(2/(53/10):ℝ)= 20/53:=by norm_num
 set τ:=c* S^ (20/53:ℝ) with hτ
 have τ1:1≤ τ:=one_le_mul_of_one_le_of_one_le c1 (one_le_rpow S1 (by norm_num))
 have τ0:0< τ:=by linarith
 have ec:=k4 f hf hn L S S1 hL.det hn'
 rw [p2] at ec
 have up:∀ x,‖L x‖≤ S* τ* ‖x‖:=fun x=> (ec x).1.trans (by
  rw [show S* τ= c* S^ (1+ 20/53:ℝ) by rw [bM S0,dy];ring];gcongr;exact bn _ _)
 have dn:∀ x,‖L.symm x‖≤ τ/ S* ‖x‖:=fun x=> (ec x).2.trans (by
  rw [show τ/ S= c* S^ (20/53- 1:ℝ) by rw [rpow_sub S0,dy];ring];gcongr;exact bn _ _)
 have mu':Measurable fun z=> ‖Vh f h z‖ₑ:=(Vh_m hf.toLL h0).enorm
 have mL:Measurable L:=L.continuous.measurable
 have ms:=mstar_m hf.toLL S0 hL.det
 refine (k1 f hf.toLL h (by linarith) L S τ S0 τ1 hL.det up dn hb16 E mE hE _ mu').trans ?_
 have a1:∫⁻ x in ac (0:Pl) 1,(mstar f L x+ mstar f L (x+ L.symm h))^ (7/3:ℝ)≤ 2^ (7/3- 1:ℝ)* (C3+ C3)* aa (S^ (-(89/129):ℝ)):=by
  exact (adB (by norm_num) ms (L.symm h) (by linarith [hL.inv h]) (k3 f hf hn L S S0 hL.det hn')).trans (bz (by ring))
 have a2:=k2 f hf hn L S hL hn' h h0 h1
 have a3:aa S* ‖L.symm h‖ₑ≤ aa τ* ‖h‖ₑ:=by
  rw [← cl,← cl,← ad S0.le,← ad τ0.le]
  refine af ((aw (dn h) S0.le).trans (bz ?_));field_simp
 calc
  _≤ aa (C1* S^ (1- ((3:ℕ):ℤ))* τ^ 3)* ((C2* aa (S^ (21*(1/1000):ℝ))* (aa τ* ‖h‖ₑ)^ (21/4:ℝ))^ (4/7:ℝ) *
    (2^ (7/3- 1:ℝ)* (C3+ C3)* aa (S^ (-(89/129):ℝ)))^ (3/7:ℝ)):=by
    gcongr
    refine (hol (u:=fun x=> ‖Vh f h (L x)‖ₑ) (mu'.comp mL) (ms.add (ms.comp (dj.add_const _)))).trans ?_
    gcongr
    ·exact a2.trans (by gcongr)
    ·exact a1
  _= aa (C1* S^ (1- ((3:ℕ):ℤ))* τ^ 3)* aa (τ^ 3* S^ (21*(1/1000)*(4/7):ℝ)* S^ (-(89/129)*(3/7):ℝ))* (C2^ (4/7:ℝ)* (2^ (7/3- 1:ℝ)* (C3+ C3))^ (3/7:ℝ))* ‖h‖ₑ^ 3:=by
    have q:(0:ℝ)≤ 4/7:=by norm_num
    have q':(0:ℝ)≤ 3/7:=by norm_num
    have e (a d:ℝ) (ha:0≤ a) (hd:0≤ d):aa (τ^ 3* a* d)= aa τ^ 3* aa a* aa d:=by
     rw [ENNReal.ofReal_mul' hd,ENNReal.ofReal_mul' ha,bG τ0.le]
    rw [e _ _ (by positivity) (by positivity),ak _ _ q,ak _ _ q,pwh,ak _ (aa _) q',ao (by positivity) q,
     ao (by positivity) q',← bk S0.le,← bk S0.le,cO]
    ring
  _≤ aa (|C1| * c^ 6* S^ (-(1/100):ℝ))* (C2^ (4/7:ℝ)* (2^ (7/3- 1:ℝ)* (C3+ C3))^ (3/7:ℝ))* ‖h‖ₑ^ 3:=by
    gcongr ?_* _* _
    rw [aL C1,ENNReal.ofReal_mul' (by positivity),aL |C1|,ad (al _),aL,← ad (by positivity)]
    refine bP (af (ch _)) (af ?_)
    have e6:(S^ (20/53:ℝ))^ 3= S^ (60/53:ℝ):=by rw [← aQ,← bk S0.le];norm_num
    have e2:S^ (1- ((3:ℕ):ℤ))= S^ (-2:ℝ):=by rw [← rpow_intCast];norm_num
    rw [hτ,cO,e6,e2]
    calc
     _= c^ 6* (S^ (-2:ℝ)* S^ (60/53:ℝ)* S^ (60/53:ℝ)* S^ (21*(1/1000)*(4/7):ℝ)* S^ (-(89/129)*(3/7):ℝ)):=by ring
     _≤ _:=by
       rw [← bM S0,← bM S0,← bM S0,← bM S0]
       exact aw (a9 S1 (by norm_num)) (by positivity)
  _= _:=by rw [ad (by positivity)];ring
def Wt (f:ℝ→ ℝ→ ℝ) (h:Pl) (q:Pl × ℝ):ℝ≥0∞:=aa (A f q.1 q.2+ A f (q.1+ h) q.2)
def lam (f:ℝ→ ℝ→ ℝ) (h:Pl) (B:Set Pl):dr (Pl × ℝ):=((aE.restrict B).prod (aE.restrict (Ico 0 π))).withDensity (Wt f h)
instance (f:ℝ→ ℝ→ ℝ) (h:Pl) (B:Set Pl):SFinite (lam f h B):=by unfold lam;infer_instance
def mWt (f:ℝ→ ℝ→ ℝ) (h z:Pl):ℝ≥0∞:=aa (M f z)+ aa (M f (z+ h))
lemma Wt_m {f:ℝ→ ℝ→ ℝ} (hf:LL f) (h:Pl):Measurable (Wt f h):=by
 have a:=(A_c8 hf).measurable
 have b:Measurable fun q:Pl × ℝ=> ((q.1+ h,q.2):Pl × ℝ):=by fun_prop
 exact (a.add (a.comp b)).ennreal_ofReal
lemma mWt_m {f:ℝ→ ℝ→ ℝ} (hf:LL f) (h:Pl):Measurable (mWt f h):=by
 have:=(M_c hf).measurable;unfold mWt;fun_prop
lemma mW_l {f:ℝ→ ℝ→ ℝ} (hf:LL f) (h z:Pl):∫⁻ t in Ico 0 π,Wt f h (z,t)= mWt f h z:=by
 rw [mWt,M_l hf,M_l hf,← aK (LL.Ac hf z).measurable.ennreal_ofReal]
 exact aB fun t=> aR (A_nn hf z t) (A_nn hf _ t)
lemma lam_l {f:ℝ→ ℝ→ ℝ} (hf:LL f) (h:Pl) (B:Set Pl) {G:Pl × ℝ→ ℝ≥0∞} (hG:Measurable G) :
  ∫⁻ q,G q ∂(lam f h B)= ∫⁻ y in B,∫⁻ t in Ico 0 π,Wt f h (y,t)* G (y,t):=by
 rw [lam,lintegral_withDensity_eq_lintegral_mul _ (Wt_m hf h) hG,lintegral_prod _ ((Wt_m hf h).mul hG).aemeasurable];rfl
lemma nVe (t s:ℝ) (y:Pl):ap ℝ (y+ s• eV t) (nV t)= ap ℝ y (nV t):=by rw [inner_add_left,cA,inn_e];simp
lemma inv0 {f:ℝ→ ℝ→ ℝ} (hf:LL f) (h:Pl) {g:Pl→ ℝ≥0∞} (hg:Measurable g) (s:ℝ) :
  ∫⁻ q,g (q.1+ s• eV q.2) ∂(lam f h univ)= ∫⁻ z,mWt f h z* g z:=by
 have mm:Measurable fun q:Pl × ℝ=> q.1+ s• eV q.2:=(cF.add ((eV_c.comp bt).const_smul s)).measurable
 have mWt':=Wt_m hf h
 have hgm:Measurable fun q:Pl × ℝ=> g (q.1+ s• eV q.2):=hg.comp mm
 rw [lam_l hf h _ hgm,Measure.restrict_univ,bA (mWt'.mul (hg.comp mm)).aemeasurable]
 have e:∀ t,∫⁻ y,Wt f h (y,t)* g (y+ s• eV t)= ∫⁻ y,Wt f h (y,t)* g y:=fun t=> by
  rw [← lintegral_add_right_eq_self (fun y=> Wt f h (y,t)* g y) (s• eV t)]
  refine aB fun y=> ?_
  have:Wt f h (y+ s• eV t,t)= Wt f h (y,t):=by
   simp only [Wt,A];rw [nVe,show y+ s• eV t+ h= y+ h+ s• eV t by abel,nVe]
  rw [this]
 simp_rw [e]
 have m2:Measurable fun q:Pl × ℝ=> Wt f h q* g q.1:=mWt'.mul (hg.comp bh)
 rw [← bA (f:=fun y t=> Wt f h (y,t)* g y) m2.aemeasurable]
 refine aB fun y=> ?_
 have m3:Measurable fun t=> Wt f h (y,t):=mWt'.comp measurable_prodMk_left
 rw [bl _ m3,mW_l hf]
lemma lam_mono (f:ℝ→ ℝ→ ℝ) (h:Pl) (B:Set Pl):lam f h B≤ lam f h univ:=by
 have h0:=Measure.prod_mono (Measure.restrict_mono (subset_univ B) (le_refl (aE:dr Pl))) (le_refl ((aE:dr ℝ).restrict (Ico 0 π)))
 refine Measure.le_iff.2 fun s hs=> ?_
 unfold lam;rw [withDensity_apply _ hs,withDensity_apply _ hs]
 exact lintegral_mono' (Measure.restrict_mono bJ h0) bJ
lemma lam_ae (f:ℝ→ ℝ→ ℝ) (h:Pl) {B:Set Pl} (hB:MeasurableSet B):∀ᵐ q ∂(lam f h B),q.1∈ B:=by
 refine (withDensity_absolutelyContinuous _ _).ae_le ?_
 have:∀ᵐ x ∂(aE.restrict B),x∈ B:=bK hB
 exact Measure.quasiMeasurePreserving_fst.ae this
lemma inv1 {f:ℝ→ ℝ→ ℝ} (hf:LL f) (h:Pl) {g:Pl→ ℝ≥0∞} (hg:Measurable g) {s:ℝ} (hs:|s| ≤ 1) :
  ∫⁻ q,g (q.1+ s• eV q.2) ∂(lam f h (ac 0 4))≤ ∫⁻ z in ac 0 5,mWt f h z* g z:=by
 have m5:MeasurableSet (ac (0:Pl) 5):=aA
 calc
  _≤ ∫⁻ q,(ac (0:Pl) 5).indicator g (q.1+ s• eV q.2) ∂(lam f h (ac 0 4)):=by
    refine lintegral_mono_ae ?_
    filter_upwards [lam_ae f h aA] with q hq
    rw [ag]
    rw [az] at hq ⊢
    have:=cQ q.1 (s• eV q.2);rw [bR,n_e,bW,aP] at this;linarith
  _≤ ∫⁻ q,(ac (0:Pl) 5).indicator g (q.1+ s• eV q.2) ∂(lam f h univ):=lintegral_mono' (lam_mono f h _) bJ
  _= _:=by
    rw [inv0 hf h (hg.indicator m5),← aM m5]
    refine aB fun z=> ?_
    by_cases hz:z∈ ac (0:Pl) 5
    ·rw [ag hz,ag hz]
    ·rw [ai hz,ai hz,mul_zero]
lemma mW_lp (H:Hyp (53/10)) (ρ:ℝ) {e:ℝ} (e0:1≤ e) (e1:e≤ 53/10):∃ C:ℝ≥0,∀ f,LL1 f→ Norm1 f→ ∀ h:Pl,‖h‖≤ 1/8 →
  ∫⁻ z in ac 0 ρ,mWt f h z^ e≤ C:=by
 obtain ⟨C,hC⟩:=Mle H (ρ+ 1) (by linarith) e1
 refine ⟨(2^ (e- 1)* (C+ C):ℝ≥0∞).toNNReal,fun f hf hn h hh=> ?_⟩
 rw [aZ (by finiteness)]
 exact adB e0 (M_c hf.toLL).measurable.ennreal_ofReal h (by linarith) (hC f hf hn)
lemma KJ3 {α:Type*} [MeasurableSpace α] (μ:dr α) {k u:α→ ℝ≥0∞} (hk:AEMeasurable k μ) (hu:AEMeasurable u μ) :
  (∫⁻ x,k x* u x ∂μ)^ 3≤ (∫⁻ x,k x ∂μ)^ 2* ∫⁻ x,k x* u x^ 3 ∂μ:=by
 have:=KJ μ hk hu (r:=3) (by norm_num)
 rw [show (3:ℝ)- 1= (2:ℕ) by norm_num,show (3:ℝ)= (3:ℕ) by norm_num] at this
 simpa only [bx] using this
lemma TK {α:Type*} [MeasurableSpace α] (l:dr α) [SFinite l] (σ:dr ℝ) [SFinite σ] {k:ℝ→ ℝ≥0∞} {X:α→ ℝ→ ℝ≥0∞} (hk:Measurable k) (hX:Measurable (bF X)) :
  ∫⁻ q,(∫⁻ s,k s* X q s ∂σ)^ 3 ∂l≤ (∫⁻ s,k s ∂σ)^ 2* ∫⁻ s,k s* ∫⁻ q,X q s^ 3 ∂l ∂σ:=by
 have:=JT l σ hk hX (r:=3) (by norm_num)
 rw [show (3:ℝ)- 1= (2:ℕ) by norm_num,show (3:ℝ)= (3:ℕ) by norm_num] at this
 simpa only [bx] using this
lemma c3 (a b c:ℝ≥0∞):(a+ b+ c)^ 3≤ 27* (a^ 3+ b^ 3+ c^ 3):=by
 have:a+ b+ c≤ 3* max a (max b c):=by
  calc
   _≤ max a (max b c)+ max a (max b c)+ max a (max b c):=by gcongr<;>simp
   _= _:=by ring
 calc
  _≤ (3* max a (max b c))^ 3:=by gcongr
  _= 27* (max a (max b c))^ 3:=by rw [cO];norm_num
  _≤ _:=by
    gcongr
    rcases max_choice a (max b c) with h | h<;>rw [h]
    ·rw [add_assoc];exact dl
    rcases max_choice b c with h | h<;>rw [h]
    ·rw [add_right_comm];exact df
    ·exact df
def Os (V:Pl→ ℝ) (s:ℝ) (z:Pl):ℝ≥0∞:=∫⁻ w in ac 0 2,‖V (z+ s• w)- V z‖ₑ
lemma Os_m1 {V:Pl→ ℝ} (hV:Measurable V) (s:ℝ):Measurable (Os V s):=by
 have:Measurable fun q:Pl × Pl=> ‖V (q.1+ s• q.2)- V q.1‖ₑ:=by fun_prop
 exact this.lintegral_prod_right'
lemma vB1:1≤ aE (ac (0:Pl) 1):=by
 rw [EuclideanSpace.volume_closedBall_fin_two];simp only [ENNReal.ofReal_one,one_pow,dh]
 exact ENNReal.one_le_ofReal.2 (by linarith [pi_gt_three])
lemma osc3 {V:Pl→ ℝ} (hV:Measurable V) (y e:Pl) (he:‖e‖≤ 1) (s:ℝ) :
  ‖V (y+ s• e)- V (y- s• e)‖ₑ≤ Os V s (y+ s• e)+ Os V s (y+ (-s)• e)+ 2* Os V s (y+ (0:ℝ)• e):=by
 have half1:∀ e:Pl,‖e‖≤ 1→ ‖V (y+ s• e)- V y‖ₑ≤ Os V s (y+ s• e)+ Os V s y:=by
  intro e he
  calc
   _≤ ‖V (y+ s• e)- V y‖ₑ* aE (ac (0:Pl) 1):=le_mul_of_one_le_right du vB1
   _= ∫⁻ w in ac (0:Pl) 1,‖V (y+ s• e)- V y‖ₑ:=(bB _ _).symm
   _≤ ∫⁻ w in ac (0:Pl) 1,(‖V (y+ s• e+ s• w)- V (y+ s• e)‖ₑ+ ‖V (y+ s• (w+ e))- V y‖ₑ):=by
     refine ah fun w=> ?_
     rw [show V (y+ s• e)- V y= V (y+ s• (w+ e))- V y- (V (y+ s• e+ s• w)- V (y+ s• e)) by rw [smul_add,add_right_comm,add_assoc];ring]
     exact enorm_sub_le.trans (add_comm _ _).le
   _≤ _:=by
     rw [aK (by fun_prop)]
     exact bu (bi (aG one_le_two)) (sh_le (fun w=> ‖V (y+ s• w)- V y‖ₑ) e (by linarith))
 rw [show V (y+ s• e)- V (y- s• e)= (V (y+ s• e)- V y)- (V (y+ s• -e)- V y) by rw [smul_neg,← sub_eq_add_neg];ring]
 refine enorm_sub_le.trans ((bu (half1 e he) (half1 (-e) (by simpa using he))).trans (bz ?_))
 rw [neg_smul,smul_neg,zero_smul,add_zero];ring
lemma Os_q (H:Hyp (53/10)) (H':Stage (89/100)):∃ C:ℝ≥0,∀ f,LL1 f→ Norm1 f→ ∀ h:Pl,h≠ 0→ ‖h‖≤ 1/8→ ∀ s:ℝ,0< s→ s≤ 1 →
  ∫⁻ z in ac 0 5,Os (Vh f h) s z^ (21/4:ℝ)≤ C* aa (s^ (89/21200:ℝ))* ‖h‖ₑ^ (21/4:ℝ):=by
 obtain ⟨C,hC⟩:=H6c H H' 5 (by norm_num) (by norm_num) 20 (by norm_num)
 set v:=aE (ac (0:Pl) 2)
 have hv:v≠ ⊤:=c5.ne
 refine ⟨(v^ (21/4- 1:ℝ)* v* C* aa (2^ (89/21200:ℝ))).toNNReal,fun f hf hn h h0 h1 s s0 s2=> ?_⟩
 rw [aZ (by finiteness)]
 have mV:=Vh_m hf.toLL h0
 have J:=JT (aE.restrict (ac (0:Pl) 5)) (aE.restrict (ac (0:Pl) 2)) (k:=fun _=> 1) (X:=fun z w=> ‖Vh f h (z+ s• w)- Vh f h z‖ₑ)
  an (by simp only [Function.uncurry_def];fun_prop) (r:=21/4) (by norm_num)
 simp only [dh,bB] at J
 refine J.trans ?_
 calc
  _≤ v^ (21/4- 1:ℝ)* ∫⁻ w in ac (0:Pl) 2,C* aa (2^ (89/21200:ℝ)* s^ (89/21200:ℝ))* ‖h‖ₑ^ (21/4:ℝ):=by
    refine ax (bb aA fun w hw=> ?_) _
    have n:‖s• w‖≤ 2* s:=by rw [bR,aY s0.le,bS];exact aC (az.1 hw) s0.le
    refine (hC f hf hn _ chi_CC h (s• w) h0 h1 (by linarith)).trans ?_
    rw [← ck dk s0.le];gcongr
  _= _:=by rw [bB,ad (by positivity)];ring
lemma Os3 (H:Hyp (53/10)) (H':Stage (89/100)):∃ C:ℝ≥0,∀ f,LL1 f→ Norm1 f→ ∀ h:Pl,h≠ 0→ ‖h‖≤ 1/8→ ∀ s s':ℝ,0< s→ s≤ 1→ |s'| ≤ 1 →
  ∫⁻ q,Os (Vh f h) s (q.1+ s'• eV q.2)^ 3 ∂(lam f h (ac 0 4))≤ C* aa (s^ (89/37100:ℝ))* ‖h‖ₑ^ 3:=by
 obtain ⟨C1,k1⟩:=Os_q H H'
 obtain ⟨C2,k2⟩:=mW_lp H 5 (e:=7/3) (by norm_num) (by norm_num)
 refine ⟨C1^ (4/7:ℝ)* C2^ (3/7:ℝ),fun f hf hn h h0 h1 s s' s0 s2 hs'=> ?_⟩
 have mO1:Measurable (Os (Vh f h) s):=Os_m1 (Vh_m hf.toLL h0) s
 refine (inv1 hf.toLL h (mO1.pow_const 3) hs').trans ?_
 simp_rw [bS (mWt f h _)]
 refine (hol mO1 (mWt_m hf.toLL h)).trans ?_
 calc
  _≤ (C1* aa (s^ (89/21200:ℝ))* ‖h‖ₑ^ (21/4:ℝ))^ (4/7:ℝ)* C2^ (3/7:ℝ):=
    bP (a8 (k1 f hf hn h h0 h1 s s0 s2) (by norm_num)) (a8 (k2 f hf hn h h1) (by norm_num))
  _= _:=by
    rw [ak _ _ (by norm_num),ak _ _ (by norm_num),pwh,ao (by positivity) (by norm_num),← bk s0.le,
     show (89/21200*(4/7):ℝ)= 89/37100 by norm_num,ENNReal.coe_mul,da _ (by norm_num),da _ (by norm_num)];ring
lemma df3 (H:Hyp (53/10)) (H':Stage (89/100)):∃ C:ℝ≥0,∀ f,LL1 f→ Norm1 f→ ∀ h:Pl,h≠ 0→ ‖h‖≤ 1/8→ ∀ s:ℝ,0< s→ s≤ 1 →
  ∫⁻ q,‖Vh f h (q.1+ s• eV q.2)- Vh f h (q.1- s• eV q.2)‖ₑ^ 3 ∂(lam f h (ac 0 4))≤ C* aa (s^ (89/37100:ℝ))* ‖h‖ₑ^ 3:=by
 obtain ⟨C,k⟩:=Os3 H H'
 refine ⟨27* (C+ C+ 2^ 3* C),fun f hf hn h h0 h1 s s0 s1=> ?_⟩
 have me:Measurable eV:=eV_c.measurable
 let O (b:ℝ) (q:Pl × ℝ):=Os (Vh f h) s (q.1+ b• eV q.2)
 have mo:∀ b:ℝ,Measurable (O b):=fun b=> (Os_m1 (Vh_m hf.toLL h0) s).comp (by fun_prop:Measurable fun q:Pl × ℝ=> q.1+ b• eV q.2)
 have m1:=mo s;have m2:=mo (-s);have m3:=mo 0
 calc
  _≤ ∫⁻ q,27* (O s q^ 3+ O (-s) q^ 3+ 2^ 3* O 0 q^ 3) ∂(lam f h (ac 0 4)):=by
    refine ah fun q=> (bY du (osc3 (Vh_m hf.toLL h0) q.1 (eV q.2) (n_e _).le s) 3).trans ((c3 _ _ _).trans (bz ?_))
    rw [cO]
  _≤ 27* (C* aa (s^ (89/37100:ℝ))* ‖h‖ₑ^ 3+ C* aa (s^ (89/37100:ℝ))* ‖h‖ₑ^ 3+ 2^ 3* (C* aa (s^ (89/37100:ℝ))* ‖h‖ₑ^ 3)):=by
    rw [ay _ (by fun_prop),aK (by fun_prop),aK (by fun_prop),ay _ (by fun_prop)]
    exact ax (bu (bu (k f hf hn h h0 h1 s s s0 s1 (by rwa [aI s0])) (k f hf hn h h0 h1 s (-s) s0 s1 (by rwa [dC,aI s0]))) (ax (k f hf hn h h0 h1 s 0 s0 s1 (by simp)) _)) _
  _= _:=by push_cast;ring
lemma H6n (H:Hyp (53/10)) (H':Stage (89/100)):∃ C:ℝ≥0,∀ f,LL1 f→ Norm1 f→ ∀ h:Pl,h≠ 0→ ‖h‖≤ 1/8 →
  ∫⁻ q,(∫⁻ s in Ioc (0:ℝ) 1,aa (|Vh f h (q.1+ s• eV q.2)- Vh f h (q.1- s• eV q.2)| / s))^ 3 ∂(lam f h (ac 0 4))≤ C* ‖h‖ₑ^ 3:=by
 obtain ⟨C,hC⟩:=df3 H H'
 set g:ℝ:=89/111300 with hg
 set I:=∫⁻ s in Ioc (0:ℝ) 1,aa (s^ (g- 1)) with hI
 have It:I ≠ ⊤:=by
  have h2:=(cC (a:=0) (b:=1) (r:=g- 1) (by norm_num [hg])).1.2
  unfold HasFiniteIntegral at h2
  refine ((ah fun s=> ?_).trans_lt h2).ne
  rw [← cl];exact af (ch _)
 refine ⟨(I ^ 2* (I * C)).toNNReal,fun f hf hn h h0 h1=> ?_⟩
 rw [aZ (by finiteness)]
 have mV:Measurable (Vh f h):=Vh_m hf.toLL h0
 have me:Measurable eV:=eV_c.measurable
 let k:ℝ→ ℝ≥0∞:=fun s=> aa (s^ (g- 1))
 let X:Pl × ℝ→ ℝ→ ℝ≥0∞:=fun q s=> ‖Vh f h (q.1+ s• eV q.2)- Vh f h (q.1- s• eV q.2)‖ₑ* aa (s^ (-g))
 have mk:Measurable k:=by fun_prop
 have mD:Measurable fun z:(Pl × ℝ) × ℝ=> ‖Vh f h (z.1.1+ z.2• eV z.1.2)- Vh f h (z.1.1- z.2• eV z.1.2)‖ₑ:=by fun_prop
 have mX:Measurable (bF X):=mD.mul (by fun_prop)
 have e1:∀ q:Pl × ℝ,∫⁻ s in Ioc (0:ℝ) 1,aa (|Vh f h (q.1+ s• eV q.2)- Vh f h (q.1- s• eV q.2)| / s)= ∫⁻ s in Ioc (0:ℝ) 1,k s* X q s:=fun q=> by
  refine cG cn fun s hs=> ?_
  simp only [k,X]
  rw [← cl,aP,bO,← ad (cN hs.1.le _),← ad (al _),← bM hs.1,show g- 1+ -g= -1 by ring,rpow_neg_one];rfl
 simp_rw [e1]
 refine (TK _ (aE.restrict (Ioc 0 1)) mk mX).trans ?_
 have e2:∀ s∈ Ioc (0:ℝ) 1,k s* ∫⁻ q,X q s^ 3 ∂(lam f h (ac 0 4))≤ k s* (C* ‖h‖ₑ^ 3):=by
  intro s hs
  refine ax ?_ _
  have s0:=hs.1
  have e3:aa (s^ (-g))^ 3= aa (s^ (-(89/37100):ℝ)):=by
   rw [← bG (cN s0.le _),← aQ,← bk s0.le];norm_num [hg]
  simp only [X,cO,e3]
  rw [lintegral_mul_const' _ _ au]
  calc
   _≤ C* aa (s^ (89/37100:ℝ))* ‖h‖ₑ^ 3* aa (s^ (-(89/37100):ℝ)):=mul_le_mul_left (hC f hf hn h h0 h1 s s0 hs.2) _
   _= C* ‖h‖ₑ^ 3* (aa (s^ (89/37100:ℝ))* aa (s^ (-(89/37100):ℝ))):=by ring
   _= _:=by rw [← ad (cN s0.le _),← bM s0];simp
 calc
  _≤ I ^ 2* ∫⁻ s in Ioc (0:ℝ) 1,k s* (C* ‖h‖ₑ^ 3):=ax (bb cn e2) _
  _= _:=by rw [bl _ mk];ring
lemma cube {V m:Pl→ ℝ≥0∞} (hV:Measurable V) (hm:Measurable m) (E:Set Pl) {a c d:ℝ≥0∞} (h1:∫⁻ z in E,V z^ (21/4:ℝ)≤ a* d^ (21/4:ℝ)) (h2:∫⁻ z in E,m z^ (7/3:ℝ)≤ c) :
  ∫⁻ z in E,m z* V z^ 3≤ a^ (4/7:ℝ)* c^ (3/7:ℝ)* d^ 3:=by
 simp_rw [bS (m _)]
 refine (hol hV hm).trans ?_
 calc
  _≤ (a* d^ (21/4:ℝ))^ (4/7:ℝ)* c^ (3/7:ℝ):=bP (a8 h1 (by norm_num)) (a8 h2 (by norm_num))
  _= _:=by rw [ak _ _ (by norm_num),pwh];ring
def km (s:ℝ):ℝ≥0∞:=aa (min 1 (s^ (-2:ℤ)))
lemma km_m:Measurable km:=by unfold km;fun_prop
lemma km_i:∫⁻ s,km s≠ ⊤:=by
 have h:=(integrable_inv_one_add_sq.const_mul 2).2
 unfold HasFiniteIntegral at h
 refine ((ah fun s=> ?_).trans_lt h).ne
 rw [← cl];refine af (bD ?_ (ch _))
 have h1:0< 1+ s^ 2:=by positivity
 change _≤ 2* (1+ s^ 2)⁻¹
 rw [← dK,cx h1]
 rcases le_total (s^ 2) 1 with h2 | h2
 ·calc
   _≤ 1* (1+ s^ 2):=by gcongr;exact min_le_left _ _
   _≤ 2:=by linarith
 ·have h3:0< s^ 2:=by linarith
  calc
   _≤ s^ (-2:ℤ)* (1+ s^ 2):=by gcongr;exact min_le_right _ _
   _= (s^ 2)⁻¹+ 1:=by rw [mul_add,bW,show s^ (-2:ℤ)= (s^ 2)⁻¹ by rw [zpow_neg];norm_cast,inv_mul_cancel₀ h3.ne']
   _≤ 2:=by have:=inv_le_one_of_one_le₀ h2;linarith
lemma ind3 {E:Set Pl} (hE:MeasurableSet E) (m V:Pl→ ℝ≥0∞):∫⁻ z,m z* E.indicator V z^ 3= ∫⁻ z in E,m z* V z^ 3:=by
 rw [← aM hE];refine aB fun z=> ?_
 by_cases hz:z∈ E<;>simp [hz]
lemma lineK {f:ℝ→ ℝ→ ℝ} (hf:LL f) (h:Pl) (B:Set Pl) {V:Pl→ ℝ≥0∞} (hV:Measurable V) :
  ∫⁻ q,(∫⁻ s,km s* V (q.1+ s• eV q.2))^ 3 ∂(lam f h B)≤ (∫⁻ s,km s)^ 3* ∫⁻ z,mWt f h z* V z^ 3:=by
 have me:Measurable eV:=eV_c.measurable
 refine (TK (lam f h B) aE (X:=fun (q:Pl × ℝ) s=> V (q.1+ s• eV q.2)) km_m (by simp only [Function.uncurry_def];fun_prop)).trans ?_
 calc
  _≤ (∫⁻ s,km s)^ 2* ∫⁻ s,km s* ∫⁻ z,mWt f h z* V z^ 3:=by
    refine ax (ah fun s=> ax ?_ _) _
    exact (lintegral_mono' (lam_mono f h B) bJ).trans (bz (inv0 hf h (hV.pow_const 3) s))
  _= _:=by rw [bl _ km_m];ring
lemma ser3 {η:ℝ} (h0:0< η) (F:ℕ→ ℝ≥0∞):(∑' i,F i)^ 3≤ (∑' i,aa (η^ i))^ 2* ∑' i,aa (((η^ i)^ 2)⁻¹)* F i^ 3:=by
 have:=KJ3 (Measure.count:dr ℕ) (k:=fun i=> aa (η^ i)) (u:=fun i=> aa ((η^ i)⁻¹)* F i) (by fun_prop) (by fun_prop)
 simp only [lintegral_count] at this
 convert this using 3
 ·ext i;rw [← aL,← ad (by positivity),mul_inv_cancel₀ (by positivity)];simp
 ·ext i;rw [cO,← aL,← bG (by positivity),← ad (by positivity)];congr 2;field_simp
lemma toL2 {f:ℝ→ ℝ→ ℝ} (hf:LL f) (h:Pl) {B:Set Pl} (hB:MeasurableSet B) {G:Pl × ℝ→ ℝ≥0∞} (hG:Measurable G) {φ:Pl→ ℝ} (hφ:Measurable φ) (h0:∀ y∈ B,0< φ y)
  (hM:∀ y∈ B,∀ t,Maj (Vh f h) y t≤ G (y,t)) {a c:ℝ≥0∞} (h1:∫⁻ y in B,mWt f h y^ (4:ℝ)* aa ((φ y^ 2)⁻¹)≤ c)
  (h2:∫⁻ y in B,aa (φ y)* ∫⁻ t in Ico 0 π,Wt f h (y,t)* G (y,t)^ 3≤ a* ‖h‖ₑ^ 3):∫⁻ y in B,TT f h y^ 2≤ c^ (1/3:ℝ)* a^ (2/3:ℝ)* ‖h‖ₑ^ 2:=by
 have q:(0:ℝ)≤ 2/3:=by norm_num
 have q':(0:ℝ)≤ 1/3:=by norm_num
 have e:∀ a:ℝ≥0∞,a^ 2= (a^ 3)^ (2/3:ℝ):=fun a=> by rw [← bx a 3,← bV,← bx];norm_num
 have mw:=Wt_m hf h
 have mm:=mWt_m hf h
 set J:Pl→ ℝ≥0∞:=fun y=> ∫⁻ t in Ico 0 π,Wt f h (y,t)* G (y,t)^ 3 with hJ
 have mJ:Measurable J:=cU (f:=fun q:Pl × ℝ=> Wt f h q* G q^ 3) (mw.mul (hG.pow_const 3))
 have hc:(3:ℝ).HolderConjugate (3/2):=by rw [Real.holderConjugate_iff];norm_num
 have H:=ENNReal.lintegral_mul_le_Lp_mul_Lq (aE.restrict B) hc (f:=fun y=> (mWt f h y^ (4:ℝ)* aa ((φ y^ 2)⁻¹))^ (1/3:ℝ)) (g:=fun y=> (aa (φ y)* J y)^ (2/3:ℝ)) (by fun_prop) (by fun_prop)
 simp_rw [← bV] at H
 norm_num at H
 refine bD (bb hB fun y hy=> ?_) (H.trans ?_)
 swap
 ·rw [e ‖h‖ₑ,aL,← ak _ _ q]
  exact bP (a8 (by simpa using h1) q') (a8 h2 q)
 have p:=h0 y hy
 have k:TT f h y^ 3≤ mWt f h y^ 2* J y:=by
  refine (bY du (ah fun t=> ax (hM y hy t) _:TT f h y≤ ∫⁻ t in Ico 0 π,Wt f h (y,t)* G (y,t)) 3).trans ?_
  have:=KJ3 (aE.restrict (Ico 0 π)) (k:=fun t=> Wt f h (y,t)) (u:=fun t=> G (y,t)) (mw.comp measurable_prodMk_left).aemeasurable (hG.comp measurable_prodMk_left).aemeasurable
  rwa [mW_l hf] at this
 rw [e]
 refine (a8 k (by norm_num)).trans (bz ?_)
 have c':aa ((φ y^ 2)⁻¹)^ (1/3:ℝ)* aa (φ y)^ (2/3:ℝ)= 1:=by
  rw [ao (by positivity) q',ao p.le q,← ad (by positivity),← aQ,← di p.le,← bk p.le,← bM p];norm_num
 rw [ak _ _ q,ak _ _ q',ak _ _ q]
 have d:(mWt f h y^ 2)^ (2/3:ℝ)= (mWt f h y^ 4)^ (1/3:ℝ):=by rw [← bx,← bx,← bV,← bV];norm_num
 rw [d]
 calc
  _= (mWt f h y^ 4)^ (1/3:ℝ)* J y^ (2/3:ℝ)* 1:=by rw [bW]
  _= _:=by rw [← c'];ring
lemma frames (H:Hyp (53/10)):∃ b S₀ R:ℝ,0< b∧ 1≤ S₀∧ ∀ f,LL1 f→ Norm1 f→ ∃ L:ℕ→ (Pl ≃L[ℝ] Pl),
  (∀ i,FR (L i) (S₀* 2^ i)∧ Norm1 (pull (L i) f))∧ (∀ i x,‖(L i).symm x‖≤ b/ 16* ‖x‖)∧ (∀ z,∃ i,‖(L i).symm z‖≤ 1) ∧
  (∀ i z,‖(L i).symm z‖> 1→ ‖(L (i+1)).symm z‖≤ 1→ b≤ ‖(L (i+1)).symm z‖)∧ ∀ x,‖L 0 x‖≤ R* ‖x‖:=by
 obtain ⟨C4,k4⟩:=wp6_ecc (p:=53/10) (by norm_num) (by norm_num) H
 obtain ⟨K,hK⟩:=ecc1 H
 obtain ⟨b,C,b0,C0,k⟩:=wp6_cover (p:=53/10) (by norm_num) (by norm_num) H
 obtain ⟨S₀,h1,S1,h2⟩:=k K
 refine ⟨b,S₀,C4* S₀^ (1+ 2/(53/10):ℝ),b0,S1,fun f hf hn=> ?_⟩
 obtain ⟨L,a1,a2,-,a4,a5⟩:=h2 f hf hn
 have T1:∀ i:ℕ,S₀≤ S₀* 2^ i:=fun i=> le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by norm_num))
 have S0:∀ i:ℕ,0< S₀* 2^ i:=fun i=> by positivity
 refine ⟨L,fun i=> ⟨⟨S1.trans (T1 i),(a1 i).1,hK f hf hn (L i) _ (S1.trans (T1 i)) (h1.le.trans (T1 i)) (a1 i).1 (a1 i).2⟩,(a1 i).2⟩,a2,fun z=> ?_,a5,fun x=> ?_⟩
 ·obtain ⟨i,hi⟩:=grow S1 C0 ‖z‖
  obtain ⟨x,hx,rfl⟩:=a4 i (az.2 hi)
  exact ⟨i,by simpa using hx⟩
 ·have:=(k4 f hf hn (L 0) _ (S1.trans (T1 0)) (a1 0).1 (a1 0).2 x).1
  simpa using this
lemma A0 (H:Hyp (53/10)) (H':Stage (89/100)) (S R:ℝ):∃ C:ℝ≥0,∀ f,LL1 f→ Norm1 f→ ∀ L:Pl ≃L[ℝ] Pl,FR L S→ Norm1 (pull L f)→ (∀ x,‖L x‖≤ R* ‖x‖) →
  ∀ h:Pl,h≠ 0→ ‖h‖≤ 1/8→ ∫⁻ z in L '' ac 0 1,mWt f h z* ‖Vh f h z‖ₑ^ 3≤ C* ‖h‖ₑ^ 3:=by
 obtain ⟨C1,k1⟩:=wp8_H4 H H' one_pos bJ
 obtain ⟨C2,k2⟩:=mW_lp H R (e:=7/3) (by norm_num) (by norm_num)
 let a:ℝ≥0∞:=aa (S^ 2)* (C1* aa (S^ (21*1:ℝ))* aa S^ (21/4:ℝ))
 have ha:a≠ ⊤:=by finiteness
 refine ⟨(a^ (4/7:ℝ)* C2^ (3/7:ℝ)).toNNReal,fun f hf hn L hL hn' hR h h0 h1=> ?_⟩
 rw [aZ (by finiteness)]
 have S1:=hL.one
 have mV:=(Vh_m hf.toLL h0).enorm
 refine cube mV (mWt_m hf.toLL h) _ ?_ ?_
 ·rw [lin_cov L _ (mV.pow_const _) _ aA,hL.det,aI (by positivity)]
  simp only [a];rw [aL]
  refine ax ((k1 f hf hn L S hL hn' h h0 h1).trans ?_) _
  rw [aL _ (aa S^ (21/4:ℝ)),← ak _ _ (by norm_num:(0:ℝ)≤ 21/4)]
  gcongr
  rw [← cl,← cl];exact af (hL.inv h)
 ·refine (bi ?_).trans (k2 f hf hn h h1)
  rintro _ ⟨x,hx,rfl⟩
  rw [az] at hx ⊢
  refine (hR x).trans ?_
  have hR0:0≤ R:=by have:=(aJ _).trans (hR (eV 0));rwa [n_e,bW] at this
  exact mul_le_of_le_one_right hR0 hx
def Ei (L:ℕ→ (Pl ≃L[ℝ] Pl)) (i:ℕ):Set Pl:={z | 1< ‖(L i).symm z‖∧ ‖(L (i+1)).symm z‖≤ 1}
def Fi (V:Pl→ ℝ) (E:Set Pl) (q:Pl × ℝ):ℝ≥0∞:=∫⁻ s:ℝ,E.indicator (fun z=> ‖V z‖ₑ) (q.1+ s• eV q.2)* aa (s^ (-2:ℤ))
lemma Ei_m (L:ℕ→ (Pl ≃L[ℝ] Pl)) (i:ℕ):MeasurableSet (Ei L i):=
 (measurableSet_lt an (L i).symm.continuous.norm.measurable).inter (bq (L (i+1)).symm.continuous.norm.measurable an)
lemma Fi_m {V:Pl→ ℝ} (hV:Measurable V) {E:Set Pl} (hE:MeasurableSet E):Measurable (Fi V E):=by
 have me:Measurable eV:=eV_c.measurable
 have a:Measurable fun z:(Pl × ℝ) × ℝ=> E.indicator (fun z=> ‖V z‖ₑ) (z.1.1+ z.2• eV z.1.2):=(hV.enorm.indicator hE).comp (by fun_prop)
 have c:Measurable fun z:(Pl × ℝ) × ℝ=> aa (z.2^ (-2:ℤ)):=by fun_prop
 exact cU (a.mul c)
lemma cov_pt {V:Pl→ ℝ} (hV:Measurable V) (L:ℕ→ (Pl ≃L[ℝ] Pl)) (hL:∀ z,∃ i,‖(L i).symm z‖≤ 1) (q:Pl × ℝ) :
  ∫⁻ s:ℝ,aa (|V (q.1+ s• eV q.2)| * min 1 (s^ (-2:ℤ))) ≤
   (∫⁻ s,km s* (L 0 '' ac 0 1).indicator (fun z=> ‖V z‖ₑ) (q.1+ s• eV q.2))+ ∑' i,Fi V (Ei L i) q:=by
 have me:Measurable eV:=eV_c.measurable
 have mE:MeasurableSet (L 0 '' ac (0:Pl) 1):=((bf 0 1).image (L 0).continuous).measurableSet
 have mi:∀ i,Measurable fun s:ℝ=> (Ei L i).indicator (fun z=> ‖V z‖ₑ) (q.1+ s• eV q.2)* aa (s^ (-2:ℤ)):=fun i =>
  ((hV.enorm.indicator (Ei_m L i)).comp (by fun_prop:Measurable fun s:ℝ=> q.1+ s• eV q.2)).mul (by fun_prop)
 have m0:Measurable fun s:ℝ=> km s* (L 0 '' ac 0 1).indicator (fun z=> ‖V z‖ₑ) (q.1+ s• eV q.2):=
  km_m.mul ((hV.enorm.indicator mE).comp (by fun_prop:Measurable fun s:ℝ=> q.1+ s• eV q.2))
 unfold Fi
 rw [← lintegral_tsum fun i=> (mi i).aemeasurable,← aK m0]
 refine ah fun s=> ?_
 set z:=q.1+ s• eV q.2
 have e:aa (|V z| * min 1 (s^ (-2:ℤ)))= km s* ‖V z‖ₑ:=by rw [ad (al _),← aP,cl,bS];rfl
 rw [e]
 classical
 rcases hn:Nat.find (hL z) with _ | n
 ·have h0:=Nat.find_spec (hL z);rw [hn] at h0
  have:z∈ L 0 '' ac (0:Pl) 1:=⟨(L 0).symm z,by simpa using h0,by simp⟩
  simp only [ag this];exact dl
 ·have h0:=Nat.find_spec (hL z);rw [hn] at h0
  have h1:=Nat.find_min (hL z) (m:=n) (by omega)
  have:z∈ Ei L n:=⟨not_le.1 h1,h0⟩
  refine bD ?_ df
  refine bD ?_ (ENNReal.le_tsum n)
  simp only [ag this];rw [bS]
  exact ax (af (min_le_right _ _)) _
lemma sumF (H:Hyp (53/10)) (H':Stage (89/100)) (b:ℝ) (hb:0< b) (S₀:ℝ) (hS:1≤ S₀):∃ C:ℝ≥0,∀ f,LL1 f→ Norm1 f→ ∀ L:ℕ→ (Pl ≃L[ℝ] Pl),
  (∀ i,FR (L i) (S₀* 2^ i)∧ Norm1 (pull (L i) f))→ (∀ i x,‖(L i).symm x‖≤ b/ 16* ‖x‖)→ (∀ i z,‖(L i).symm z‖> 1→ ‖(L (i+1)).symm z‖≤ 1→ b≤ ‖(L (i+1)).symm z‖) →
  ∀ h:Pl,h≠ 0→ ‖h‖≤ 1/8→ ∫⁻ q,(∑' i,Fi (Vh f h) (Ei L i) q)^ 3 ∂(lam f h (ac 0 4))≤ C* ‖h‖ₑ^ 3:=by
 obtain ⟨C,hC⟩:=H5p H H' b hb
 set η:ℝ:=2^ (-(1/300):ℝ) with hη
 have e0:0< η:=by positivity
 have e1:η< 1:=rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
 set I:=∑' i:ℕ,aa (η^ i) with hI
 have It:I ≠ ⊤:=by
  rw [hI,← ENNReal.ofReal_tsum_of_nonneg (fun i=> by positivity) (summable_geometric_of_lt_one e0.le e1)];exact au
 refine ⟨(I ^ 2* (I * C)).toNNReal,fun f hf hn L h1 h2 h3 h h0 hh=> ?_⟩
 rw [aZ (by finiteness)]
 have mV:=Vh_m hf.toLL h0
 have mF:∀ i,Measurable (Fi (Vh f h) (Ei L i)):=fun i=> Fi_m mV (Ei_m L i)
 have t:∀ i:ℕ,aa (((η^ i)^ 2)⁻¹)* ∫⁻ q,Fi (Vh f h) (Ei L i) q^ 3 ∂(lam f h (ac 0 4))≤ aa (η^ i)* (C* ‖h‖ₑ^ 3):=by
  intro i
  have k:=hC f hf hn (L (i+1)) _ (h1 (i+1)).1 (h2 (i+1)) (h1 (i+1)).2 h h0 hh (Ei L i) (Ei_m L i) (fun z hz=> ⟨h3 i z hz.1 hz.2,hz.2⟩)
  rw [lam_l hf.toLL h _ ((mF i).pow_const 3)]
  have p:(S₀* 2^ (i+ 1))^ (-(1/100):ℝ)≤ (η^ i)^ 3:=by
   have:(η^ i)^ 3= ((2:ℝ)^ i)^ (-(1/100):ℝ):=by
    rw [hη,← aQ,← aQ,← aQ 2,← bk dk,← bk dk,← bk dk];congr 1;push_cast;ring
   rw [this]
   refine rpow_le_rpow_of_nonpos (by positivity) ?_ (by norm_num)
   calc
    (2:ℝ)^ i≤ 2^ (i+ 1):=pow_le_pow_right₀ (by norm_num) (by omega)
    _≤ _:=le_mul_of_one_le_left (by positivity) hS
  calc
   _≤ aa (((η^ i)^ 2)⁻¹)* (C* aa ((η^ i)^ 3)* ‖h‖ₑ^ 3):=by
     refine ax (k.trans ?_) _
     gcongr
   _= aa (((η^ i)^ 2)⁻¹)* aa ((η^ i)^ 3)* (C* ‖h‖ₑ^ 3):=by ring
   _= _:=by rw [← ad (by positivity)];congr 2;field_simp
 calc
  _≤ ∫⁻ q,I ^ 2* ∑' i,aa (((η^ i)^ 2)⁻¹)* Fi (Vh f h) (Ei L i) q^ 3 ∂(lam f h (ac 0 4)):=ah fun q=> ser3 e0 _
  _= I ^ 2* ∑' i,aa (((η^ i)^ 2)⁻¹)* ∫⁻ q,Fi (Vh f h) (Ei L i) q^ 3 ∂(lam f h (ac 0 4)):=by
    rw [aq _ _ (by finiteness),lintegral_tsum fun i=> (((mF i).pow_const 3).const_mul _).aemeasurable]
    congr 2;ext i;rw [aq _ _ au]
  _≤ I ^ 2* ∑' i,aa (η^ i)* (C* ‖h‖ₑ^ 3):=ax (ENNReal.tsum_le_tsum t) _
  _= _:=by rw [ENNReal.tsum_mul_right];ring
lemma TTin (H:Hyp (53/10)) (H':Stage (89/100)):∃ C:ℝ≥0,∀ f,LL1 f→ Norm1 f→ ∀ h:Pl,h≠ 0→ ‖h‖≤ 1/8 →
  ∫⁻ y in ac 0 4,TT f h y^ 2≤ C* ‖h‖ₑ^ 2:=by
 obtain ⟨b,S₀,R,b0,S1,k⟩:=frames H
 obtain ⟨C1,k1⟩:=H6n H H'
 obtain ⟨C2,k2⟩:=A0 H H' (S₀* 2^ 0) R
 obtain ⟨C3,k3⟩:=sumF H H' b b0 S₀ S1
 obtain ⟨C4,k4⟩:=mW_lp H 4 (e:=4) (by norm_num) (by norm_num)
 have hI:=km_i
 set I:=∫⁻ s,km s
 let a:ℝ≥0∞:=27* (C1+ I ^ 3* C2+ C3)
 have ha:a≠ ⊤:=by finiteness
 refine ⟨(C4^ (1/3:ℝ)* a^ (2/3:ℝ)).toNNReal,fun f hf hn h h0 h1=> ?_⟩
 rw [aZ (by finiteness)]
 obtain ⟨L,l1,l2,l3,l4,l5⟩:=k f hf hn
 have mV:=Vh_m hf.toLL h0
 have me:Measurable eV:=eV_c.measurable
 set E:=L 0 '' ac (0:Pl) 1 with hE
 have mE:MeasurableSet E:=((bf 0 1).image (L 0).continuous).measurableSet
 let V':Pl→ ℝ≥0∞:=E.indicator fun z=> ‖Vh f h z‖ₑ
 have mV':Measurable V':=mV.enorm.indicator mE
 let G1:Pl × ℝ→ ℝ≥0∞:=fun q=> ∫⁻ s in Ioc (0:ℝ) 1,aa (|Vh f h (q.1+ s• eV q.2)- Vh f h (q.1- s• eV q.2)| / s)
 let G2:Pl × ℝ→ ℝ≥0∞:=fun q=> ∫⁻ s,km s* V' (q.1+ s• eV q.2)
 let G3:Pl × ℝ→ ℝ≥0∞:=fun q=> ∑' i,Fi (Vh f h) (Ei L i) q
 have m1:Measurable G1:=by
  have:Measurable fun z:(Pl × ℝ) × ℝ=> aa (|Vh f h (z.1.1+ z.2• eV z.1.2)- Vh f h (z.1.1- z.2• eV z.1.2)| / z.2):=by fun_prop
  exact this.lintegral_prod_right'
 have m2:Measurable G2:=by
  have:Measurable fun z:(Pl × ℝ) × ℝ=> km z.2* V' (z.1.1+ z.2• eV z.1.2):=(km_m.comp ba).mul (mV'.comp (by fun_prop))
  exact this.lintegral_prod_right'
 have m3:Measurable G3:=Measurable.tsum fun i=> Fi_m mV (Ei_m L i)
 have mG:Measurable fun q=> G1 q+ G2 q+ G3 q:=(m1.add m2).add m3
 have b2:∫⁻ q,G2 q^ 3 ∂(lam f h (ac 0 4))≤ I ^ 3* (C2* ‖h‖ₑ^ 3):=by
  refine (lineK hf.toLL h _ mV').trans (ax ?_ _)
  rw [ind3 mE];exact k2 f hf hn (L 0) (l1 0).1 (l1 0).2 l5 h h0 h1
 have b3:∫⁻ q,(G1 q+ G2 q+ G3 q)^ 3 ∂(lam f h (ac 0 4))≤ a* ‖h‖ₑ^ 3:=by
  calc
   _≤ ∫⁻ q,27* (G1 q^ 3+ G2 q^ 3+ G3 q^ 3) ∂(lam f h (ac 0 4)):=ah fun q=> c3 _ _ _
   _= 27* (∫⁻ q,G1 q^ 3 ∂(lam f h (ac 0 4))+ ∫⁻ q,G2 q^ 3 ∂(lam f h (ac 0 4))+ ∫⁻ q,G3 q^ 3 ∂(lam f h (ac 0 4))):=by
     rw [aq _ _ (by finiteness),lintegral_add_right _ (m3.pow_const 3),lintegral_add_right _ (m2.pow_const 3)]
   _≤ 27* (C1* ‖h‖ₑ^ 3+ I ^ 3* (C2* ‖h‖ₑ^ 3)+ C3* ‖h‖ₑ^ 3):=
     ax (bu (bu (k1 f hf hn h h0 h1) b2) (k3 f hf hn L l1 l2 l4 h h0 h1)) _
   _= _:=by simp only [a];ring
 rw [lam_l hf.toLL h _ (mG.pow_const 3)] at b3
 refine toL2 hf.toLL h aA mG (φ:=fun _=> 1) an (fun _ _=> one_pos) (fun y hy t=> ?_) (by simpa using k4 f hf hn h h1) (by simpa using b3)
 unfold Maj;rw [if_pos (by simpa using hy)]
 simp only [add_assoc]
 exact bu bJ (cov_pt mV L l3 (y,t))
lemma m4 (H:Hyp (53/10)):∃ C:ℝ≥0,∀ f,LL1 f→ Norm1 f→ ∀ h:Pl,‖h‖≤ 1/8 →
  ∫⁻ y in (ac (0:Pl) 4)ᶜ,mWt f h y^ (4:ℝ)* aa (((‖y‖^ 4)^ 2)⁻¹)≤ C:=by
 obtain ⟨C,hC⟩:=wp6_growth (p:=53/10) (by norm_num) (by norm_num) H
 obtain ⟨T,hT⟩:=tail_int (a:=62/11) (b:=8) (by norm_num) (by norm_num)
 let D:ℝ≥0∞:=2^ (4- 1:ℝ)* (aa (|C| * 2^ (62/11:ℝ))+ aa (|C| * 2^ (62/11:ℝ)))
 have hD:D≠ ⊤:=by finiteness
 refine ⟨(T* D).toNNReal,fun f hf hn h h1=> ?_⟩
 rw [aZ (by finiteness)]
 have mm:=(M_c hf.toLL).measurable
 have g:∀ R:ℝ,1≤ R→ ∫⁻ z in ac 0 (R+ 1),aa (M f z)^ (4:ℝ)≤ aa (|C| * 2^ (62/11:ℝ))* aa (R^ (62/11:ℝ)):=by
  intro R hR
  have hc:Continuous fun z=> M f z^ 4:=(M_c hf.toLL).pow 4
  have:=af (hC f hf hn (R+ 1) (by linarith))
  rw [aH (hc.continuousOn.integrableOn_compact (bf _ _)) (aX _ fun z=> pow_nonneg (M_nn hf.toLL z) _),
   show (4* ((1/2+ 2/(53/10))/ (1- 2/(53/10))):ℝ)= 62/11 by norm_num] at this
  calc
   _= ∫⁻ z in ac 0 (R+ 1),aa (M f z^ 4):=aB fun z=> by
     rw [bG (M_nn hf.toLL z),← bx];norm_num
   _≤ _:=this
   _≤ _:=by
     rw [← ad (by positivity)];refine af ?_
     calc
      _≤ |C| * (2* R)^ (62/11:ℝ):=dw (ch C) (rpow_le_rpow (by linarith) (by linarith) (by norm_num)) (by positivity) (al _)
      _= _:=by rw [ck dk (by linarith)];ring
 have gr:∀ R:ℝ,1≤ R→ ∫⁻ z in ac 0 R,mWt f h z^ (4:ℝ)≤ D* aa (R^ (62/11:ℝ)):=fun R hR =>
  (adB (by norm_num) mm.ennreal_ofReal h (by linarith) (g R hR)).trans (bz (by simp only [D];ring))
 refine bD ?_ (hT _ D gr)
 calc
  _≤ ∫⁻ y in {w:Pl | 1/2≤ ‖w‖},mWt f h y^ (4:ℝ)* aa (((‖y‖^ 4)^ 2)⁻¹):=bi fun y hy=> by
    have:4< ‖y‖:=by simpa using hy
    change 1/2≤ ‖y‖;linarith
  _= _:=aB fun y=> by rw [di (aJ _),← pow_mul,← aQ];norm_num
lemma out_pt {V:Pl→ ℝ≥0∞} (hV:Measurable V) {y:Pl} (hy:4< ‖y‖) (t:ℝ) :
  aa (‖y‖^ 4)* (∫⁻ s:ℝ,if ‖y+ s• eV t‖≤ 5/2 then V (y+ s• eV t)* aa (s^ (-2:ℤ)) else 0)^ 3 ≤
   aa ((320/9)^ 2)* ∫⁻ s,km s* (ac 0 (5/2)).indicator V (y+ s• eV t)^ 3:=by
 set T:Set ℝ:={s | ‖y+ s• eV t‖≤ 5/2} with hT
 have mT:MeasurableSet T:=bq (by fun_prop) an
 let V':=(ac (0:Pl) (5/2)).indicator V
 have mV':Measurable V':=hV.indicator aA
 let k:ℝ→ ℝ≥0∞:=T.indicator fun s=> aa (s^ (-2:ℤ))
 have mk:Measurable k:=(by fun_prop:Measurable fun s:ℝ=> aa (s^ (-2:ℤ))).indicator mT
 have ns:∀ s:ℝ,‖s• eV t‖= |s|:=fun s=> by rw [bR,n_e,bW,aP]
 have lo:∀ s∈ T,3/8* ‖y‖≤ |s|:=fun s hs=> by
  have h1:‖y‖≤ ‖y+ s• eV t‖+ ‖s• eV t‖:=by have:=norm_sub_le (y+ s• eV t) (s• eV t);rwa [dm] at this
  rw [ns] at h1;have:‖y+ s• eV t‖≤ 5/2:=hs;linarith
 have zp:∀ s:ℝ,s^ (-2:ℤ)= (|s| ^ 2)⁻¹:=fun s=> by rw [zpow_neg,sq_abs];norm_cast
 have y0:0< ‖y‖:=by linarith
 have e1:(∫⁻ s:ℝ,if ‖y+ s• eV t‖≤ 5/2 then V (y+ s• eV t)* aa (s^ (-2:ℤ)) else 0)= ∫⁻ s,k s* V' (y+ s• eV t):=by
  refine aB fun s=> ?_
  by_cases h:‖y+ s• eV t‖≤ 5/2
  ·have h2:y+ s• eV t∈ ac (0:Pl) (5/2):=by simpa using h
   simp only [k,V',if_pos h,ag h2,ag (show s∈ T from h)];rw [bS]
  ·simp only [k,if_neg h,ai (show s ∉ T from h),zero_mul]
 have e2:∫⁻ s,k s≤ aa (320/9* (‖y‖^ 2)⁻¹):=by
  have hv:aE T≤ aa 5:=by
   refine (Real.volume_le_diam T).trans (Metric.ediam_le fun s hs s' hs'=> ?_)
   rw [edist_dist,Real.dist_eq,← ns]
   refine af ?_
   have hs:‖y+ s• eV t‖≤ 5/2:=hs
   have hs':‖y+ s'• eV t‖≤ 5/2:=hs'
   rw [show (s- s')• eV t= (y+ s• eV t)- (y+ s'• eV t) by module]
   linarith [norm_sub_le (y+ s• eV t) (y+ s'• eV t)]
  calc
   _= ∫⁻ s in T,aa (s^ (-2:ℤ)):=aM mT _
   _≤ ∫⁻ s in T,aa (64/9* (‖y‖^ 2)⁻¹):=by
     refine bb mT fun s hs=> af ?_
     rw [zp,show 64/9* (‖y‖^ 2)⁻¹= ((3/8* ‖y‖)^ 2)⁻¹ by field_simp;norm_num]
     have:=lo s hs;gcongr
   _≤ aa (64/9* (‖y‖^ 2)⁻¹)* aa 5:=by rw [bB];gcongr
   _= _:=by rw [← ad (by positivity)];congr 1;ring
 have e3:∀ s,k s≤ km s:=fun s=> by
  by_cases h:s∈ T
  ·simp only [k,ag h,km]
   refine af (le_min ?_ bJ)
   rw [zp];refine inv_le_one_of_one_le₀ (one_le_pow₀ ?_);have:=lo s h;linarith
  ·simp only [k,ai h];exact du
 rw [e1]
 have mc:Measurable fun s:ℝ=> V' (y+ s• eV t):=mV'.comp (by fun_prop)
 calc
  _≤ aa (‖y‖^ 4)* ((∫⁻ s,k s)^ 2* ∫⁻ s,k s* V' (y+ s• eV t)^ 3):=ax (KJ3 aE mk.aemeasurable mc.aemeasurable) _
  _≤ aa (‖y‖^ 4)* (aa (320/9* (‖y‖^ 2)⁻¹)^ 2* ∫⁻ s,km s* V' (y+ s• eV t)^ 3):=
    ax (bP (bY du e2 2) (ah fun s=> mul_le_mul_left (e3 s) _)) _
  _= _:=by
    rw [← aL,← bG (by positivity),← ad (by positivity)];congr 2;field_simp
lemma TTout (H:Hyp (53/10)) (H':Stage (89/100)):∃ C:ℝ≥0,∀ f,LL1 f→ Norm1 f→ ∀ h:Pl,h≠ 0→ ‖h‖≤ 1/8 →
  ∫⁻ y in (ac 0 4)ᶜ,TT f h y^ 2≤ C* ‖h‖ₑ^ 2:=by
 obtain ⟨C1,k1⟩:=H4c H H' (5/2) (by norm_num) (by norm_num) one_pos bJ
 obtain ⟨C2,k2⟩:=mW_lp H (5/2) (e:=7/3) (by norm_num) (by norm_num)
 obtain ⟨C3,k3⟩:=m4 H
 have hI:=km_i
 set I:=∫⁻ s,km s
 let c:ℝ≥0∞:=(C1* aa (20^ (21/4*1:ℝ)))^ (4/7:ℝ)* C2^ (3/7:ℝ)
 let a:ℝ≥0∞:=aa ((320/9)^ 2)* (I * c)
 have ha:a≠ ⊤:=by finiteness
 refine ⟨(C3^ (1/3:ℝ)* a^ (2/3:ℝ)).toNNReal,fun f hf hn h h0 h1=> ?_⟩
 rw [aZ (by finiteness)]
 have mV:=(Vh_m hf.toLL h0).enorm
 have me:Measurable eV:=eV_c.measurable
 set B:Set Pl:=(ac 0 4)ᶜ with hB
 have mB:MeasurableSet B:=aA.compl
 let V':Pl→ ℝ≥0∞:=(ac 0 (5/2)).indicator fun z=> ‖Vh f h z‖ₑ
 have mV':Measurable V':=mV.indicator aA
 let G:Pl × ℝ→ ℝ≥0∞:=fun q=> ∫⁻ s:ℝ,if ‖q.1+ s• eV q.2‖≤ 5/2 then ‖Vh f h (q.1+ s• eV q.2)‖ₑ* aa (s^ (-2:ℤ)) else 0
 have mG:Measurable G:=by
  have a1:Measurable fun z:(Pl × ℝ) × ℝ=> z.1.1+ z.2• eV z.1.2:=by fun_prop
  have a2:Measurable fun z:(Pl × ℝ) × ℝ=> aa (z.2^ (-2:ℤ)):=by fun_prop
  exact cU (Measurable.ite (bq a1.norm an) ((mV.comp a1).mul a2) an)
 have b1:∫⁻ z,mWt f h z* V' z^ 3≤ c* ‖h‖ₑ^ 3:=by
  have:=cube mV (mWt_m hf.toLL h) (ac 0 (5/2)) (k1 f hf hn _ _ chi_CC (by norm_num) h h0 h1) (k2 f hf hn h h1)
  rwa [← ind3 aA] at this
 have mj:Measurable (bF fun (q:Pl × ℝ) (s:ℝ)=> km s* V' (q.1+ s• eV q.2)^ 3):=
  (km_m.comp ba).mul ((mV'.comp (by fun_prop:Measurable fun z:(Pl × ℝ) × ℝ=> z.1.1+ z.2• eV z.1.2)).pow_const 3)
 have mj':Measurable fun q:Pl × ℝ=> ∫⁻ s,km s* V' (q.1+ s• eV q.2)^ 3:=cU mj
 have b2:∫⁻ y in B,aa (‖y‖^ 4)* ∫⁻ t in Ico 0 π,Wt f h (y,t)* G (y,t)^ 3≤ a* ‖h‖ₑ^ 3:=by
  calc
   _≤ ∫⁻ y in B,∫⁻ t in Ico 0 π,Wt f h (y,t)* (aa ((320/9)^ 2)* ∫⁻ s,km s* V' (y+ s• eV t)^ 3):=by
     refine bb mB fun y hy=> ?_
     have hy:4< ‖y‖:=by simpa [hB] using hy
     rw [← aq _ _ au]
     refine ah fun t=> ?_
     rw [bO];exact ax (out_pt mV hy t) _
   _= ∫⁻ q,(aa ((320/9)^ 2)* ∫⁻ s,km s* V' (q.1+ s• eV q.2)^ 3) ∂(lam f h B):=(lam_l hf.toLL h B (mj'.const_mul _)).symm
   _= aa ((320/9)^ 2)* ∫⁻ s,km s* (∫⁻ q,V' (q.1+ s• eV q.2)^ 3 ∂(lam f h B)):=by
     rw [ay _ mj',bA mj.aemeasurable];congr 1
     refine aB fun s=> ay _ ((mV'.comp (by fun_prop:Measurable fun q:Pl × ℝ=> q.1+ s• eV q.2)).pow_const 3)
   _≤ aa ((320/9)^ 2)* ∫⁻ s,km s* (c* ‖h‖ₑ^ 3):=by
     refine ax (ah fun s=> ax ?_ _) _
     exact (lintegral_mono' (lam_mono f h B) bJ).trans ((inv0 hf.toLL h (mV'.pow_const 3) s).le.trans b1)
   _= _:=by rw [bl _ km_m];simp only [a];ring
 have hp:∀ y∈ B,0< ‖y‖^ 4:=fun y hy=> by
  have:4< ‖y‖:=by simpa [hB] using hy
  positivity
 refine toL2 hf.toLL h mB mG (φ:=fun y:Pl=> ‖y‖^ 4) (by fun_prop) hp (fun y hy t=> ?_) (k3 f hf hn h h1) b2
 have hy:¬ ‖y‖≤ 4:=by simpa [hB] using hy
 unfold Maj;rw [if_neg hy]
 refine ah fun s=> ?_
 split_ifs
 ·rw [ad (al _),← aP,cl]
 ·exact bJ
lemma wp8_sharp (h:Hyp (53/10)) (h':Stage (89/100)):∃ C:ℝ,∀ f,LL1 f→ Norm1 f→ ∀ h:Pl,h≠ 0 →
  ‖h‖≤ 1/8→ ∫⁻ y,TT f h y^ 2≤ aa (C* ‖h‖^ 2):=by
 obtain ⟨C1,k1⟩:=TTin h h'
 obtain ⟨C2,k2⟩:=TTout h h'
 refine ⟨C1+ C2,fun f hf hn h h0 h1=> ?_⟩
 rw [← lintegral_add_compl _ (aA (x:=(0:Pl)) (ε:=4))]
 refine (bu (k1 f hf hn h h0 h1) (k2 f hf hn h h0 h1)).trans (bz ?_)
 rw [ad (by positivity),aR (by positivity) (by positivity),ENNReal.ofReal_coe_nnreal,ENNReal.ofReal_coe_nnreal,bG (aJ _),cl];ring
lemma MLp {p:ℝ} (hp:3< p) (hp':p< 6) (H:Hyp p) (ρ:ℝ):∃ C:ℝ≥0,∀ f,LL1 f→ Norm1 f →
  ∫⁻ x in ac 0 ρ,aa (M f x)^ p≤ C:=by
 obtain ⟨C,hC⟩:=wp6_balls hp hp' H (max 1 ρ) (bp _ _)
 have p0:0≤ p:=by linarith
 refine ⟨C.toNNReal,fun f hf hn=> ?_⟩
 refine (bi (aG (bn 1 ρ))).trans ?_
 have hc:Continuous fun z=> M f z^ p:=(M_c hf.toLL).rpow_const fun _=> Or.inr p0
 have:=af (hC f hf hn)
 rw [aH (hc.continuousOn.integrableOn_compact (bf _ _)) (aX _ fun z=> cN (M_nn hf.toLL z) _)] at this
 refine bD (bz (aB fun z=> ?_)) this
 rw [ao (M_nn hf.toLL z) p0]
lemma ker1 {a b K k:ℝ} (ha:0≤ a) (hb:0≤ b) (h:|a- b| ≤ K) (k0:0< k) (k1:k< 1) :
  |a⁻¹- b⁻¹| ≤ K^ k* (a^ (-1- k)+ b^ (-1- k)):=by
 wlog hab:a≤ b generalizing a b
 ·rw [abs_sub_comm,add_comm];exact this hb ha (by rwa [abs_sub_comm]) (le_of_not_ge hab)
 have hK:0≤ K:=(al _).trans h
 rcases hb.eq_or_lt with rfl | hb
 ·have:a= 0:=le_antisymm hab ha
  rw [this];simp;positivity
 have e:∀ x:ℝ,0< x→ x⁻¹= x^ k* x^ (-1- k):=fun x hx=> by rw [← bM hx,← rpow_neg_one];congr 1;ring
 rcases ha.eq_or_lt with rfl | ha
 ·rw [inv_zero,zero_sub,dC,aI (inv_pos.2 hb),e b hb]
  rw [zero_sub,dC,aI hb] at h
  have:(0:ℝ)≤ 0^ (-1- k):=cN bJ _
  gcongr;linarith
 ·rw [abs_sub_comm,bm (by linarith)] at h
  have h1:b- a≤ K^ k* b^ (1- k):=by
   rcases (sub_nonneg.2 hab).eq_or_lt with h0 | h0
   ·rw [← h0];positivity
   calc
    b- a= (b- a)^ k* (b- a)^ (1- k):=by rw [← bM h0];simp
    _≤ _:=by gcongr<;>linarith
  have h2:b^ (1- k)* (a⁻¹* b⁻¹)≤ a^ (-1- k):=by
   have:b^ (1- k)* (a⁻¹* b⁻¹)= b^ (-k)* a⁻¹:=by
    rw [show (1- k)= -k+ 1 by ring,bM hb,dy];field_simp
   rw [this,show -1- k= -k+ -1 by ring,bM ha,rpow_neg_one]
   exact aC (rpow_le_rpow_of_nonpos ha hab (by linarith)) (inv_nonneg.2 ha.le)
  rw [bm (sub_nonneg.2 (inv_anti₀ ha hab)),inv_sub_inv ha.ne' hb.ne',dK,mul_inv]
  calc
   _≤ K^ k* b^ (1- k)* (a⁻¹* b⁻¹):=by gcongr
   _≤ K^ k* a^ (-1- k):=by rw [aL];gcongr
   _≤ _:=by
         gcongr;have:0≤ b^ (-1- k):=by positivity
         linarith
def rr (k:ℝ) (w:Pl):ℝ≥0∞:=aa (‖w‖^ (-1- k))
lemma rr_m (k:ℝ):Measurable (rr k):=by unfold rr;fun_prop
def II (k:ℝ) (u:Pl→ ℝ≥0∞) (x:Pl):ℝ≥0∞:=∫⁻ w,rr k (x- w)* u w
lemma II_m (k:ℝ) {u:Pl→ ℝ≥0∞} (hu:Measurable u):Measurable (II k u):=
 (((rr_m k).comp (bh.sub ba)).mul (hu.comp ba)).lintegral_prod_right'
lemma Vc_bd {g c:ℝ→ ℝ→ ℝ} {Λ k:ℝ} (hg:LL g) (hc:CC c Λ) (k0:0< k) (k1:k< 1) {h:Pl} (h0:h≠ 0) (x:Pl) :
  ‖Vc g c h x‖ₑ≤ aa (‖h‖^ k)* (II k (fun w=> ‖Mc g c w‖ₑ) (x+ h)+ II k (fun w=> ‖Mc g c w‖ₑ) x):=by
 have hm:Measurable fun w=> ‖Mc g c w‖ₑ:=(Mc_c hg hc).measurable.enorm
 have hr:∀ y,Measurable fun w=> rr k (y- w)* ‖Mc g c w‖ₑ:=fun y=> ((rr_m k).comp (an.sub dj)).mul hm
 rw [(wp7_potential hg hc.cont hc.even hc.rg hc.sup h x h0).2]
 refine (enorm_integral_le_lintegral_enorm _).trans ?_
 unfold II
 rw [← aK (hr _),← ay _ (by fun_prop)]
 refine ah fun w=> ?_
 dsimp only
 rw [enorm_mul,← add_mul,← aL]
 gcongr
 unfold rr
 rw [← aR (by positivity) (by positivity),← ad (by positivity),c7]
 refine af ?_
 have hp:(2*π)⁻¹≤ 1:=inv_le_one_of_one_le₀ (by linarith [pi_gt_three])
 rw [one_div,one_div,mul_inv,mul_inv (2*π),← mul_sub,bc,aI (by positivity:0< (2*π)⁻¹)]
 refine (bv (al _) hp).trans (ker1 (aJ _) (aJ _) ?_ k0 k1)
 have:=abs_norm_sub_norm_le (x+ h- w) (x- w);rwa [show x+ h- w- (x- w)= h by abel] at this
lemma rr_i {k:ℝ} (k1:k< 1) (R:ℝ):∫⁻ w in ac (0:Pl) R,rr k w< ⊤:=by
 have h:LocallyIntegrable (fun w:Pl=> ‖w‖^ (-1- k)):=by
  refine locallyIntegrable_of_norm_le_rpow (C:=1) (α:=1+ k) (by simp) (by simp;linarith) ?_ ?_
  ·exact aX _ fun w=> by rw [aY (by positivity),dh];apply bz;congr 1;ring
  ·exact (by fun_prop:Measurable fun w:Pl=> ‖w‖^ (-1- k)).aestronglyMeasurable
 exact (h.integrableOn_isCompact (bf _ _)).lintegral_lt_top
lemma II_bd {p k:ℝ} (hp:1< p) (k0:0< k) (k1:k< 1):∃ C:ℝ≥0,∀ (u:Pl→ ℝ≥0∞) (D D':ℝ≥0∞),Measurable u →
  (∀ R:ℝ,1≤ R→ ∫⁻ w in ac 0 R,u w≤ D* aa R)→ ∫⁻ w in ac 0 4,u w^ p≤ D' →
  ∫⁻ x in ac 0 2,II k u x^ p≤ C* (D'+ D^ p):=by
 have p0:0< p:=by linarith
 obtain ⟨T,hT⟩:=tail_int (a:=1) (b:=1+ k) (by linarith) (by linarith)
 set κ:Pl→ ℝ≥0∞:=(ac 0 6).indicator (rr k) with hκ
 have mκ:Measurable κ:=(rr_m k).indicator aA
 set D1:=∫⁻ w,κ w with hD1
 have D1t:D1≠ ⊤:=by rw [hD1,aM aA];exact (rr_i k1 6).ne
 set V:=aE (ac (0:Pl) 2) with hV
 have Vt:V≠ ⊤:=c5.ne
 refine ⟨(2^ (p- 1)* (D1^ p+ (4* T)^ p* V)).toNNReal,fun u D D' hu h1 h2=> ?_⟩
 rw [aZ (by finiteness)]
 set v:=(ac 0 4).indicator u with hv
 have mv:Measurable v:=hu.indicator aA
 set N:Pl→ ℝ≥0∞:=fun x=> ∫⁻ w,κ (x- w)* v w with hN
 have mN2:Measurable fun q:Pl × Pl=> κ (q.1- q.2)* v q.2^ p:=(mκ.comp (bh.sub ba)).mul ((mv.comp ba).pow_const _)
 have s1:∀ x∈ ac (0:Pl) 2,II k u x≤ N x+ 4* T* D:=by
  intro x hx
  have hx:=az.1 hx
  calc
   _≤ ∫⁻ w,(κ (x- w)* v w+ 4* {w:Pl | 1/2≤ ‖w‖}.indicator (fun w=> u w* aa (‖w‖^ (-(1+ k)))) w):=by
     refine ah fun w=> ?_
     by_cases hw:‖w‖≤ 4
     ·have h3:x- w∈ ac (0:Pl) 6:=az.2 (by linarith [norm_sub_le x w])
      rw [hκ,hv,ag h3,ag (az.2 hw)];exact dl
     ·push Not at hw
      have h4:‖w‖/ 2≤ ‖x- w‖:=by have:=norm_sub_norm_le w x;rw [norm_sub_rev] at this;linarith
      rw [ag (show w∈ {w:Pl | 1/2≤ ‖w‖} by simp;linarith)]
      refine bD ?_ df
      rw [bO,bS];gcongr
      rw [show (4:ℝ≥0∞)= aa 4 by norm_num,← ad (by norm_num)]
      refine af ?_
      calc
       _≤ (‖w‖/ 2)^ (-1- k):=rpow_le_rpow_of_nonpos (by linarith) h4 (by linarith)
       _= 2^ (1+ k)* ‖w‖^ (-(1+ k)):=by
        rw [div_rpow (by positivity) (by norm_num),show -1- k= -(1+ k) by ring,di (by norm_num:(0:ℝ)≤ 2)];field_simp
       _≤ _:=by
        gcongr
        calc
         (2:ℝ)^ (1+ k)≤ 2^ (2:ℝ):=a9 (by norm_num) (by linarith)
         _= 4:=by norm_num
   _≤ _:=by
     rw [aK (by fun_prop),aq _ _ (by norm_num),
      aM (bq an measurable_norm),aL]
     gcongr;exact hT u D (by simpa using h1)
 have s2:∫⁻ x,N x^ p≤ D1^ p* D':=by
  calc
   _≤ ∫⁻ x,D1^ (p- 1)* ∫⁻ w,κ (x- w)* v w^ p:=by
     refine ah fun x=> ?_
     have:=KJ aE (k:=fun w=> κ (x- w)) (mκ.comp (an.sub dj)).aemeasurable mv.aemeasurable hp
     rwa [lintegral_sub_left_eq_self κ x] at this
   _= D1^ (p- 1)* ∫⁻ w,∫⁻ x,κ (x- w)* v w^ p:=by
     rw [ay _ mN2.lintegral_prod_right',bA mN2.aemeasurable]
   _= D1^ (p- 1)* (D1* ∫⁻ w,v w^ p):=by
     congr 1;rw [← ay _ (mv.pow_const _)]
     refine aB fun w=> ?_
     rw [bl _ (by fun_prop),lintegral_sub_right_eq_self κ w]
   _≤ _:=by
     rw [← aL]
     have:D1^ (p- 1)* D1= D1^ p:=by
      nth_rewrite 2 [← ENNReal.rpow_one D1];rw [← ci _ _ (by linarith) (by norm_num)];congr 1;ring
     rw [this];gcongr
     refine bD (bz ?_) h2
     rw [← aM aA]
     refine aB fun w=> ?_
     by_cases hw:w∈ ac (0:Pl) 4
     ·rw [hv,ag hw,ag hw]
     ·rw [hv,ai hw,ai hw,ENNReal.zero_rpow_of_pos p0]
 have mN:Measurable N:=((mκ.comp (bh.sub ba)).mul (mv.comp ba)).lintegral_prod_right'
 calc
  _≤ ∫⁻ x in ac (0:Pl) 2,2^ (p- 1)* (N x^ p+ (4* T* D)^ p):=by
    refine bb aA fun x hx=> ?_
    exact (a8 (s1 x hx) p0.le).trans (dA _ _ hp.le)
  _= 2^ (p- 1)* ((∫⁻ x in ac (0:Pl) 2,N x^ p)+ (4* T* D)^ p* V):=by
    rw [ay _ (by fun_prop),aK (mN.pow_const _),bB]
  _≤ 2^ (p- 1)* (D1^ p* D'+ (4* T* D)^ p* V):=by gcongr;exact (c4 _ _).trans s2
  _≤ 2^ (p- 1)* ((D1^ p+ (4* T)^ p* V)* (D'+ D^ p)):=by
    gcongr;rw [ak _ D p0.le,add_mul,mul_add,mul_add]
    calc
     _= D1^ p* D'+ (4* T)^ p* V* D^ p:=by ring
     _≤ _:=bu dl df
  _= _:=by rw [aL]
lemma G2 {p k:ℝ} (hp:3< p) (hp':p< 6) (H:Hyp p) (k0:0< k) (k1:k< 1):∃ C:ℝ≥0,∀ g,LL1 g→ Norm1 g→ ∀ c Λ,CC c Λ →
  ∀ h:Pl,h≠ 0→ ‖h‖≤ 1→ ∫⁻ x in ac 0 1,‖Vc g c h x‖ₑ^ p≤ C* aa (‖h‖^ k)^ p:=by
 have p0:0< p:=by linarith
 obtain ⟨C1,h1⟩:=II_bd (p:=p) (by linarith) k0 k1
 obtain ⟨C2,h2⟩:=MLp hp hp' H 4
 obtain ⟨C3,h3⟩:=Mc_gr
 refine ⟨(2^ (p- 1)* (2* (C1* (C2+ C3^ p))):ℝ≥0∞).toNNReal,fun g hg hn c Λ hc h h0 hh=> ?_⟩
 rw [aZ (by finiteness)]
 set u:Pl→ ℝ≥0∞:=fun w=> ‖Mc g c w‖ₑ with hu
 have mu:Measurable u:=(Mc_c hg.toLL hc).measurable.enorm
 have hI:∫⁻ x in ac 0 2,II k u x^ p≤ C1* (C2+ C3^ p):=
  h1 u C3 C2 mu (h3 g hg hn c Λ hc) ((ah fun w=> a8 (Mc_le hg.toLL hc w) p0.le).trans (h2 g hg hn))
 have mI:=(II_m k mu).pow_const p
 calc
  _≤ ∫⁻ x in ac (0:Pl) 1,aa (‖h‖^ k)^ p* (2^ (p- 1)* (II k u (x+ h)^ p+ II k u x^ p)):=by
    refine ah fun x=> ?_
    refine (a8 (Vc_bd hg.toLL hc k0 k1 h0 x) p0.le).trans ?_
    rw [ak _ _ p0.le];gcongr
    exact dA _ _ (by linarith)
  _= aa (‖h‖^ k)^ p* (2^ (p- 1)* ((∫⁻ x in ac (0:Pl) 1,II k u (x+ h)^ p)+ ∫⁻ x in ac (0:Pl) 1,II k u x^ p)):=by
    have m1:Measurable fun x=> II k u (x+ h)^ p:=mI.comp (dj.add_const h)
    rw [ay _ (by fun_prop),ay _ (by fun_prop),aK m1]
  _≤ aa (‖h‖^ k)^ p* (2^ (p- 1)* (C1* (C2+ C3^ p)+ C1* (C2+ C3^ p))):=by
    gcongr
    ·exact (sh_le (fun x=> II k u x^ p) h (ρ:=1) (by linarith)).trans hI
    ·exact (bi (aG (by norm_num))).trans hI
  _= _:=by rw [two_mul,bS]
lemma hold3 {α:Type*} [MeasurableSpace α] {μ:dr α} {F G K:α→ ℝ≥0∞} (hF:Measurable F) (hG:Measurable G) (hK:Measurable K)
  {a b c:ℝ} (ha:0≤ a) (hb:0≤ b) (hc:0≤ c) (h:a+ b+ c= 1) :
  ∫⁻ x,F x^ a* G x^ b* K x^ c ∂μ≤ (∫⁻ x,F x ∂μ)^ a* (∫⁻ x,G x ∂μ)^ b* (∫⁻ x,K x ∂μ)^ c:=by
 have:=ENNReal.lintegral_prod_norm_pow_le (μ:=μ) Finset.univ (f:=![F,G,K]) (p:=![a,b,c])
  (fun i _=> by fin_cases i<;>simp<;>fun_prop) (by simp [Fin.sum_univ_three,h]) (fun i _=> by fin_cases i<;>simpa)
 simpa [Fin.prod_univ_three] using this
lemma sumL {α:Type*} [MeasurableSpace α] {μ:dr α} {r:ℕ} (hr:2≤ r) {x:ℕ→ α→ ℝ≥0∞} (hx:∀ i,Measurable (x i))
  {q:ℝ≥0} (q0:0< q) {D:ℝ≥0∞} (h:∀ i,∫⁻ a,x i a^ r ∂μ≤ ((q:ℝ≥0∞)^ i)^ r* D) :
  ∫⁻ a,(∑' i,x i a)^ r ∂μ≤ (∑' i,(q:ℝ≥0∞)^ i)^ r* D:=by
 set w:ℕ→ ℝ≥0∞:=fun i=> (q:ℝ≥0∞)^ i with hw
 have w0:∀ i,w i≠ 0:=fun i=> by simp [hw,q0.ne']
 have wt:∀ i,w i≠ ⊤:=fun i=> by finiteness
 have hr1:(1:ℝ)< r:=by exact_mod_cast hr
 have h1:∀ a,(∑' i,x i a)^ r≤ (∑' i,w i)^ (r- 1)* ∑' i,w i* ((w i)⁻¹* x i a)^ r:=by
  intro a
  have:=KJ (Measure.count:dr ℕ) (k:=w) (u:=fun i=> (w i)⁻¹* x i a) (by fun_prop) (Measurable.of_discrete.aemeasurable) hr1
  simp only [lintegral_count,show (r:ℝ)- 1= ((r- 1:ℕ):ℝ) by rw [Nat.cast_sub (by omega)];simp,bx,
   fun i=> ENNReal.mul_inv_cancel_left (b:=x i a) (w0 i) (wt i)] at this
  exact this
 refine (ah h1).trans ?_
 rw [ay _ (by fun_prop),lintegral_tsum (fun i=> by fun_prop)]
 calc
  _≤ (∑' i,w i)^ (r- 1)* ∑' i,w i* D:=by
    gcongr with i
    rw [ay _ (by fun_prop)];gcongr
    simp only [cO]
    rw [ay _ (by fun_prop)]
    calc
     _≤ (w i)⁻¹^ r* (w i^ r* D):=by gcongr;exact h i
     _= D:=by rw [← aL,← cO,ENNReal.inv_mul_cancel (w0 i) (wt i),one_pow,dh]
  _= _:=by rw [ENNReal.tsum_mul_right,← aL,← pow_succ,Nat.sub_add_cancel (by omega)]
def WW (f:ℝ→ ℝ→ ℝ) (h y:Pl) (t:ℝ):ℝ≥0∞:=aa (A f y t+ A f (y+ h) t)
lemma WW_m {f:ℝ→ ℝ→ ℝ} (hf:LL f) (h:Pl):Measurable (bF (WW f h)):=
 ((A_c8 hf).add ((A_c8 hf).comp (by fun_prop:Continuous fun p:Pl × ℝ=> (p.1+ h,p.2)))).measurable.ennreal_ofReal
lemma WW_i (f:ℝ→ ℝ→ ℝ) (h y:Pl) (t s:ℝ):WW f h (y+ s• eV t) t= WW f h y t:=by
 have:∀ y:Pl,A f (y+ s• eV t) t= A f y t:=fun y=> by
  unfold A;congr 1;rw [inner_add_left,cA];simp [eV,nV,PiLp.inner_apply];ring_nf;simp
 simp only [WW,this,add_right_comm y (s• eV t) h]
def mW (f:ℝ→ ℝ→ ℝ) (h y:Pl):ℝ≥0∞:=∫⁻ t in Ico 0 π,WW f h y t
lemma mW_e {f:ℝ→ ℝ→ ℝ} (hf:LL f) (h y:Pl):mW f h y= aa (M f y)+ aa (M f (y+ h)):=by
 rw [M_l hf,M_l hf,← aK (LL.Ac hf y).measurable.ennreal_ofReal]
 exact aB fun t=> aR (A_nn hf _ _) (A_nn hf _ _)
lemma mW_m {f:ℝ→ ℝ→ ℝ} (hf:LL f) (h:Pl):Measurable (mW f h):=(WW_m hf h).lintegral_prod_right'
lemma mWp {p:ℝ} (hp:3< p) (hp':p< 6) (H:Hyp p) (ρ:ℝ):∃ C:ℝ≥0,∀ f,LL1 f→ Norm1 f→ ∀ h:Pl,‖h‖≤ 1 →
  ∫⁻ x in ac 0 ρ,mW f h x^ p≤ C:=by
 obtain ⟨C,hC⟩:=MLp hp hp' H (ρ+ 1)
 refine ⟨(2^ (p- 1)* (C+ C):ℝ≥0∞).toNNReal,fun f hf hn h hh=> ?_⟩
 rw [aZ (by
                have:0≤ p- 1:=by linarith
                finiteness)]
 have mM:Measurable fun x=> aa (M f x)^ p:=(M_c hf.toLL).measurable.ennreal_ofReal.pow_const _
 calc
  _≤ ∫⁻ x in ac 0 ρ,2^ (p- 1)* (aa (M f x)^ p+ aa (M f (x+ h))^ p):=by
    refine ah fun x=> ?_
    rw [mW_e hf.toLL];exact dA _ _ (by linarith)
  _≤ _:=by
    have m2:Measurable fun x=> aa (M f (x+ h))^ p:=mM.comp (dj.add_const h)
    rw [ay _ (by fun_prop),aK mM]
    gcongr
    ·exact (bi (aG (by linarith))).trans (hC f hf hn)
    ·exact (sh_le (fun x=> aa (M f x)^ p) h (by linarith)).trans (hC f hf hn)
def nW (f:ℝ→ ℝ→ ℝ) (h:Pl):dr (Pl × ℝ):=
 ((aE.restrict (ac (0:Pl) 4)).prod (aE.restrict (Ico 0 π))).withDensity (bF (WW f h))
lemma nW_l {f:ℝ→ ℝ→ ℝ} (hf:LL f) (h:Pl) {G:Pl × ℝ→ ℝ≥0∞} (hG:Measurable G) :
  ∫⁻ q,G q ∂(nW f h)= ∫⁻ y in ac (0:Pl) 4,∫⁻ t in Ico 0 π,WW f h y t* G (y,t):=by
 have hW:=WW_m hf h
 rw [nW,lintegral_withDensity_eq_lintegral_mul _ hW hG,lintegral_prod _ (hW.mul hG).aemeasurable];rfl
lemma lin_m:Measurable fun q:(Pl × ℝ) × ℝ=> q.1.1+ q.2• eV q.1.2:=by
 have:=eV_c;exact (by fun_prop:Continuous _).measurable
def lk (k:ℝ→ ℝ≥0∞) (U:Pl→ ℝ≥0∞) (q:Pl × ℝ):ℝ≥0∞:=∫⁻ s,k s* U (q.1+ s• eV q.2)
lemma lk_m {k:ℝ→ ℝ≥0∞} (hk:Measurable k) {U:Pl→ ℝ≥0∞} (hU:Measurable U):Measurable (lk k U):=
 ((hk.comp ba).mul (hU.comp lin_m)).lintegral_prod_right'
lemma lton {w:Pl→ ℝ≥0∞} (hw:Measurable w) {t:ℝ} (hi:∀ (y:Pl) (s:ℝ),w (y+ s• eV t)= w y) {k:ℝ→ ℝ≥0∞} (hk:Measurable k)
  {U:Pl→ ℝ≥0∞} (hU:Measurable U) :
  ∫⁻ y in ac (0:Pl) 4,w y* lk k U (y,t)≤ (∫⁻ s,k s)* ∫⁻ z,w z* U z:=by
 have hl:Measurable fun q:Pl × ℝ=> q.1+ q.2• eV t:=(by fun_prop:Continuous _).measurable
 have m1:Measurable fun q:Pl × ℝ=> k q.2* (w (q.1+ q.2• eV t)* U (q.1+ q.2• eV t)):=
  (hk.comp ba).mul ((hw.comp hl).mul (hU.comp hl))
 have e1:∀ y,w y* lk k U (y,t)= ∫⁻ s,k s* (w (y+ s• eV t)* U (y+ s• eV t)):=fun y=> by
  have:Measurable fun s:ℝ=> U (y+ s• eV t):=hU.comp (by fun_prop:Continuous fun s:ℝ=> y+ s• eV t).measurable
  have m2:Measurable fun s:ℝ=> k s* U (y+ s• eV t):=hk.mul this
  simp only [hi]
  rw [show lk k U (y,t)= ∫⁻ s,k s* U (y+ s• eV t) from rfl,← ay _ m2]
  exact aB fun s=> bO _ _ _
 simp only [e1]
 refine (c4 _ _).trans (bz ?_)
 rw [bA m1.aemeasurable,← bl _ hk]
 refine aB fun s=> ?_
 have m3:Measurable fun y:Pl=> w (y+ s• eV t)* U (y+ s• eV t):=(hw.mul hU).comp (dj.add_const _)
 rw [ay _ m3]
 congr 1;exact lintegral_add_right_eq_self (fun z=> w z* U z) (s• eV t)
lemma nearA {W:Pl→ ℝ→ ℝ≥0∞} (hW:Measurable (bF W)) (hi:∀ y t (s:ℝ),W (y+ s• eV t) t= W y t) {k:ℝ→ ℝ≥0∞}
  (hk:Measurable k) {U:Pl→ ℝ≥0∞} (hU:Measurable U) :
  ∫⁻ y in ac (0:Pl) 4,∫⁻ t in Ico 0 π,W y t* lk k U (y,t)≤ (∫⁻ s,k s)* ∫⁻ z,U z* ∫⁻ t in Ico 0 π,W z t:=by
 have m1:Measurable fun q:Pl × ℝ=> W q.1 q.2* lk k U q:=hW.mul (lk_m hk hU)
 have m2:Measurable fun q:ℝ × Pl=> W q.2 q.1* U q.2:=(hW.comp measurable_swap).mul (hU.comp ba)
 have m3:∀ z,Measurable fun t=> W z t:=fun z=> hW.comp (an.prodMk dj)
 have m4:∀ t,Measurable fun z=> W z t:=fun t=> hW.comp (dj.prodMk an)
 have m5:Measurable fun t=> ∫⁻ z,W z t* U z:=m2.lintegral_prod_right'
 rw [bA (f:=fun y t=> W y t* lk k U (y,t)) m1.aemeasurable]
 refine (ah fun t=> lton (m4 t) (fun y s=> hi y t s) hk hU).trans (bz ?_)
 rw [ay _ m5,bA (f:=fun t z=> W z t* U z) m2.aemeasurable]
 congr 1;refine aB fun z=> ?_
 rw [bS];exact bl _ (m3 z)
lemma nearL {f:ℝ→ ℝ→ ℝ} (hf:LL f) (h:Pl) {k:ℝ→ ℝ≥0∞} (hk:Measurable k) {U:Pl→ ℝ≥0∞} (hU:Measurable U) {r:ℕ} (hr:2≤ r) :
  ∫⁻ q,lk k U q^ r ∂(nW f h)≤ (∫⁻ s,k s)^ r* ∫⁻ z,U z^ r* mW f h z:=by
 have hr1:(1:ℝ)< r:=by exact_mod_cast hr
 have hUr:Measurable fun z=> U z^ r:=hU.pow_const r
 have h1:∀ q,lk k U q^ r≤ (∫⁻ s,k s)^ (r- 1)* lk k (fun z=> U z^ r) q:=by
  intro q
  have hl:Measurable fun s:ℝ=> q.1+ s• eV q.2:=(by fun_prop:Continuous _).measurable
  have:=KJ aE hk.aemeasurable (hU.comp hl).aemeasurable hr1
  simp only [show (r:ℝ)- 1= ((r- 1:ℕ):ℝ) by rw [Nat.cast_sub (by omega)];simp,bx] at this
  exact this
 refine (ah h1).trans ?_
 rw [ay _ (lk_m hk hUr),nW_l hf h (lk_m hk hUr)]
 refine (ax (nearA (WW_m hf h) (fun y t s=> WW_i f h y t s) hk hUr) _).trans (bz ?_)
 rw [← aL,← pow_succ,Nat.sub_add_cancel (by omega)];rfl
lemma ms_m {f:ℝ→ ℝ→ ℝ} (hf:LL1 f) (L:Pl ≃L[ℝ] Pl):Measurable (mstar f L):=by
 classical
 have h1:=A_c8 (wp3_pull hf L).1.toLL
 have h2:=eV_c;have h3:=rt_c
 have m:Measurable fun q:Pl × ℝ=> if ∃ s:ℝ,‖L (q.1+ s• eV q.2)‖≤ 5 then aa (A (pull L f) q.1 q.2) else 0:=by
  refine Measurable.ite ?_ h1.measurable.ennreal_ofReal an
  have:{q:Pl × ℝ | ∃ s:ℝ,‖L (q.1+ s• eV q.2)‖≤ 5}= {q | |ap ℝ (L q.1) (rt (L (eV q.2)))| ≤ 5* ‖L (eV q.2)‖}:=by
   ext q;simp only [dg,map_add,map_smul];exact meets _ (by simpa using eV_0 q.2) _
  rw [this];exact (bQ (by fun_prop) (by fun_prop)).measurableSet
 exact m.lintegral_prod_right'
lemma ms_M {f:ℝ→ ℝ→ ℝ} (hf:LL1 f) (L:Pl ≃L[ℝ] Pl) (x:Pl):mstar f L x≤ aa (M (pull L f) x):=by
 rw [M_l (wp3_pull hf L).1.toLL];unfold mstar
 refine ah fun t=> ?_
 split_ifs
 ·exact bJ
 ·exact du
def uu (f:ℝ→ ℝ→ ℝ) (h z:Pl):ℝ≥0∞:=‖Vh f h z‖ₑ
lemma V1 {p k:ℝ} (hp:3< p) (hp':p< 6) (H:Hyp p) (k0:0< k) (k1:k< 1):∃ C:ℝ≥0,∀ f,LL1 f→ Norm1 f→ ∀ h:Pl,h≠ 0→ ‖h‖≤ 1 →
  ∀ (L:Pl ≃L[ℝ] Pl) (S:ℝ),1≤ S→ av (L:Pl →ₗ[ℝ] Pl)= S^ 2→ Norm1 (pull L f)→ (∀ x,‖L.symm x‖≤ ‖x‖) →
  ∫⁻ x in ac 0 1,uu f h (L x)^ p≤ C* aa ((S* (S^ (2/p- 1)* ‖h‖)^ k)^ p):=by
 have p0:0< p:=by linarith
 obtain ⟨C1,h1⟩:=G2 hp hp' H k0 k1
 obtain ⟨C2,h2⟩:=wp6_ecc hp hp' H
 refine ⟨C1* (aa ((max C2 0)^ k)^ p).toNNReal,fun f hf hn h h0 hh L S hS hd hnL hL=> ?_⟩
 have S0:0< S:=by linarith
 have hc:=cL_CC ⟨hS,hd,hL⟩
 have hV:=Vh_pull hf.toLL S0 hd
 have e1:∀ x,uu f h (L x)^ p= aa S^ p* ‖Vc (pull L f) (cL L S) (L.symm h) x‖ₑ^ p:=fun x=> by
  rw [uu,hV,enorm_mul,ak _ _ p0.le,Real.enorm_of_nonneg S0.le]
 simp only [e1]
 rw [aq _ _ (by finiteness)]
 have h3:=h1 _ (wp3_pull hf L).1 hnL _ _ hc (L.symm h) (by simpa using h0) ((hL h).trans hh)
 have h4:‖L.symm h‖^ k≤ (max C2 0)^ k* (S^ (2/p- 1)* ‖h‖)^ k:=by
  rw [← ck (bn _ _) (by positivity)]
  refine rpow_le_rpow (aJ _) (((h2 f hf hn L S hS hd hnL h).2).trans ?_) k0.le
  rw [← aL];gcongr;exact bp _ _
 have hm:0≤ max C2 0:=bn _ _
 calc
  _≤ aa S^ p* (C1* aa ((max C2 0)^ k* (S^ (2/p- 1)* ‖h‖)^ k)^ p):=by
    refine ax (h3.trans ?_) _
    gcongr
  _= _:=by
    rw [ENNReal.coe_mul,aZ (by finiteness),ad (by positivity),ak _ _ p0.le,
     ← ao (by positivity) p0.le,ad S0.le,ak _ _ p0.le]
    ring
def ks (s:ℝ):ℝ≥0∞:=aa (s^ (-2:ℤ))
lemma ks_m:Measurable ks:=by unfold ks;fun_prop
def ee (p k:ℝ):ℝ:=2/p+ k* (2/p- 1)+ 1/(p-1)
lemma pw1 {p k S H:ℝ} {r:ℕ} (hp:3< p) (hr:2≤ r) (hS:0< S) (hH:0< H) :
  S^ (1- (r:ℤ))* (S^ (2/p))^ r* (((S* (S^ (2/p- 1)* H)^ k)^ p)^ (r/p)* S⁻¹^ (1- r/(p-1)))= (H^ k* S^ ee p k)^ r:=by
 obtain ⟨a,rfl⟩:∃ a,S= Real.exp a:=⟨_,(Real.exp_log hS).symm⟩
 obtain ⟨b,rfl⟩:∃ b,H= Real.exp b:=⟨_,(Real.exp_log hH).symm⟩
 have h1:p- 1≠ 0:=by linarith
 have h2:p≠ 0:=by linarith
 rw [← rpow_intCast]
 simp only [← aQ,← Real.exp_neg,← Real.exp_mul,← Real.exp_add,ee]
 congr 1;push_cast;field_simp;ring
lemma pcL {p k b:ℝ} {r:ℕ} (hp:3< p) (hp':p< 6) (H:Hyp p) (k0:0< k) (k1:k< 1) (hr:2≤ r) (hrp:(r:ℝ)≤ p- 1) (hb:0< b) :
  ∃ C:ℝ≥0,∀ f,LL1 f→ Norm1 f→ ∀ h:Pl,h≠ 0→ ‖h‖≤ 1 →
  ∀ (L:Pl ≃L[ℝ] Pl) (S:ℝ),1≤ S→ av (L:Pl →ₗ[ℝ] Pl)= S^ 2→ Norm1 (pull L f)→ (∀ x,‖L.symm x‖≤ ‖x‖) →
  (∀ x,‖L.symm x‖≤ b/ 16* ‖x‖)→ ∀ E:Set Pl,MeasurableSet E→ (∀ z∈ E,b≤ ‖L.symm z‖∧ ‖L.symm z‖≤ 1)→ Measurable (uu f h) →
  ∫⁻ q,lk ks (E.indicator (uu f h)) q^ r ∂(nW f h)≤ C* aa ((‖h‖^ k* S^ ee p k)^ r):=by
 have p0:0< p:=by linarith
 have p1:0< p- 1:=by linarith
 have r0:(0:ℝ)< r:=by positivity
 obtain ⟨C1,h1⟩:=wp7_far b hb r hr
 obtain ⟨C2,h2⟩:=wp6_ecc hp hp' H
 obtain ⟨C3,h3⟩:=V1 hp hp' H k0 k1
 obtain ⟨C4,h4⟩:=mstar_int
 obtain ⟨C5,h5⟩:=MLp hp hp' H 2
 set T:=max C2 1 with hT
 have T1:1≤ T:=bn _ _
 set θ:ℝ:=r/ (p- 1) with hθ
 have θ0:0≤ θ:=by positivity
 have θ1:0≤ 1- θ:=by rw [sub_nonneg,hθ,div_le_one p1];exact hrp
 have hsum:r/ p+ (1- θ)+ θ/ p= 1:=by rw [hθ];field_simp;ring
 set K:ℝ≥0∞:=aa (max C1 0* T^ r)* (2* ((C3:ℝ≥0∞)^ (r/p)* (C4:ℝ≥0∞)^ (1- θ)* (C5:ℝ≥0∞)^ (θ/p))) with hK
 have Kt:K≠ ⊤:=by
            have:0≤ θ/ p:=by positivity
            have:0≤ (r:ℝ)/ p:=by positivity
            finiteness
 refine ⟨K.toNNReal,fun f hf hn h h0 hh L S hS hd hnL hL hLb E hE hEb hu=> ?_⟩
 rw [aZ Kt]
 have S0:0< S:=by linarith
 have H0:0< ‖h‖:=aW.2 h0
 have τ1:1≤ T* S^ (2/p):=one_le_mul_of_one_le_of_one_le T1 (one_le_rpow hS (by positivity))
 have hfar:=h1 f hf.toLL h hh L S (T* S^ (2/p)) S0 τ1 hd (fun x=> ((h2 f hf hn L S hS hd hnL x).1).trans (by
   have:S* (T* S^ (2/p))= T* S^ (1+ 2/p):=by rw [bM S0,dy];ring
   rw [this];gcongr;exact bp _ _))
  (fun x=> ((h2 f hf hn L S hS hd hnL x).2).trans (by
   have:T* S^ (2/p)/ S= T* S^ (2/p- 1):=by rw [rpow_sub S0,dy];ring
   rw [this];gcongr;exact bp _ _)) hLb E hE hEb (uu f h) hu
 have hlhs:∫⁻ q,lk ks (E.indicator (uu f h)) q^ r ∂(nW f h)= ∫⁻ y in ac (0:Pl) 4,∫⁻ t in Ico 0 π,aa (A f y t+ A f (y+ h) t) *
    (∫⁻ s:ℝ,E.indicator (uu f h) (y+ s• eV t)* aa (s^ (-2:ℤ)))^ r:=by
  rw [nW_l hf.toLL h ((lk_m ks_m (hu.indicator hE)).pow_const r)]
  simp only [lk,ks,WW,bS (aa (_^ (-2:ℤ)))]
 rw [hlhs];refine hfar.trans ?_
 have hm:=ms_m hf L
 have huL:Measurable fun x=> uu f h (L x):=hu.comp L.continuous.measurable
 set X:ℝ:=(S* (S^ (2/p- 1)* ‖h‖)^ k)^ p with hX
 have key:∀ n:Pl→ ℝ≥0∞,Measurable n→ ∫⁻ x in ac (0:Pl) 1,n x≤ C4* aa S⁻¹ →
   ∫⁻ x in ac (0:Pl) 1,n x^ p≤ C5→ ∫⁻ x in ac (0:Pl) 1,uu f h (L x)^ r* n x ≤
    ((C3:ℝ≥0∞)^ (r/p)* (C4:ℝ≥0∞)^ (1- θ)* (C5:ℝ≥0∞)^ (θ/p))* aa (X^ (r/p)* S⁻¹^ (1- θ)):=by
  intro n hn' h6 h7
  calc
   _= ∫⁻ x in ac (0:Pl) 1,(uu f h (L x)^ p)^ (r/p)* n x^ (1- θ)* (n x^ p)^ (θ/p):=by
     refine aB fun x=> ?_
     rw [← bV,← bV,aL,← ci _ _ θ1 (by positivity),mul_div_cancel₀ _ p0.ne',
      mul_div_cancel₀ _ p0.ne',sub_add_cancel,ENNReal.rpow_one,bx]
   _≤ _:=hold3 (huL.pow_const p) hn' (hn'.pow_const p) (by positivity) θ1 (by positivity) hsum
   _≤ (C3* aa X)^ (r/p)* (C4* aa S⁻¹)^ (1- θ)* (C5:ℝ≥0∞)^ (θ/p):=by
     gcongr
     exact h3 f hf hn h h0 hh L S hS hd hnL hL
   _= _:=by
     have X0:0≤ X:=by positivity
     rw [ak _ _ (by positivity),ak _ _ θ1,ad (by positivity),
      ← ao X0 (by positivity),← ao (by positivity) θ1]
     ring
 have hh':‖L.symm h‖≤ 1:=(hL h).trans hh
 have n1:∫⁻ x in ac (0:Pl) 2,mstar f L x≤ C4* aa S⁻¹:=h4 f hf hn L S S0 hd
 have n2:∫⁻ x in ac (0:Pl) 2,mstar f L x^ p≤ C5:=
  (ah fun x=> a8 (ms_M hf L x) p0.le).trans (h5 _ (wp3_pull hf L).1 hnL)
 have sub:ac (0:Pl) 1⊆ ac 0 2:=aG (by norm_num)
 have a1:=key _ hm ((bi sub).trans n1) ((bi sub).trans n2)
 have a2:=key (fun x=> mstar f L (x+ L.symm h)) (hm.comp (dj.add_const _)) ((sh_le _ _ (by linarith)).trans n1)
  ((sh_le (fun x=> mstar f L x^ p) _ (by linarith)).trans n2)
 have m1:Measurable fun x=> uu f h (L x)^ r* mstar f L x:=(huL.pow_const r).mul hm
 calc
  _≤ aa (max C1 0* S^ (1- (r:ℤ))* (T* S^ (2/p))^ r)* (2* (((C3:ℝ≥0∞)^ (r/p)* (C4:ℝ≥0∞)^ (1- θ)* (C5:ℝ≥0∞)^ (θ/p)) *
     aa (X^ (r/p)* S⁻¹^ (1- θ)))):=by
    gcongr
    ·exact bp _ _
    ·simp only [mul_add];rw [aK m1,two_mul];exact bu a1 a2
  _= K* aa ((S^ (1- (r:ℤ))* (S^ (2/p))^ r)* (X^ (r/p)* S⁻¹^ (1- θ))):=by
    rw [hK,ad (p:=S^ (1- (r:ℤ))* (S^ (2/p))^ r) (by positivity),
     show max C1 0* S^ (1- (r:ℤ))* (T* S^ (2/p))^ r= (max C1 0* T^ r)* (S^ (1- (r:ℤ))* (S^ (2/p))^ r) by rw [cO];ring,
     ad (p:=max C1 0* T^ r) (by positivity)]
    ring
  _= _:=by rw [hX,hθ,pw1 hp hr S0 H0]
lemma tl {a:ℝ} (ha:0< a):∫⁻ s,{s:ℝ | a≤ |s|}.indicator (fun s=> aa (|s| ^ (-(5/3):ℝ))) s≤ aa (3* a^ (-(2/3):ℝ)):=by
 set g:ℝ→ ℝ≥0∞:=fun s=> aa (|s| ^ (-(5/3):ℝ)) with hg
 have h1:∫⁻ s in Ioi a,g s= aa (3/2* a^ (-(2/3):ℝ)):=by
  rw [cG bE (g:=fun s=> aa (s^ (-(5/3):ℝ))) (fun s hs=> by simp only [hg,aI (ha.trans hs)]),
   ← aH (integrableOn_Ioi_rpow_of_lt (by norm_num) ha)
    ((ae_restrict_iff' bE).2 (aX _ fun s hs=> cN (ha.trans hs).le _)),integral_Ioi_rpow_of_lt (by norm_num) ha]
  congr 1;norm_num;ring
 have h2:∫⁻ s in Iio (-a),g s= ∫⁻ s in Ioi a,g s:=by
  have:=(Measure.measurePreserving_neg (aE:dr ℝ)).setLIntegral_comp_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding g (Ioi a)
  simp only [hg,dC] at this ⊢;rw [← this];simp
 rw [aM (bq an measurable_abs)]
 have h3:{s:ℝ | a≤ |s|}= Ici a∪ Iic (-a):=by ext s;simp only [dg,le_abs,mem_union,mem_Ici,mem_Iic];constructor<;>rintro (h | h)<;>[left;right;left;right]<;>linarith
 rw [h3];refine (lintegral_union_le _ _ _).trans ?_
 rw [setLIntegral_congr (Ioi_ae_eq_Ici (a:=a)).symm,setLIntegral_congr (Iio_ae_eq_Iic (a:=-a)).symm,h2,h1,← aR (by positivity) (by positivity)]
 apply bz;congr 1;ring
lemma pcS:∃ C:ℝ≥0,∀ f,LL1 f→ Norm1 f→ ∀ h:Pl,h≠ 0→ ‖h‖≤ 1→ ∀ (ρ:ℝ) (E:Set Pl),8≤ ρ→ (∀ z∈ E,ρ≤ ‖z‖) →
  ∀ (y:Pl) t,‖y‖≤ 4→ lk ks (E.indicator (uu f h)) (y,t)≤ C* aa (‖h‖^ (2/3:ℝ)* ρ^ (-(2/3):ℝ)):=by
 obtain ⟨C,hC⟩:=wp4_V
 refine ⟨(max C 0* 18).toNNReal,fun f hf hn h h0 hh ρ E hρ hE y t hy=> ?_⟩
 have hm:0≤ max C 0:=bn _ _
 set B:ℝ:=max C 0* 3* ‖h‖^ (2/3:ℝ) with hB
 have B0:0≤ B:=by positivity
 calc
  _≤ ∫⁻ s,aa B* {s:ℝ | ρ/ 2≤ |s|}.indicator (fun s=> aa (|s| ^ (-(5/3):ℝ))) s:=by
    refine ah fun s=> ?_
    dsimp only
    by_cases hz:y+ s• eV t∈ E
    ·have h1:=hE _ hz
     have h2:‖y+ s• eV t‖≤ 4+ |s|:=by
      refine (cQ _ _).trans ?_;rw [bR,n_e,bW,aP];linarith
     have h3:ρ/ 2≤ |s|:=by linarith
     have h4:4≤ |s|:=by linarith
     have s0:0< |s|:=by linarith
     rw [ag hz,ag (show s∈ {s:ℝ | ρ/ 2≤ |s|} from h3),ks,uu,c7,← ad (by positivity),
      ← ad B0]
     refine af ?_
     have h5:(1+ ‖y+ s• eV t‖)^ (1/3:ℝ)≤ 3* |s| ^ (1/3:ℝ):=by
      calc
       _≤ (3* |s|)^ (1/3:ℝ):=by gcongr;linarith
       _= 3^ (1/3:ℝ)* |s| ^ (1/3:ℝ):=ck (by norm_num) s0.le
       _≤ 3^ (1:ℝ)* |s| ^ (1/3:ℝ):=by gcongr<;>norm_num
       _= _:=by norm_num
     have h6:s^ (-2:ℤ)= |s| ^ (-2:ℝ):=by
      rw [show (-2:ℝ)= ((-2:ℤ):ℝ) by norm_num,rpow_intCast,zpow_neg,zpow_neg];congr 1;exact (sq_abs s).symm
     have h7:|s| ^ (-(5/3):ℝ)= |s| ^ (-2:ℝ)* |s| ^ (1/3:ℝ):=by rw [← bM s0];norm_num
     calc
      _≤ s^ (-2:ℤ)* (max C 0* (3* |s| ^ (1/3:ℝ))* ‖h‖^ (2/3:ℝ)):=by
        rw [h6];gcongr
        refine (hC f hf hn h _ h0 hh).trans ?_
        gcongr;exact bp _ _
      _= _:=by rw [h6,h7];ring
    ·rw [ai hz];simp
  _≤ aa B* aa (3* (ρ/ 2)^ (-(2/3):ℝ)):=by
    rw [aq _ _ au];gcongr;exact tl (by linarith)
  _≤ _:=by
    rw [← ad B0,ENNReal.ofNNReal_toNNReal,← ad (by positivity)]
    refine af ?_
    have:(ρ/ 2)^ (-(2/3):ℝ)≤ 2* ρ^ (-(2/3):ℝ):=by
     rw [div_rpow (by linarith) (by norm_num),dK,← di (by norm_num),bS]
     gcongr
     calc
      (2:ℝ)^ (-(-(2/3)):ℝ)≤ 2^ (1:ℝ):=a9 (by norm_num) (by norm_num)
      _= 2:=by norm_num
    calc
     _≤ B* (3* (2* ρ^ (-(2/3):ℝ))):=by gcongr
     _= _:=by rw [hB];ring
def gg (p:ℝ):ℝ:=2/3* (1- 2/p)
structure Pc (f:ℝ→ ℝ→ ℝ) (p b c₀:ℝ) (L:Pl ≃L[ℝ] Pl) (S:ℝ) (E:Set Pl):Prop where
 S1:1≤ S
 det:av (L:Pl →ₗ[ℝ] Pl)= S^ 2
 nrm:Norm1 (pull L f)
 L1:∀ x,‖L.symm x‖≤ ‖x‖
 Lb:∀ x,‖L.symm x‖≤ b/ 16* ‖x‖
 mE:MeasurableSet E
 Eb:∀ z∈ E,b≤ ‖L.symm z‖∧ ‖L.symm z‖≤ 1
 big:8≤ S^ (1- 2/p)/ c₀
 far:∀ z∈ E,S^ (1- 2/p)/ c₀≤ ‖z‖
lemma pcS' {p b c₀:ℝ} (hp:3< p) (hc:0< c₀):∃ C:ℝ≥0,∀ f,LL1 f→ Norm1 f→ ∀ h:Pl,h≠ 0→ ‖h‖≤ 1→ ∀ L S E,Pc f p b c₀ L S E →
  ∀ (y:Pl) t,‖y‖≤ 4→ lk ks (E.indicator (uu f h)) (y,t)≤ C* aa (‖h‖^ (2/3:ℝ)* S^ (-gg p)):=by
 obtain ⟨C,hC⟩:=pcS
 refine ⟨C* (c₀^ (2/3:ℝ)).toNNReal,fun f hf hn h h0 hh L S E P y t hy=> (hC f hf hn h h0 hh _ E P.big P.far y t hy).trans (bz ?_)⟩
 have S0:0< S:=by linarith [P.S1]
 rw [ENNReal.coe_mul,ENNReal.ofNNReal_toNNReal,aL,← ad (by positivity)]
 congr 2
 rw [div_rpow (by positivity) hc.le,← bk S0.le,di hc.le,gg];field_simp
lemma nW_1 {p:ℝ} (hp:3< p) (hp':p< 6) (H:Hyp p):∃ C:ℝ≥0,∀ f,LL1 f→ Norm1 f→ ∀ h:Pl,‖h‖≤ 1→ nW f h univ≤ C:=by
 obtain ⟨C,hC⟩:=mWp hp hp' H 4
 refine ⟨(aE (ac (0:Pl) 4)+ C).toNNReal,fun f hf hn h hh=> ?_⟩
 rw [aZ (by have:=(c5 (μ:=(aE:dr Pl)) (x:=0) (r:=4)).ne;finiteness)]
 rw [← setLIntegral_one,Measure.restrict_univ,nW_l hf.toLL h an]
 simp only [bW]
 calc
  _≤ ∫⁻ y in ac (0:Pl) 4,(1+ mW f h y^ p):=by
    refine ah fun y=> ?_
    change mW f h y≤ _
    rcases le_total (mW f h y) 1 with h1 | h1
    ·exact h1.trans dl
    ·refine bD ?_ df
     nth_rewrite 1 [← ENNReal.rpow_one (mW f h y)];exact ENNReal.rpow_le_rpow_of_exponent_le h1 (by linarith)
  _≤ _:=by rw [aK an,setLIntegral_one];gcongr;exact hC f hf hn h hh
lemma pcI {p k b c₀ q:ℝ} {r:ℕ} (hp:3< p) (hp':p< 6) (H:Hyp p) (k0:0< k) (k1:k< 1) (hr:2≤ r) (hrp:(r:ℝ)≤ p- 1) (hb:0< b) (hc:0< c₀)
  (q0:0≤ q) (q1:q≤ 1) :
  ∃ C:ℝ≥0,∀ f,LL1 f→ Norm1 f→ ∀ h:Pl,h≠ 0→ ‖h‖≤ 1→ Measurable (uu f h)→ ∀ L S E,Pc f p b c₀ L S E →
  ∫⁻ x,lk ks (E.indicator (uu f h)) x^ r ∂(nW f h) ≤
   C* aa ((‖h‖^ (k* q+ 2/3* (1- q))* S^ (-(gg p* (1- q)- ee p k* q)))^ r):=by
 obtain ⟨C1,h1⟩:=pcL (k:=k) (b:=b) hp hp' H k0 k1 hr hrp hb
 obtain ⟨C2,h2⟩:=pcS' (b:=b) hp hc
 obtain ⟨C3,h3⟩:=nW_1 hp hp' H
 have q2:0≤ 1- q:=by linarith
 refine ⟨((C1:ℝ≥0∞)^ q* ((C2:ℝ≥0∞)^ r* C3)^ (1- q)).toNNReal,fun f hf hn h h0 hh hu L S E P=> ?_⟩
 rw [aZ (by finiteness)]
 have S0:0< S:=by linarith [P.S1]
 have H0:0< ‖h‖:=aW.2 h0
 set T:=∫⁻ x,lk ks (E.indicator (uu f h)) x^ r ∂(nW f h) with hT
 have a1:T≤ C1* aa ((‖h‖^ k* S^ ee p k)^ r):=h1 f hf hn h h0 hh L S P.S1 P.det P.nrm P.L1 P.Lb E P.mE P.Eb hu
 have hm:=(lk_m ks_m (hu.indicator P.mE)).pow_const r
 have a2:T≤ (C2:ℝ≥0∞)^ r* C3* aa ((‖h‖^ (2/3:ℝ)* S^ (-gg p))^ r):=by
  calc
   T≤ ∫⁻ x,(C2* aa (‖h‖^ (2/3:ℝ)* S^ (-gg p)))^ r ∂(nW f h):=by
     rw [hT,nW_l hf.toLL h hm,nW_l hf.toLL h an]
     refine bb aA fun y hy=> ah fun t=> ?_
     dsimp only
     gcongr;exact h2 f hf hn h h0 hh L S E P y t (az.1 hy)
   _≤ _:=by
     rw [lintegral_const,cO,bG (by positivity),mul_right_comm];gcongr;exact h3 f hf hn h hh
 calc
  T= T^ q* T^ (1- q):=by rw [← ci _ _ q0 q2];simp
  _≤ _:=bP (a8 a1 q0) (a8 a2 q2)
  _= _:=by
   rw [ak _ _ q0,ak _ _ q2,ao (by positivity) q0,
    ao (by positivity) q2,mul_mul_mul_comm,← ad (by positivity)]
   congr 2
   obtain ⟨a,rfl⟩:∃ a,S= Real.exp a:=⟨_,(Real.exp_log S0).symm⟩
   obtain ⟨b,hb⟩:∃ b,‖h‖= Real.exp b:=⟨_,(Real.exp_log H0).symm⟩
   rw [hb]
   simp only [← aQ,← Real.exp_mul,← Real.exp_add]
   congr 1;ring
lemma farL {p k b c₀ q:ℝ} {r:ℕ} (hp:3< p) (hp':p< 6) (H:Hyp p) (k0:0< k) (k1:k< 1) (hr:2≤ r) (hrp:(r:ℝ)≤ p- 1) (hb:0< b) (hc:0< c₀)
  (q0:0≤ q) (q1:q≤ 1) (hd:0< gg p* (1- q)- ee p k* q) :
  ∃ C:ℝ≥0,∀ f,LL1 f→ Norm1 f→ ∀ h:Pl,h≠ 0→ ‖h‖≤ 1→ Measurable (uu f h)→ ∀ (L:ℕ→ (Pl ≃L[ℝ] Pl)) (S:ℕ→ ℝ) (E:ℕ→ Set Pl),(∀ i:ℕ,(2:ℝ)^ i≤ S i∧ Pc f p b c₀ (L i) (S i) (E i)) →
  ∫⁻ x,(∑' i,lk ks ((E i).indicator (uu f h)) x)^ r ∂(nW f h)≤ C* aa ((‖h‖^ (k* q+ 2/3* (1- q)))^ r) ∧
  ∀ (y:Pl) t,‖y‖≤ 4→ ∑' i,lk ks ((E i).indicator (uu f h)) (y,t)≤ C* aa (‖h‖^ (2/3:ℝ)):=by
 obtain ⟨C1,h1⟩:=pcI (k:=k) (b:=b) hp hp' H k0 k1 hr hrp hb hc q0 q1
 obtain ⟨C2,h2⟩:=pcS' (b:=b) hp hc
 set d:=gg p* (1- q)- ee p k* q with hdd
 have g0:0< gg p:=by
              unfold gg;have:2/p< 1:=by rw [div_lt_one (by linarith)];linarith
              linarith
 have geo:∀ e:ℝ,0< e→ ∃ w:ℝ≥0,0< w∧ w< 1∧ ∀ (i:ℕ) (S:ℝ),2^ i≤ S→ aa (S^ (-e))≤ (w:ℝ≥0∞)^ i:=by
  intro e he
  refine ⟨((2:ℝ)^ (-e)).toNNReal,by simp;positivity,by rw [← NNReal.coe_lt_coe,coe_toNNReal _ (by positivity)];exact rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith),
   fun i S hS=> ?_⟩
  rw [ENNReal.ofNNReal_toNNReal,← bG (by positivity)]
  refine af ((rpow_le_rpow_of_nonpos (by positivity) hS (by linarith)).trans (bz ?_))
  rw [← aQ,← aQ,← bk (by norm_num),← bk (by norm_num),bS]
 have fin:∀ w:ℝ≥0,w< 1→ ∑' i:ℕ,(w:ℝ≥0∞)^ i≠ ⊤:=fun w hw=> by
  rw [ENNReal.tsum_geometric];exact ENNReal.inv_ne_top.2 (tsub_pos_of_lt (by exact_mod_cast hw)).ne'
 obtain ⟨w,w0,w1,hw⟩:=geo d hd
 obtain ⟨v,v0,v1,hv⟩:=geo (gg p) g0
 have f1:=fin w w1;have f2:=fin v v1
 refine ⟨((∑' i:ℕ,(w:ℝ≥0∞)^ i)^ r* C1+ C2* ∑' i:ℕ,(v:ℝ≥0∞)^ i).toNNReal,fun f hf hn h h0 hh hu L S E hP=> ⟨?_,fun y t hy=> ?_⟩⟩
 all_goals rw [aZ (by finiteness)]
 ·refine (sumL hr (fun i=> lk_m ks_m (hu.indicator (hP i).2.mE)) w0 (D:=C1* aa ((‖h‖^ (k* q+ 2/3* (1- q)))^ r)) fun i=> ?_).trans ?_
  ·refine (h1 f hf hn h h0 hh hu _ _ _ (hP i).2).trans ?_
   have S0:0< S i:=by linarith [(hP i).2.S1]
   rw [cO,ad (by positivity),bG (p:=S i^ (-d)) (by positivity)]
   calc
    _= aa (S i^ (-d))^ r* (C1* aa ((‖h‖^ (k* q+ 2/3* (1- q)))^ r)):=by ring
    _≤ _:=by gcongr;exact hw i _ (hP i).1
  ·rw [← aL];gcongr;exact dl
 ·calc
   _≤ ∑' i:ℕ,(C2* aa (‖h‖^ (2/3:ℝ)))* (v:ℝ≥0∞)^ i:=by
     refine ENNReal.tsum_le_tsum fun i=> (h2 f hf hn h h0 hh _ _ _ (hP i).2 y t hy).trans ?_
     have S0:0< S i:=by linarith [(hP i).2.S1]
     rw [ad (by positivity),← aL];gcongr;exact hv i _ (hP i).1
   _= C2* (∑' i:ℕ,(v:ℝ≥0∞)^ i)* aa (‖h‖^ (2/3:ℝ)):=by rw [ENNReal.tsum_mul_left];ring
   _≤ _:=by gcongr;exact df
lemma chC:(Continuous fun q:ℝ × ℝ=> chi q.1)∧ (∀ p,chi (-p)= chi p)∧ (∀ p,0≤ chi p∧ chi p≤ 1)∧ ∀ p,8< |p| → chi p= 0:=by
 refine ⟨by unfold chi;fun_prop,fun p=> by unfold chi;rw [dC],fun p=> ?_,fun p hp=> ?_⟩
 ·have key:∀ u:ℝ,0≤ u→ u≤ 1→ 0≤ 1- 10*u^3+ 15*u^4- 6*u^5∧ 1- 10*u^3+ 15*u^4- 6*u^5≤ 1:=by
   intro u h0 h1
   constructor
   ·have:1- 10*u^3+ 15*u^4- 6*u^5= (1-u)^3* (1+ 3*u+ 6*u^2):=by ring
    rw [this];have:0≤ 1- u:=by linarith
    positivity
   ·have:0≤ u^3* (10- 15*u+ 6*u^2):=aV (by positivity) (by nlinarith [aU (4*u- 5)])
    nlinarith
  exact key _ (bp _ _) (max_le c6 (min_le_left _ _))
 ·unfold chi;rw [min_eq_left (by linarith),max_eq_right c6];norm_num
lemma Vh_pot {f:ℝ→ ℝ→ ℝ} (hf:LL f) {h:Pl} (h0:h≠ 0) (x:Pl) :
  aN (fun w:Pl=> (1/(2*π*‖x+ h- w‖)- 1/(2*π*‖x- w‖))* Mc f (fun p _=> chi p) w) ∧
  Vh f h x= ∫ w:Pl,(1/(2*π*‖x+ h- w‖)- 1/(2*π*‖x- w‖))* Mc f (fun p _=> chi p) w:=
 wp7_potential (c:=fun p _=> chi p) hf chC.1 (fun p _=> chC.2.1 p) (fun p _=> chC.2.2.1 p) (fun p _=> chC.2.2.2 p) h x h0
lemma uu_m {f:ℝ→ ℝ→ ℝ} (hf:LL f) {h:Pl} (h0:h≠ 0):Measurable (uu f h):=by
 have hc:Continuous (Mc f fun p _=> chi p):=
  aD (f:=fun x t=> chi (ap ℝ x (nV t))* A f x t) (by
   have:=nV_c;exact (chC.1.comp (by fun_prop:Continuous fun q:Pl × ℝ=> ((ap ℝ q.1 (nV q.2):ℝ),q.2))).mul (A_c8 hf)) 0 π
 have hm:=hc.measurable
 have:Measurable fun q:Pl × Pl=> (1/(2*π*‖q.1+ h- q.2‖)- 1/(2*π*‖q.1- q.2‖))* Mc f (fun p _=> chi p) q.2:=by fun_prop
 have h2:=(this.stronglyMeasurable.integral_prod_right' (ν:=aE)).measurable
 refine Measurable.enorm ?_
 convert h2 using 1;ext x;exact (Vh_pot hf h0 x).2
lemma Vh_sd {f:ℝ→ ℝ→ ℝ} (hf:LL f) {h j:Pl} (h0:h≠ 0) (j0:j≠ 0) (z:Pl):Vh f h (z+ j)- Vh f h z= Vh f j (z+ h)- Vh f j z:=by
 have a1:=Vh_pot hf h0 (z+ j);have a2:=Vh_pot hf h0 z
 have a3:=Vh_pot hf j0 (z+ h);have a4:=Vh_pot hf j0 z
 rw [a1.2,a2.2,a3.2,a4.2,← cI a1.1 a2.1,← cI a3.1 a4.1]
 refine integral_congr_ae (aX _ fun w=> ?_)
 dsimp only;rw [add_right_comm z h j];ring
lemma osc:∃ C:ℝ,0≤ C∧ ∀ f,LL1 f→ Norm1 f→ ∀ h:Pl,h≠ 0→ ‖h‖≤ 1→ ∀ (y:Pl) (t s:ℝ),‖y‖≤ 4→ 0< s→ s≤ 1 →
  |Vh f h (y+ s• eV t)- Vh f h (y- s• eV t)| ≤ C* s^ (2/3:ℝ):=by
 obtain ⟨C,hC⟩:=wp4_V
 have hm:0≤ max C 0:=bn _ _
 refine ⟨28* max C 0,by positivity,fun f hf hn h h0 hh y t s hy s0 s1=> ?_⟩
 have hb:∀ (j z:Pl),j≠ 0→ ‖j‖≤ 1→ ‖z‖≤ 6→ |Vh f j z| ≤ max C 0* 7* ‖j‖^ (2/3:ℝ):=fun j z j0 j1 hz=> by
  refine (hC f hf hn j z j0 j1).trans ?_
  gcongr
  ·exact bp _ _
  ·calc
    _≤ (7:ℝ)^ (1/3:ℝ):=by gcongr;linarith
    _≤ 7^ (1:ℝ):=a9 (by norm_num) (by norm_num)
    _= 7:=by norm_num
 have hs:‖s• eV t‖= s:=by rw [bR,n_e,bW,aY s0.le]
 have h1:‖y+ s• eV t‖≤ 5:=(cQ _ _).trans (by linarith)
 have h2:‖y- s• eV t‖≤ 5:=(norm_sub_le _ _).trans (by linarith)
 rcases le_or_gt s (1/2) with h3 | h3
 ·have e:y+ s• eV t= y- s• eV t+ (2* s)• eV t:=by module
  have j1:‖(2* s)• eV t‖= 2* s:=by rw [bR,n_e,bW,aY (by linarith)]
  have j0:(2* s)• eV t≠ 0:=by rw [← aW,j1];linarith
  rw [e,Vh_sd hf.toLL h0 j0]
  have b1:=hb _ (y- s• eV t+ h) j0 (by rw [j1];linarith) ((cQ _ _).trans (by linarith))
  have b2:=hb _ (y- s• eV t) j0 (by rw [j1];linarith) (by linarith)
  rw [j1] at b1 b2
  have h4:(2* s)^ (2/3:ℝ)≤ 2* s^ (2/3:ℝ):=by
   rw [ck (by norm_num) s0.le];gcongr
   calc
    (2:ℝ)^ (2/3:ℝ)≤ 2^ (1:ℝ):=a9 (by norm_num) (by norm_num)
    _= 2:=by norm_num
  refine (abs_sub _ _).trans ?_
  nlinarith [aw h4 hm]
 ·have b1:=hb h _ h0 hh (h1.trans (by norm_num))
  have b2:=hb h _ h0 hh (h2.trans (by norm_num))
  have h5:‖h‖^ (2/3:ℝ)≤ 1:=rpow_le_one (aJ _) hh (by norm_num)
  have h6:1/2≤ s^ (2/3:ℝ):=by
   calc
    1/2≤ s^ (1:ℝ):=by rw [dy];exact h3.le
    _≤ _:=bX s0 s1 (by norm_num)
  refine (abs_sub _ _).trans ?_
  nlinarith [aw h5 hm,aw h6 hm]
def kn (k s:ℝ):ℝ≥0∞:={s:ℝ | |s| ≤ 1}.indicator (fun s=> aa (|s| ^ (2/3* (1- k)- 1))) s+ aa (min 1 (s^ (-2:ℤ)))
lemma kn_m (k:ℝ):Measurable (kn k):=by
 unfold kn
 exact ((by fun_prop:Measurable fun s:ℝ=> aa (|s| ^ (2/3* (1- k)- 1))).indicator (bq measurable_abs an)).add (by fun_prop)
lemma kn_neg (k s:ℝ):kn k (-s)= kn k s:=by
 unfold kn;simp only [indicator,dg,dC];congr 3;simp [zpow_neg]
lemma kn_i {k:ℝ} (k1:k< 1):∫⁻ s,kn k s≠ ⊤:=by
 have h1:∫⁻ s,{s:ℝ | |s| ≤ 1}.indicator (fun s=> aa (|s| ^ (2/3* (1- k)- 1))) s< ⊤:=by
  rw [aM (bq measurable_abs an)]
  set g:ℝ→ ℝ≥0∞:=fun s=> aa (|s| ^ (2/3* (1- k)- 1)) with hg
  have a1:∫⁻ s in Ioc 0 1,g s< ⊤:=by
   have h:=(bT c6).1 (cC (a:=0) (b:=1) (r:=2/3* (1- k)- 1) (by linarith))
   refine lt_of_eq_of_lt (cG cn fun u hu=> ?_) h.lintegral_lt_top
   simp only [hg,aI hu.1]
  have a2:∫⁻ s in Ico (-1) 0,g s= ∫⁻ s in Ioc 0 1,g s:=by
   have:=(Measure.measurePreserving_neg (aE:dr ℝ)).setLIntegral_comp_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding g (Ioc 0 1)
   simp only [hg,dC] at this ⊢;rw [← this];simp
  have a3:{s:ℝ | |s| ≤ 1}⊆ (Ico (-1) 0∪ Ioc 0 1)∪ {0}:=by
   intro u hu;have hu:=b9.1 (show |u| ≤ 1 from hu);rcases lt_trichotomy u 0 with h | h | h
   ·exact Or.inl (Or.inl ⟨hu.1,h⟩)
   ·exact Or.inr h
   ·exact Or.inl (Or.inr ⟨h,hu.2⟩)
  calc
   _≤ _:=bi a3
   _≤ _:=lintegral_union_le _ _ _
   _≤ _:=add_le_add_left (lintegral_union_le _ _ _) _
   _< ⊤:=by rw [a2,Measure.restrict_singleton];simpa using ⟨a1,a1⟩
 have h2:∫⁻ s:ℝ,aa (min 1 (s^ (-2:ℤ)))< ⊤:=by
  refine lt_of_le_of_lt (ah fun s=> ?_) ((integrable_inv_one_add_sq.const_mul 2).lintegral_lt_top)
  refine af ?_
  rw [show s^ (-2:ℤ)= (s^ 2)⁻¹ by rw [zpow_neg];rfl]
  rcases le_total (s^ 2) 1 with h | h
  ·refine (min_le_left _ _).trans ?_
   rw [← dK,cx (by positivity)];linarith
  ·refine (min_le_right _ _).trans ?_
   rw [← dK,cx (by positivity),inv_mul_le_iff₀ (by linarith)];linarith
 unfold kn
 rw [lintegral_add_right _ (by fun_prop)];exact (ENNReal.add_lt_top.2 ⟨h1,h2⟩).ne
lemma lk_neg {k:ℝ} (U:Pl→ ℝ≥0∞) (y:Pl) (t:ℝ):∫⁻ s,kn k s* U (y- s• eV t)= lk (kn k) U (y,t):=by
 rw [lk,← lintegral_neg_eq_self];simp only [kn_neg,neg_smul,sub_neg_eq_add]
lemma Maj_le {k:ℝ} (k0:0< k) (k1:k< 1) (ρ:ℝ):∃ C:ℝ≥0,∀ f,LL1 f→ Norm1 f→ ∀ h:Pl,h≠ 0→ ‖h‖≤ 1 →
  ∀ (N:Set Pl) (E:ℕ→ Set Pl),MeasurableSet N→ (∀ i,MeasurableSet (E i))→ ac 0 100⊆ N→ N⊆ ac 0 ρ →
  (∀ z,z∈ N∨ ∃ i,z∈ E i)→ ∀ (y:Pl) (t:ℝ),‖y‖≤ 4 →
  Maj (Vh f h) y t≤ C* lk (kn k) (N.indicator fun z=> uu f h z^ k) (y,t)+ ∑' i,lk ks ((E i).indicator (uu f h)) (y,t):=by
 obtain ⟨C1,c1,h1⟩:=osc
 obtain ⟨C2,h2⟩:=wp4_V
 have q0:0< 1- k:=by linarith
 set B:ℝ:=max C2 0* (1+ max ρ 0)^ (1/3:ℝ) with hB
 have B0:0≤ B:=by
            have:0≤ max C2 0:=bn _ _
            have:0≤ max ρ 0:=bn _ _
            positivity
 refine ⟨2* (C1^ (1- k)).toNNReal+ (B^ (1- k)).toNNReal,fun f hf hn h h0 hh N E hN hE hN1 hN2 hcov y t hy=> ?_⟩
 have hu:=uu_m hf.toLL h0
 set U:Pl→ ℝ≥0∞:=N.indicator fun z=> uu f h z^ k with hU
 have mU:Measurable U:=(hu.pow_const k).indicator hN
 have ml:∀ {g:Pl→ ℝ≥0∞},Measurable g→ Measurable fun s:ℝ=> g (y+ s• eV t):=fun hg=> hg.comp (by fun_prop:Continuous fun s:ℝ=> y+ s• eV t).measurable
 have ml':Measurable fun s:ℝ=> U (y- s• eV t):=mU.comp (by fun_prop:Continuous fun s:ℝ=> y- s• eV t).measurable
 have mk:=kn_m k
 have n1:∫⁻ s in Ioc (0:ℝ) 1,aa (|Vh f h (y+ s• eV t)- Vh f h (y- s• eV t)| / s)≤ 2* (C1^ (1- k)).toNNReal* lk (kn k) U (y,t):=by
  calc
   _≤ ∫⁻ s,(C1^ (1- k)).toNNReal* (kn k s* U (y+ s• eV t)+ kn k s* U (y- s• eV t)):=by
     refine bD (bb cn fun s hs=> ?_) (c4 (Ioc (0:ℝ) 1) _)
     obtain ⟨s0,s1⟩:=hs
     have hs:‖s• eV t‖= s:=by rw [bR,n_e,bW,aY s0.le]
     have m1:y+ s• eV t∈ N:=hN1 (az.2 ((cQ _ _).trans (by linarith)))
     have m2:y- s• eV t∈ N:=hN1 (az.2 ((norm_sub_le _ _).trans (by linarith)))
     rw [← mul_add,hU,ag m1,ag m2]
     set a:=Vh f h (y+ s• eV t) with ha
     set b:=Vh f h (y- s• eV t) with hb
     have ho:|a- b| ≤ C1* s^ (2/3:ℝ):=h1 f hf hn h h0 hh y t s hy s0 s1
     have hk:aa (s^ (2/3* (1- k)- 1))≤ kn k s:=by
      unfold kn;rw [ag (show s∈ {s:ℝ | |s| ≤ 1} by simpa [aI s0] using s1),aI s0];exact dl
     have e1:|a- b| / s≤ C1^ (1- k)* s^ (2/3* (1- k)- 1)* |a- b| ^ k:=by
      have h3:|a- b| = |a- b| ^ (1- k)* |a- b| ^ k:=by rw [← rpow_add' (al _) (by norm_num)];simp
      have h4:|a- b| ^ (1- k)≤ C1^ (1- k)* s^ (2/3* (1- k)):=by
       refine (rpow_le_rpow (al _) ho q0.le).trans (bz ?_)
       rw [ck c1 (by positivity),← bk s0.le]
      rw [rpow_sub s0,dy]
      calc
       _≤ (C1^ (1- k)* s^ (2/3* (1- k))* |a- b| ^ k)/ s:=by gcongr;nth_rewrite 1 [h3];gcongr
       _= _:=by ring
     have e2:aa (|a- b| ^ k)≤ uu f h (y+ s• eV t)^ k+ uu f h (y- s• eV t)^ k:=by
      rw [← ao (al _) k0.le]
      refine bD ?_ (ENNReal.rpow_add_le_add_rpow _ _ k0.le k1.le)
      refine a8 ?_ k0.le
      rw [← c7];exact enorm_sub_le
     calc
      _≤ _:=af e1
      _= aa (C1^ (1- k))* (aa (s^ (2/3* (1- k)- 1))* aa (|a- b| ^ k)):=by
        rw [ad (by positivity),ad (by positivity),aL]
      _≤ _:=by rw [ENNReal.ofNNReal_toNNReal];gcongr
   _= _:=by
     have m3:Measurable fun s:ℝ=> kn k s* U (y+ s• eV t):=mk.mul (ml mU)
     have m4:Measurable fun s:ℝ=> kn k s* U (y- s• eV t):=mk.mul ml'
     rw [ay _ (by fun_prop),aK m3,lk_neg];unfold lk;ring
 have n2:∫⁻ s:ℝ,aa (|Vh f h (y+ s• eV t)| * min 1 (s^ (-2:ℤ)))≤ (B^ (1- k)).toNNReal* lk (kn k) U (y,t)+ ∑' i,lk ks ((E i).indicator (uu f h)) (y,t):=by
  have m5:∀ i,Measurable fun s:ℝ=> ks s* (E i).indicator (uu f h) (y+ s• eV t):=fun i=> ks_m.mul (ml (hu.indicator (hE i)))
  have m6:Measurable fun s:ℝ=> kn k s* U (y+ s• eV t):=mk.mul (ml mU)
  calc
   _≤ ∫⁻ s,((B^ (1- k)).toNNReal* (kn k s* U (y+ s• eV t))+ ∑' i,ks s* (E i).indicator (uu f h) (y+ s• eV t)):=by
     refine ah fun s=> ?_
     dsimp only
     set z:=y+ s• eV t with hz
     have hmin:0≤ min 1 (s^ (-2:ℤ)):=le_min c6 (by rw [zpow_neg];positivity)
     rw [ad (al _),← c7]
     change uu f h z* _≤ _
     rcases hcov z with h3 | ⟨i,h3⟩
     ·refine bD ?_ dl
      rw [hU,ag h3]
      have h4:uu f h z≤ aa B:=by
       rw [uu,c7];refine af ((h2 f hf hn h z h0 hh).trans ?_)
       have h5:‖h‖^ (2/3:ℝ)≤ 1:=rpow_le_one (aJ _) hh (by norm_num)
       have h6:=az.1 (hN2 h3)
       have h7:0≤ max C2 0:=bn _ _
       calc
        _≤ max C2 0* (1+ max ρ 0)^ (1/3:ℝ)* 1:=by
          gcongr
          ·exact bp _ _
          ·exact h6.trans (bp _ _)
        _= _:=bW _
      have h8:uu f h z≤ aa (B^ (1- k))* uu f h z^ k:=by
       calc
        uu f h z= uu f h z^ (1- k)* uu f h z^ k:=by rw [← ci _ _ q0.le k0.le];simp
        _≤ _:=by rw [← ao B0 q0.le];gcongr
      calc
       _≤ aa (B^ (1- k))* uu f h z^ k* kn k s:=by gcongr;unfold kn;exact df
       _= _:=by rw [ENNReal.ofNNReal_toNNReal];ring
     ·refine bD ?_ (bD (ENNReal.le_tsum i) df)
      rw [ag h3,bS];gcongr;unfold ks;exact af (min_le_right _ _)
   _= _:=by
     rw [aK (by fun_prop),ay _ m6,lintegral_tsum fun i=> (m5 i).aemeasurable];rfl
 unfold Maj;rw [if_pos hy]
 refine (bu n1 n2).trans (bz ?_)
 push_cast;ring
lemma nearB {p k:ℝ} {r:ℕ} (hp:3< p) (hp':p< 6) (H:Hyp p) (k0:0< k) (k1:k< 1) (hr:2≤ r) (hrp:(r:ℝ)≤ p- 1) {S:ℝ} (hS:1≤ S) (ρ:ℝ) :
  ∃ C:ℝ≥0,∀ f,LL1 f→ Norm1 f→ ∀ h:Pl,h≠ 0→ ‖h‖≤ 1→ ∀ L:Pl ≃L[ℝ] Pl,av (L:Pl →ₗ[ℝ] Pl)= S^ 2→ Norm1 (pull L f) →
  (∀ x,‖L.symm x‖≤ ‖x‖)→ {z | ‖L.symm z‖≤ 1}⊆ ac 0 ρ →
  ∫⁻ q,lk (kn k) ({z | ‖L.symm z‖≤ 1}.indicator fun z=> uu f h z^ k) q^ r ∂(nW f h)≤ C* aa ((‖h‖^ (k* k))^ r) ∧
  ∀ q,lk (kn k) ({z | ‖L.symm z‖≤ 1}.indicator fun z=> uu f h z^ k) q≤ C* aa (‖h‖^ (2/3* k)):=by
 have p0:0< p:=by linarith
 have r0:(0:ℝ)< r:=by positivity
 obtain ⟨C1,h1⟩:=V1 hp hp' H k0 k1
 obtain ⟨C2,h2⟩:=mWp hp hp' H ρ
 obtain ⟨C3,h3⟩:=wp4_V
 set κ:=∫⁻ s,kn k s with hκ
 have κt:κ≠ ⊤:=kn_i k1
 set a:ℝ:=k* r/ p with ha
 have a0:0≤ a:=by positivity
 set c:ℝ:=1- a- 1/p with hc
 have c0:0≤ c:=by
  have:a+ 1/p≤ 1:=by rw [ha,← add_div,div_le_one p0];nlinarith
  linarith
 set Y:ℝ:=(S* (S^ (2/p- 1))^ k)^ p with hY
 have S0:0< S:=by linarith
 set V:=aE (ac (0:Pl) ρ) with hV
 have Vt:V≠ ⊤:=c5.ne
 set B:ℝ:=max C3 0* (1+ max ρ 0)^ (1/3:ℝ) with hB
 have m3:0≤ max C3 0:=bn _ _
 have mρ:0≤ max ρ 0:=bn _ _
 have B0:0≤ B:=by positivity
 set K1:ℝ≥0∞:=κ^ r* ((aa (S^ 2)* (C1* aa Y))^ a* (C2:ℝ≥0∞)^ (1/p)* V^ c) with hK1
 have b0:0≤ 1/p:=by positivity
 have K1t:K1≠ ⊤:=by finiteness
 refine ⟨(K1+ κ* aa (B^ k)).toNNReal,fun f hf hn h h0 hh L hd hnL hL hN=> ?_⟩
 rw [aZ (by finiteness)]
 have hu:=uu_m hf.toLL h0
 have H0:0< ‖h‖:=aW.2 h0
 set N:Set Pl:={z | ‖L.symm z‖≤ 1} with hNd
 have mN:MeasurableSet N:=bq (by fun_prop) an
 have mU:Measurable (N.indicator fun z=> uu f h z^ k):=(hu.pow_const k).indicator mN
 have mw:=mW_m hf.toLL h
 constructor
 ·have hNe:N= L '' ac 0 1:=by
   ext z;simp only [hNd,dg,mem_image,az]
   exact ⟨fun h=> ⟨_,h,by simp⟩,fun ⟨x,hx,e⟩=> by rw [← e];simpa using hx⟩
  have e1:∫⁻ z in N,uu f h z^ p≤ aa (S^ 2)* (C1* aa Y)* aa ((‖h‖^ k)^ p):=by
   have:=lintegral_image_eq_lintegral_abs_det_fderiv_mul (aE:dr Pl) (aA (x:=(0:Pl)) (ε:=1))
    (f':=fun _=> (L:Pl →L[ℝ] Pl)) (fun x _=> (L:Pl →L[ℝ] Pl).hasFDerivAt.hasFDerivWithinAt) L.injective.injOn (fun z=> uu f h z^ p)
   simp only [ContinuousLinearEquiv.coe_coe] at this
   have e:|av (L:Pl →ₗ[ℝ] Pl)| = S^ 2:=by rw [hd,aI (by positivity)]
   rw [hNe,this,aq _ _ au]
   refine (bP (bz (congrArg _ e)) (h1 f hf hn h h0 hh L S hS hd hnL hL)).trans (bz ?_)
   rw [ck (by positivity) H0.le,← aL S,ck (by positivity) (by positivity),ad (by positivity)];ring
  refine (nearL hf.toLL h (kn_m k) mU hr).trans ?_
  refine bD ?_ (mul_le_mul_left (dl:K1≤ _) _)
  have e2:∫⁻ z,N.indicator (fun z=> uu f h z^ k) z^ r* mW f h z= ∫⁻ z in N,(uu f h z^ p)^ a* (mW f h z^ p)^ (1/p)* (1:ℝ≥0∞)^ c:=by
   rw [← aM mN]
   refine aB fun z=> ?_
   by_cases hz:z∈ N
   ·rw [ag hz,ag hz,← bV,← bV,ENNReal.one_rpow,bW,mul_one_div_cancel p0.ne',ENNReal.rpow_one,
     ha,mul_div_cancel₀ _ p0.ne',bV,bx]
   ·rw [ai hz,ai hz,zero_pow (by omega),zero_mul]
  rw [e2,hK1,aL (κ^ r)]
  gcongr
  calc
   _≤ _:=hold3 (hu.pow_const p) (mw.pow_const p) an a0 b0 c0 (by rw [hc];ring)
   _≤ (aa (S^ 2)* (C1* aa Y)* aa ((‖h‖^ k)^ p))^ a* (C2:ℝ≥0∞)^ (1/p)* V^ c:=by
     gcongr
     ·exact (bi hN).trans (h2 f hf hn h hh)
     ·rw [setLIntegral_one];exact bU hN
   _= _:=by
     rw [ak _ _ a0,ao (by positivity) a0]
     have:((‖h‖^ k)^ p)^ a= (‖h‖^ (k* k))^ r:=by
      rw [← aQ,← bk H0.le,← bk H0.le,← bk H0.le,ha];congr 1;field_simp
     rw [this];ring
 ·intro q
  have e3:∀ z,N.indicator (fun z=> uu f h z^ k) z≤ aa (B^ k)* aa (‖h‖^ (2/3* k)):=by
   intro z
   by_cases hz:z∈ N
   ·rw [ag hz,bk H0.le,← ad (by positivity),← ck B0 (by positivity),← ao (by positivity) k0.le]
    refine a8 ?_ k0.le
    rw [uu,c7];refine af ((h3 f hf hn h z h0 hh).trans ?_)
    have h6:=az.1 (hN hz)
    rw [hB];gcongr
    ·exact bp _ _
    ·exact h6.trans (bp _ _)
   ·rw [ai hz];exact du
  calc
   _≤ ∫⁻ s,kn k s* (aa (B^ k)* aa (‖h‖^ (2/3* k))):=ah fun s=> ax (e3 _) _
   _= κ* aa (B^ k)* aa (‖h‖^ (2/3* k)):=by rw [bl _ (kn_m k),aL]
   _≤ _:=by gcongr;exact df
open Filter Topology in
lemma core {p k q:ℝ} {r:ℕ} (hp:3< p) (hp':p< 6) (H:Hyp p) (k0:0< k) (k1:k< 1) (hr:2≤ r) (hrp:(r:ℝ)≤ p- 1)
  (q0:0≤ q) (q1:q≤ 1) (hd:0< gg p* (1- q)- ee p k* q) (hA:k* q+ 2/3* (1- q)≤ k* k) :
  ∃ C:ℝ≥0,∀ f,LL1 f→ Norm1 f→ ∀ h:Pl,h≠ 0→ ‖h‖≤ 1→ ∃ G:Pl × ℝ→ ℝ≥0∞,Measurable G ∧
  (∀ (y:Pl) t,‖y‖≤ 4→ Maj (Vh f h) y t≤ G (y,t)∧ G (y,t)≤ C* aa (‖h‖^ (2/3* k))) ∧
  ∫⁻ x,G x^ r ∂(nW f h)≤ C* aa ((‖h‖^ (k* q+ 2/3* (1- q)))^ r):=by
 have p0:0< p:=by linarith
 have hp3:0< 2/p:=by positivity
 have hp2:2/p< 1:=by rw [div_lt_one p0];linarith
 obtain ⟨b,c₁,b0,c0,hcov⟩:=wp6_cover hp hp' H
 obtain ⟨C6,h6⟩:=wp6_ecc hp hp' H
 have t1:Tendsto (fun S:ℝ=> C6* S^ (2/p- 1)) atTop (𝓝 (C6* 0)):=by
  have:=(tendsto_rpow_neg_atTop (y:=1- 2/p) (by linarith)).const_mul C6
  simpa using this
 rw [mul_zero] at t1
 obtain ⟨S₁,hS₁⟩:=eventually_atTop.1 ((t1.eventually (ge_mem_nhds zero_lt_one)).and ((tendsto_rpow_atTop (y:=1- 2/p) (by linarith)).eventually_ge_atTop (8* (2* c₁))))
 obtain ⟨S₀,hS₀,S01,hL⟩:=hcov S₁
 have S00:0< S₀:=by linarith
 set ρ:=C6* S₀^ (1+ 2/p) with hρ
 obtain ⟨C1,h1⟩:=farL (b:=b) (c₀:=2* c₁) hp hp' H k0 k1 hr hrp b0 (by positivity) q0 q1 hd
 obtain ⟨C2,h2⟩:=nearB hp hp' H k0 k1 hr hrp S01 ρ
 obtain ⟨C3,h3⟩:=Maj_le k0 k1 ρ
 refine ⟨((C3* C2+ C1)+ 2^ ((r:ℝ)- 1)* (C3^ r* C2+ C1):ℝ≥0),fun f hf hn h h0 hh=> ?_⟩
 obtain ⟨L,hL1,hL2,hL3,hL4,hL5⟩:=hL f hf hn
 have hu:=uu_m hf.toLL h0
 have H0:0< ‖h‖:=aW.2 h0
 set S:ℕ→ ℝ:=fun i=> S₀* 2^ i with hSd
 have Sle:∀ i,S₀≤ S i:=fun i=> le_mul_of_one_le_right S00.le (one_le_pow₀ (by norm_num))
 have S1:∀ i,1≤ S i:=fun i=> S01.trans (Sle i)
 have Sp:∀ i,0< S i:=fun i=> by linarith [S1 i]
 have hsy:∀ i x,‖(L i).symm x‖≤ ‖x‖:=fun i x=> by
  refine (h6 f hf hn (L i) (S i) (S1 i) (hL1 i).1 (hL1 i).2 x).2.trans ?_
  exact bv (aJ _) (hS₁ _ (hS₀.trans (Sle i))).1
 set N:Set Pl:={z | ‖(L 0).symm z‖≤ 1} with hN
 set E:ℕ→ Set Pl:=fun i=> {z | 1< ‖(L i).symm z‖∧ ‖(L (i+1)).symm z‖≤ 1} with hE
 have ms:∀ i,Measurable fun z:Pl=> ‖(L i).symm z‖:=fun i=> by fun_prop
 have mE:∀ i,MeasurableSet (E i):=fun i=> (measurableSet_lt an (ms i)).inter (bq (ms (i+1)) an)
 have mN:MeasurableSet N:=bq (ms 0) an
 have out:∀ i z,1< ‖(L i).symm z‖→ S i^ (1- 2/p)/ c₁< ‖z‖:=fun i z hz=> by
  by_contra hc
  obtain ⟨x,hx,e⟩:=hL4 i (az.2 (not_lt.1 hc))
  rw [← e,ContinuousLinearEquiv.symm_apply_apply] at hz
  exact absurd (az.1 hx) (not_le.2 hz)
 have hNs:ac 0 100⊆ N:=fun z hz=> by
  obtain ⟨x,hx,e⟩:=hL3 hz
  rw [hN,dg,← e,ContinuousLinearEquiv.symm_apply_apply];exact az.1 hx
 have d0:av (L 0:Pl →ₗ[ℝ] Pl)= S₀^ 2:=by simpa using (hL1 0).1
 have hNb:N⊆ ac 0 ρ:=fun z hz=> by
  have:=(h6 f hf hn (L 0) S₀ S01 d0 (hL1 0).2 ((L 0).symm z)).1
  rw [ContinuousLinearEquiv.apply_symm_apply] at this
  refine az.2 (this.trans ?_)
  have hr0:0≤ ρ:=by
   have h7:=(h6 f hf hn (L 0) S₀ S01 d0 (hL1 0).2 h).1
   exact nonneg_of_mul_nonneg_left ((aJ _).trans h7) H0
  exact mul_le_of_le_one_right hr0 hz
 have hcv:∀ z,z∈ N∨ ∃ i,z∈ E i:=by
  intro z
  have t2:Tendsto (fun i:ℕ=> S i^ (1- 2/p)/ c₁) atTop atTop:=
   ((tendsto_rpow_atTop (by linarith)).comp ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num:(1:ℝ)< 2)).const_mul_atTop S00)).atTop_div_const c0
  obtain ⟨i,hi⟩:=(t2.eventually_ge_atTop ‖z‖).exists
  have hex:∃ i,‖(L i).symm z‖≤ 1:=⟨i,not_lt.1 fun hc=> absurd (out i z hc) (not_lt.2 hi)⟩
  classical
  rcases hj:Nat.find hex with _ | j
  ·left;have:=Nat.find_spec hex;rw [hj] at this;exact this
  ·right;refine ⟨j,not_le.1 (Nat.find_min hex (by omega)),?_⟩
   have:=Nat.find_spec hex;rw [hj] at this;exact this
 have hP:∀ i:ℕ,(2:ℝ)^ i≤ S (i+1)∧ Pc f p b (2* c₁) (L (i+1)) (S (i+1)) (E i):=by
  intro i
  have e2:S (i+1)^ (1- 2/p)/ (2* c₁)≤ S i^ (1- 2/p)/ c₁:=by
   have:S (i+1)= 2* S i:=by simp only [hSd,pow_succ];ring
   rw [this,ck (by norm_num) (Sp i).le,mul_div_mul_comm]
   refine bv (by have:=Sp i;positivity) ?_
   rw [div_le_one (by norm_num)]
   calc
    (2:ℝ)^ (1- 2/p)≤ 2^ (1:ℝ):=a9 (by norm_num) (by linarith)
    _= 2:=by norm_num
  refine ⟨?_,S1 _,(hL1 _).1,(hL1 _).2,hsy _,hL2 _,mE i,fun z hz=> ⟨hL5 i z hz.1 hz.2,hz.2⟩,?_,fun z hz=> e2.trans (out i z hz.1).le⟩
  ·calc
    (2:ℝ)^ i≤ 2^ (i+1):=pow_le_pow_right₀ (by norm_num) (by omega)
    _≤ _:=le_mul_of_one_le_left (by positivity) S01
  ·rw [cx (by positivity)];exact (hS₁ _ (hS₀.trans (Sle _))).2
 obtain ⟨f1,f2⟩:=h1 f hf hn h h0 hh hu _ _ _ hP
 obtain ⟨n1,n2⟩:=h2 f hf hn h h0 hh (L 0) d0 (hL1 0).2 (hsy 0) hNb
 set Q:=lk (kn k) (N.indicator fun z=> uu f h z^ k) with hQ
 have mQ:Measurable Q:=lk_m (kn_m k) ((hu.pow_const k).indicator mN)
 have mF:Measurable fun x=> ∑' i,lk ks ((E i).indicator (uu f h)) x:=Measurable.tsum fun i=> lk_m ks_m (hu.indicator (mE i))
 refine ⟨fun x=> C3* Q x+ ∑' i,lk ks ((E i).indicator (uu f h)) x,(mQ.const_mul _).add mF,fun y t hy=> ⟨h3 f hf hn h h0 hh N E mN mE hNs hNb hcv y t hy,?_⟩,?_⟩
 ·have e3:‖h‖^ (2/3:ℝ)≤ ‖h‖^ (2/3* k):=bX H0 hh (by linarith)
  calc
   _≤ C3* (C2* aa (‖h‖^ (2/3* k)))+ C1* aa (‖h‖^ (2/3* k)):=by
     exact bu (ax (n2 _) _) ((f2 y t hy).trans (ax (af e3) _))
   _= ((C3* C2+ C1:ℝ≥0):ℝ≥0∞)* aa (‖h‖^ (2/3* k)):=by push_cast;ring
   _≤ _:=mul_le_mul_left (ENNReal.coe_le_coe.2 dl) _
 ·have hr1:(1:ℝ)≤ r:=by exact_mod_cast (by omega:1≤ r)
  calc
   _≤ ∫⁻ x,2^ ((r:ℝ)- 1)* (C3^ r* Q x^ r+ (∑' i,lk ks ((E i).indicator (uu f h)) x)^ r) ∂(nW f h):=by
     refine ah fun x=> ?_
     have:=dA (C3* Q x) (∑' i,lk ks ((E i).indicator (uu f h)) x) hr1
     simpa only [bx,cO] using this
   _= 2^ ((r:ℝ)- 1)* (C3^ r* ∫⁻ x,Q x^ r ∂(nW f h)+ ∫⁻ x,(∑' i,lk ks ((E i).indicator (uu f h)) x)^ r ∂(nW f h)):=by
     rw [ay _ (by fun_prop),aK (by fun_prop),ay _ (by fun_prop)]
   _≤ 2^ ((r:ℝ)- 1)* (C3^ r* (C2* aa ((‖h‖^ (k* q+ 2/3* (1- q)))^ r))+ C1* aa ((‖h‖^ (k* q+ 2/3* (1- q)))^ r)):=by
     gcongr
     refine n1.trans ?_
     exact ax (af (bY (by positivity) (bX H0 hh hA) r)) _
   _= ((2^ ((r:ℝ)- 1)* (C3^ r* C2+ C1):ℝ≥0):ℝ≥0∞)* aa ((‖h‖^ (k* q+ 2/3* (1- q)))^ r):=by
     push_cast [da _ (by linarith:(0:ℝ)≤ (r:ℝ)- 1)];ring
   _≤ _:=mul_le_mul_left (ENNReal.coe_le_coe.2 df) _
lemma WW_t {f:ℝ→ ℝ→ ℝ} (hf:LL f) (h y:Pl):Measurable (WW f h y):=Measurable.of_uncurry_left (WW_m hf h)
lemma ZZ_m {f:ℝ→ ℝ→ ℝ} (hf:LL f) (h:Pl) {G:Pl × ℝ→ ℝ≥0∞} (hG:Measurable G) (r:ℕ) :
  Measurable fun y=> ∫⁻ t in Ico 0 π,WW f h y t* G (y,t)^ r:=by
 have:Measurable fun q:Pl × ℝ=> bF (WW f h) q* G q^ r:=(WW_m hf h).mul (hG.pow_const r)
 exact this.lintegral_prod_right'
lemma TT_e (f:ℝ→ ℝ→ ℝ) (h y:Pl):TT f h y= ∫⁻ t in Ico 0 π,WW f h y t* Maj (Vh f h) y t:=rfl
lemma jen {w g:ℝ→ ℝ≥0∞} (hw:Measurable w) (hg:Measurable g) {r:ℕ} (hr:2≤ r) :
  (∫⁻ t in Ico 0 π,w t* g t)^ r≤ (∫⁻ t in Ico 0 π,w t)^ (r- 1)* ∫⁻ t in Ico 0 π,w t* g t^ r:=by
 have hr1:(1:ℝ)< r:=by exact_mod_cast hr
 have:=KJ (aE.restrict (Ico 0 π)) hw.aemeasurable hg.aemeasurable hr1
 simpa only [show (r:ℝ)- 1= ((r- 1:ℕ):ℝ) by rw [Nat.cast_sub (by omega)];simp,bx] using this
lemma TT_le {f:ℝ→ ℝ→ ℝ} (hf:LL f) {h y:Pl} {G:Pl × ℝ→ ℝ≥0∞} (hG:Measurable G) (hM:∀ t,Maj (Vh f h) y t≤ G (y,t)) {r:ℕ} (hr:2≤ r) :
  TT f h y^ r≤ mW f h y^ (r- 1)* ∫⁻ t in Ico 0 π,WW f h y t* G (y,t)^ r:=by
 have m2:Measurable fun t=> G (y,t):=hG.comp measurable_prodMk_left
 refine bD (bY du ?_ r) (jen (WW_t hf h y) m2 hr)
 rw [TT_e];exact ah fun t=> ax (hM t) _
lemma TT_s {f:ℝ→ ℝ→ ℝ} (hf:LL f) {h y:Pl} {c:ℝ≥0∞} (hM:∀ t,Maj (Vh f h) y t≤ c):TT f h y≤ mW f h y* c:=by
 rw [TT_e,mW,← bl _ (WW_t hf h y)];exact ah fun t=> ax (hM t) _
lemma split1 {T m Z c Λ Q:ℝ≥0∞} (h1:T^ 2≤ m* Z) (h2:T≤ m* c) (h3:Λ^ (39/20:ℝ)* Q= 1) :
  T^ 2≤ Λ* Z+ c^ 2* Q* m^ (79/20:ℝ):=by
 rcases le_total m Λ with h | h
 ·exact (h1.trans (mul_le_mul_left h _)).trans dl
 ·refine bD ?_ df
  have h4:m^ 2≤ Q* m^ (79/20:ℝ):=by
   calc
    m^ 2= Λ^ (39/20:ℝ)* Q* m^ 2:=by rw [h3,dh]
    _≤ m^ (39/20:ℝ)* Q* m^ 2:=by gcongr
    _= _:=by
     rw [mul_right_comm,← bx,← ci _ _ (by norm_num) (by norm_num),bS];norm_num
  calc
   _≤ (m* c)^ 2:=by gcongr
   _= c^ 2* m^ 2:=by rw [cO,bS]
   _≤ _:=by rw [aL];gcongr
lemma pw3 {T m Z:ℝ≥0∞} (h:T^ 3≤ m^ (3- 1)* Z):T^ 2≤ (m^ 4)^ (1/3:ℝ)* Z^ (2/3:ℝ)* (1:ℝ≥0∞)^ (0:ℝ):=by
 have h3:=a8 h (by norm_num:(0:ℝ)≤ 2/3)
 rw [ak _ _ (by norm_num)] at h3
 simp only [← bx,← bV] at h3 ⊢
 norm_num at h3 ⊢;exact h3
lemma sub34:ac (0:Pl) 3⊆ ac 0 4:=aG (by norm_num)
lemma wp7_stage1 (h:Hyp (79/20)):Stage (77/100):=by
 obtain ⟨C,hC⟩:=core (k:=999/1000) (q:=19/40) (r:=2) (by norm_num) (by norm_num) h (by norm_num) (by norm_num) bJ (by norm_num) (by norm_num) (by norm_num)
  (by unfold gg ee;norm_num) (by norm_num)
 obtain ⟨D,hD⟩:=mWp (by norm_num) (by norm_num) h 4
 refine ⟨((C+ C^ 2* D:ℝ≥0):ℝ),fun f hf hn h h0 hh=> ?_⟩
 have h1:‖h‖≤ 1:=hh.trans (by norm_num)
 have H0:0< ‖h‖:=aW.2 h0
 obtain ⟨G,mG,hG,hI⟩:=hC f hf hn h h0 h1
 have mw:=mW_m hf.toLL h
 set Z:Pl→ ℝ≥0∞:=fun y=> ∫⁻ t in Ico 0 π,WW f h y t* G (y,t)^ 2 with hZ
 have mZ:Measurable Z:=ZZ_m hf.toLL h mG 2
 have IZ:∫⁻ y in ac (0:Pl) 4,Z y≤ C* aa ((‖h‖^ ((999/1000:ℝ)* (19/40)+ 2/3* (1- 19/40)))^ 2):=by
  rw [nW_l hf.toLL h (mG.pow_const 2)] at hI;exact hI
 set Λ:=aa (‖h‖^ (-(107/1000):ℝ)) with hΛ
 set Q:=aa (‖h‖^ ((107/1000:ℝ)* (39/20))) with hQ
 have ΛQ:Λ^ (39/20:ℝ)* Q= 1:=by
  rw [hΛ,hQ,ao (by positivity) (by norm_num),← ad (by positivity),← bk H0.le,← bM H0];norm_num
 set R:=aa (‖h‖^ (2/3* (999/1000):ℝ)) with hR
 have pt:∀ y∈ ac (0:Pl) 4,TT f h y^ 2≤ Λ* Z y+ (C* R)^ 2* Q* mW f h y^ (79/20:ℝ):=fun y hy=> by
  have hy:=az.1 hy
  have h2:=TT_le hf.toLL mG (fun t=> (hG y t hy).1) bJ
  rw [show 2- 1= 1 from rfl,pow_one] at h2
  exact split1 h2 (TT_s hf.toLL fun t=> (hG y t hy).1.trans (hG y t hy).2) ΛQ
 calc
  _≤ ∫⁻ y in ac (0:Pl) 4,(Λ* Z y+ (C* R)^ 2* Q* mW f h y^ (79/20:ℝ)):=
    (bi sub34).trans (bb aA pt)
  _≤ Λ* (C* aa ((‖h‖^ ((999/1000:ℝ)* (19/40)+ 2/3* (1- 19/40)))^ 2))+ (C* R)^ 2* Q* D:=by
    rw [aK (by fun_prop),ay _ mZ,ay _ (by fun_prop)]
    gcongr;exact hD f hf hn h h1
  _= C* aa (‖h‖^ (30841/20000:ℝ))+ C^ 2* D* aa (‖h‖^ (30813/20000:ℝ)):=by
    have e1:Λ* aa ((‖h‖^ ((999/1000:ℝ)* (19/40)+ 2/3* (1- 19/40)))^ 2)= aa (‖h‖^ (30841/20000:ℝ)):=by
     rw [hΛ,← ad (by positivity),← aQ,← bk H0.le,← bM H0];congr 2;push_cast;norm_num
    have e2:R^ 2* Q= aa (‖h‖^ (30813/20000:ℝ)):=by
     rw [hR,hQ,← bG (by positivity),← ad (by positivity),← aQ,← bk H0.le,← bM H0];congr 2;push_cast;norm_num
    rw [← e1,← e2];ring
  _≤ C* aa (‖h‖^ (2* (77/100):ℝ))+ C^ 2* D* aa (‖h‖^ (2* (77/100):ℝ)):=by
    have e3:∀ x:ℝ,2* (77/100)≤ x→ aa (‖h‖^ x)≤ aa (‖h‖^ (2* (77/100):ℝ)):=fun x hx =>
     af (bX H0 h1 hx)
    exact bu (ax (e3 _ (by norm_num)) _) (ax (e3 _ (by norm_num)) _)
  _= _:=by rw [ad (by positivity),ENNReal.ofReal_coe_nnreal];push_cast;ring
lemma wp7_stage2 (h:Hyp (91/20)):Stage (89/100):=by
 obtain ⟨C,hC⟩:=core (k:=999/1000) (q:=69/100) (r:=3) (by norm_num) (by norm_num) h (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  (by unfold gg ee;norm_num) (by norm_num)
 obtain ⟨D,hD⟩:=mWp (by norm_num) (by norm_num) h 4
 set V:=aE (ac (0:Pl) 4) with hV
 have Vt:V≠ ⊤:=c5.ne
 set K:ℝ≥0∞:=(V+ D)^ (1/3:ℝ)* (C:ℝ≥0∞)^ (2/3:ℝ) with hK
 have Kt:K≠ ⊤:=by finiteness
 refine ⟨K.toReal,fun f hf hn h h0 hh=> ?_⟩
 have h1:‖h‖≤ 1:=hh.trans (by norm_num)
 have H0:0< ‖h‖:=aW.2 h0
 obtain ⟨G,mG,hG,hI⟩:=hC f hf hn h h0 h1
 have mw:=mW_m hf.toLL h
 set Z:Pl→ ℝ≥0∞:=fun y=> ∫⁻ t in Ico 0 π,WW f h y t* G (y,t)^ 3 with hZ
 have mZ:Measurable Z:=ZZ_m hf.toLL h mG 3
 set a:ℝ:=(999/1000:ℝ)* (69/100)+ 2/3* (1- 69/100) with ha
 have IZ:∫⁻ y in ac (0:Pl) 4,Z y≤ C* aa ((‖h‖^ a)^ 3):=by
  rw [nW_l hf.toLL h (mG.pow_const 3)] at hI;exact hI
 have pt:∀ y∈ ac (0:Pl) 4,TT f h y^ 2≤ (mW f h y^ 4)^ (1/3:ℝ)* Z y^ (2/3:ℝ)* (1:ℝ≥0∞)^ (0:ℝ):=fun y hy =>
  pw3 (TT_le hf.toLL mG (fun t=> (hG y t (az.1 hy)).1) (r:=3) (by norm_num))
 have I4:∫⁻ y in ac (0:Pl) 4,mW f h y^ 4≤ V+ D:=by
  calc
   _≤ ∫⁻ y in ac (0:Pl) 4,(1+ mW f h y^ (91/20:ℝ)):=by
     refine ah fun y=> ?_
     rcases le_total (mW f h y) 1 with h2 | h2
     ·exact (pow_le_one₀ du h2).trans dl
     ·refine bD ?_ df
      rw [← bx];exact ENNReal.rpow_le_rpow_of_exponent_le h2 (by norm_num)
   _≤ _:=by rw [aK an,setLIntegral_one];gcongr;exact hD f hf hn h h1
 calc
  _≤ ∫⁻ y in ac (0:Pl) 4,(mW f h y^ 4)^ (1/3:ℝ)* Z y^ (2/3:ℝ)* (1:ℝ≥0∞)^ (0:ℝ):=
    (bi sub34).trans (bb aA pt)
  _≤ _:=hold3 (mw.pow_const 4) mZ an (by norm_num) (by norm_num) bJ (by norm_num)
  _≤ (V+ D)^ (1/3:ℝ)* (C* aa ((‖h‖^ a)^ 3))^ (2/3:ℝ):=by rw [ENNReal.rpow_zero,bW];gcongr
  _= K* aa (‖h‖^ (2* a)):=by
    rw [ak _ _ (by norm_num),ao (by positivity) (by norm_num),hK,aL]
    congr 3;rw [← aQ,← bk H0.le,← bk H0.le];congr 1;push_cast;ring
  _≤ K* aa (‖h‖^ (2* (89/100):ℝ)):=by
    have:2* (89/100:ℝ)≤ 2* a:=by rw [ha];norm_num
    exact ax (af (bX H0 h1 this)) _
  _= _:=by rw [ad ENNReal.toReal_nonneg,ENNReal.ofReal_toReal Kt]
lemma w5n (z:Pl) (t:ℝ):ap ℝ z (nV t)= z 1* cos t- z 0* sin t:=by
 simp [nV,PiLp.inner_apply,Fin.sum_univ_two];ring
lemma BA {f:ℝ→ ℝ→ ℝ} (hf:LL f) (x:Pl) (l:ℝ) :
  ∫⁻ y in ac x l,aa (M f y)≤ aa (2*l)* mu f {q | |ap ℝ x (nV q.2)- q.1| ≤ l}:=by
 have mB:MeasurableSet (ac x l):=be.measurableSet
 have mS:MeasurableSet {q:ℝ × ℝ | |ap ℝ x (nV q.2)- q.1| ≤ l}:=by
  simp only [w5n];exact bq (by fun_prop) an
 have h:=wp3_chord hf ((ac x l).indicator 1) (bZ.indicator mB) (fun _=> 1) an
 have e:∫⁻ y in ac x l,aa (M f y)= ∫⁻ z,∫⁻ t in Ico 0 π,(ac x l).indicator 1 z* 1* aa (A f z t):=by
  rw [← aM mB];refine aB fun z=> ?_
  by_cases hz:z∈ ac x l
  ·simp only [ag hz,Pi.one_apply,dh];exact M_l hf z
  ·simp [ai hz]
 rw [e,h,← bB,← aM mS]
 refine ah fun q=> ?_
 have i1:∀ s:ℝ,ap ℝ (x- (q.1• nV q.2+ s• eV q.2)) (nV q.2)= ap ℝ x (nV q.2)- q.1:=fun s=> by
  simp only [w5n];simp [nV,eV];linear_combination (-q.1)* bH q.2
 have i2:∀ s:ℝ,ap ℝ (x- (q.1• nV q.2+ s• eV q.2)) (eV q.2)= ap ℝ x (eV q.2)- s:=fun s=> by
  simp [PiLp.inner_apply,Fin.sum_univ_two,nV,eV];linear_combination (-s)* bH q.2
 have n1:‖nV q.2‖= 1:=by simp [nV,EuclideanSpace.norm_eq,Fin.sum_univ_two]
 have n2:‖eV q.2‖= 1:=by simp [eV,EuclideanSpace.norm_eq,Fin.sum_univ_two]
 have k:∀ s:ℝ,q.1• nV q.2+ s• eV q.2∈ ac x l→ |ap ℝ x (nV q.2)- q.1| ≤ l∧ |ap ℝ x (eV q.2)- s| ≤ l:=fun s hs=> by
  rw [mem_closedBall_iff_norm'] at hs
  have a:=bC (x- (q.1• nV q.2+ s• eV q.2)) (nV q.2);have b:=bC (x- (q.1• nV q.2+ s• eV q.2)) (eV q.2)
  rw [i1,n1,bW] at a;rw [i2,n2,bW] at b;exact ⟨a.trans hs,b.trans hs⟩
 rw [dh]
 by_cases hq:q∈ {q:ℝ × ℝ | |ap ℝ x (nV q.2)- q.1| ≤ l}
 ·rw [ag hq,← Real.volume_closedBall (ap ℝ x (eV q.2)) l,← bw be.measurableSet]
  refine ah fun s=> ?_
  by_cases hs:q.1• nV q.2+ s• eV q.2∈ ac x l
  ·rw [ag hs,ag (by rw [Metric.mem_closedBall,dist_comm,Real.dist_eq];exact (k s hs).2)];rfl
  ·rw [ai hs];exact du
 ·rw [ai hq]
  refine bz (lintegral_eq_zero_of_ae_eq_zero (aX _ fun s=> ?_))
  exact ai (fun hs=> hq (k s hs).1) _
lemma E1:∃ K:ℝ,1≤ K∧ ∀ f,LL1 f→ Norm1 f→ ∀ m,2*K≤ m→ ∀ G:Set Pl,MeasurableSet G→ G⊆ ac 0 2→ ∀ S:ℝ≥0∞,
  (∀ h:Pl,h≠ 0→ ‖h‖≤ (K/m)^3→ aE (G∩ {x | 1/4≤ del f h x})≤ S)→ aE (G∩ {x | m< M f x})≤ 2* S:=by
 obtain ⟨C,hC⟩:=wp4_N
 refine ⟨1+ 32*|C|,by linarith [al C],fun f hf hn m hm G mG hG S hS=> ?_⟩
 set K:=1+ 32*|C| with hK
 have K1:1≤ K:=by linarith [al C]
 have m0:0< m:=by linarith
 set a:=K/m with ha
 have a0:0< a:=by positivity
 have a1:a≤ 1/2:=by rw [ha,bN m0];linarith
 have am:m* a= K:=by rw [ha];field_simp
 have l0:0< a^3:=by positivity
 have l1:a^3≤ a^2:=by nlinarith [aU a]
 have cM:=M_c hf.toLL;have cd:=del_j hf.toLL
 have vB:∀ x:Pl,aE (ac x (a^3))= aa (π*a^6):=fun x=> by
  rw [EuclideanSpace.volume_closedBall_fin_two,← bG l0.le,← ad (by positivity)];congr 1;ring
 have good:∀ x∈ G,m< M f x→ aa (π*a^6/2)≤ aE {h:Pl | h∈ ac (0:Pl) (a^3)∧ 1/4≤ del f h x}:=fun x hx hM=> by
  have h1:aE {y | y∈ ac x (a^3)∧ m/2≤ M f y}≤ aa (π*a^6/2):=by
   have k1:aa (m/2)* aE {y | y∈ ac x (a^3)∧ m/2≤ M f y}≤ aa (m/2)* aa (π*a^6/2):=by
    have q:=mul_meas_ge_le_lintegral₀ (μ:=aE.restrict (ac x (a^3))) cM.measurable.ennreal_ofReal.aemeasurable (aa (m/2))
    have mm:MeasurableSet {y | aa (m/2)≤ aa (M f y)}:=bq an cM.measurable.ennreal_ofReal
    rw [Measure.restrict_apply mm] at q
    have es:{y | y∈ ac x (a^3)∧ m/2≤ M f y}⊆ {y | aa (m/2)≤ aa (M f y)}∩ ac x (a^3):=fun y hy=> ⟨af hy.2,hy.1⟩
    have x2:‖x‖≤ 10:=by have:=az.1 (hG hx);linarith
    have n:=hC f hf hn x (a^3) x2 l0 (by nlinarith)
    have e23:(a^3)^(2/3:ℝ)= a^2:=by rw [← aQ a 3,← bk a0.le,← aQ a 2];norm_num
    rw [e23] at n
    refine (bP bJ (bU es)).trans (q.trans ((BA hf.toLL x _).trans ((bP bJ n).trans ?_)))
    rw [← ad (by positivity),← ad (by positivity)]
    refine af ?_
    calc
     2*a^3*(C*(a^3+a^2))≤ 2*a^3*(abs C*(a^2+a^2)):=by gcongr;exact ch C
     _≤ (K/4*3)*a^5:=by rw [hK];nlinarith [al C,pow_pos a0 5]
     _≤ (K/4*π)*a^5:=by gcongr;exact Real.pi_gt_three.le
     _= m/2*(π*a^6/2):=by rw [← am];ring
   exact (ENNReal.mul_le_mul_iff_right (by simpa using m0) au).1 k1
  have h2:aE {h:Pl | h∈ ac (0:Pl) (a^3)∧ m/2≤ M f (x+h)}= aE {y | y∈ ac x (a^3)∧ m/2≤ M f y}:=by
   rw [← measure_preimage_add aE x {y | y∈ ac x (a^3)∧ m/2≤ M f y}];congr 1;ext h;simp [dist_eq_norm]
  have h3:ac (0:Pl) (a^3)⊆ {h:Pl | h∈ ac (0:Pl) (a^3)∧ 1/4≤ del f h x}∪ {h:Pl | h∈ ac (0:Pl) (a^3)∧ m/2≤ M f (x+h)}:=fun h hh=> by
   by_cases hc:m/2≤ M f (x+h)
   ·exact Or.inr ⟨hh,hc⟩
   ·refine Or.inl ⟨hh,?_⟩
    obtain ⟨d0,d1⟩:=wp1_mass hf x h
    have p:=M_nn hf.toLL (x+h)
    have u1:(M f x+ M f (x+h))/3≤ M f x- M f (x+h):=by linarith
    have u0:0< (M f x+ M f (x+h))/3:=by linarith
    have u2:=bY u0.le u1 2
    have u3:(M f x+ M f (x+h))^2/9*(2+ del f h x)≤ del f h x* (M f x+ M f (x+h))^2:=by
     refine bD ?_ d1;rw [show (M f (x+h)- M f x)^2= (M f x- M f (x+h))^2 by ring];gcongr;linarith
    have u4:0< (M f x+ M f (x+h))^2:=by nlinarith
    have:(2+ del f h x)/9≤ del f h x:=by
     refine le_of_mul_le_mul_left ?_ u4;linarith
    linarith
  have h4:=(bU h3).trans (measure_union_le (μ:=aE) _ _)
  rw [vB,h2] at h4
  have h5:=h4.trans (bu bJ h1)
  rw [← tsub_le_iff_right,← ENNReal.ofReal_sub _ (by positivity)] at h5
  refine bD (bz ?_) h5;congr 1;ring
 let Z:Set (Pl × Pl):={q | (q.1∈ G∧ m< M f q.1)∧ q.2∈ ac (0:Pl) (a^3)∧ 1/4≤ del f q.2 q.1}
 have mZ:MeasurableSet Z:=by
  refine ((bh mG).inter (measurableSet_lt an (cM.measurable.comp bh))).inter ((ba be.measurableSet).inter ?_)
  exact bq an (cd.comp continuous_swap).measurable
 have mX:MeasurableSet (G∩ {x | m< M f x}):=mG.inter (measurableSet_lt an cM.measurable)
 have lo:aa (π*a^6/2)* aE (G∩ {x | m< M f x})≤ (aE.prod aE) Z:=by
  rw [Measure.prod_apply mZ,← bB]
  refine bD (bb mX fun x hx=> (good x hx.1 hx.2).trans (bU fun h hh=> ?_)) (c4 (G∩ {x | m< M f x}) _)
  exact ⟨hx,hh⟩
 have hi:(aE.prod aE) Z≤ S* aa (π*a^6):=by
  rw [Measure.prod_apply_symm mZ,← vB 0,← bB,← aM be.measurableSet]
  refine ah fun h=> ?_
  by_cases hh:h∈ ac (0:Pl) (a^3)
  ·rw [ag hh]
   rcases eq_or_ne h 0 with rfl | h0
   ·refine (bz ?_).trans du
    rw [measure_eq_zero_iff_ae_notMem]
    refine aX _ fun x hx=> ?_
    have h9:1/4≤ del f 0 x:=hx.2.2
    rw [del,add_zero,hf.unit] at h9;norm_num at h9
   ·exact (bU (t:=G∩ {x | 1/4≤ del f h x}) fun x hx=> ⟨hx.1.1,hx.2.2⟩).trans (hS h h0 (az.1 hh))
  ·rw [ai hh,show (fun x=> (x,h)) ⁻¹' Z= ∅ from eq_empty_of_forall_notMem fun x hx=> hh hx.2.1,measure_empty]
 have e:aa (π*a^6)= aa (π*a^6/2)* 2:=by
  rw [← cW 2,← ad (by positivity)];congr 1;ring
 have fin:=lo.trans hi
 rw [e,bO,bS S] at fin
 exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 (by positivity)).ne' au).1 fin
lemma WS {g:Pl→ ℝ} (mg:Measurable g) (g0:∀ z,0≤ g z) (B:Set Pl) {p q m₀:ℝ} (hp:0< p) (hpq:p< q) (hm:0< m₀) (D:ℝ≥0∞)
  (h:∀ m,m₀≤ m→ aE (B∩ {x | m< g x})≤ D* aa (m^(-q))) :
  ∫⁻ x in B,aa (g x^ p)≤ aa (m₀^p)* aE B+ D* aa (p/(q-p)*m₀^(p-q)):=by
 have r:∀ t,(aE.restrict B) {a | t< g a}= aE (B∩ {x | t< g x}):=fun t=> by
  rw [Measure.restrict_apply (measurableSet_lt an mg),inter_comm]
 have hq:0< q- p:=sub_pos.2 hpq
 rw [lintegral_rpow_eq_lintegral_meas_lt_mul _ (aX _ g0) mg.aemeasurable hp,← Ioc_union_Ioi_eq_Ioi hm.le,lintegral_union bE (Set.disjoint_left.2 fun x h1 h2=> not_lt.2 h1.2 h2),mul_add]
 simp only [r]
 refine bu ?_ ?_
 ·have i:cK (fun t:ℝ=> t^(p-1)) (Ioc 0 m₀):=(bT hm.le).1 (cC (by linarith))
  calc
   _≤ aa p* ∫⁻ t in Ioc 0 m₀,aE B* aa (t^(p-1)):=by gcongr;exact inter_subset_left
   _≤ aa p* (aE B* aa (m₀^p/p)):=by
    rw [ay _ (by fun_prop),← aH i ((bK cn).mono fun t ht=> cN ht.1.le _),← aS hm.le,integral_rpow (Or.inl (by linarith)),sub_add_cancel,Real.zero_rpow hp.ne',sub_zero]
   _= _:=by rw [bO,← ad hp.le,mul_div_cancel₀ _ hp.ne',bS]
 ·have ha:p-1-q< -1:=by linarith
  calc
   _≤ aa p* ∫⁻ t in Ioi m₀,D* aa (t^(p-1-q)):=by
     gcongr aa p* ?_
     refine bb bE fun t ht=> ?_
     have ht:m₀< t:=ht
     have t0:0< t:=hm.trans ht
     refine (bP (h t ht.le) bJ).trans (bz ?_)
     rw [aL,← ad (by positivity),← bM t0];congr 3;ring
   _= _:=by
    rw [ay _ (by fun_prop),← aH (integrableOn_Ioi_rpow_of_lt ha hm) ((bK bE).mono fun t ht=> cN (hm.trans ht).le _),integral_Ioi_rpow_of_lt ha hm,bO,← ad hp.le]
    congr 2;rw [show p-1-q+1= -(q-p) by ring,neg_div_neg_eq,neg_sub];ring
lemma toH {p:ℝ} (hp:0≤ p) {K:ℝ≥0∞} (hK:K≠ ∞) (h:∀ f,LL1 f→ Norm1 f→ ∫⁻ z in ac (0:Pl) 1,aa (M f z^ p)≤ K):Hyp p:=by
 refine ⟨K.toReal,fun f hf hn=> ?_⟩
 rw [integral_eq_lintegral_of_nonneg_ae (aX _ fun z=> cN (M_nn hf.toLL z) _) ((M_c hf.toLL).rpow_const fun _=> Or.inr hp).aestronglyMeasurable]
 exact ENNReal.toReal_mono hK (h f hf hn)
lemma wp5_close {α p:ℝ} (hα:0< α) (hp:1≤ p) (h:p< 6* α) (hs:Stage α):Hyp p:=by
 obtain ⟨C,hC⟩:=hs
 obtain ⟨E,hE⟩:=wp2_E2
 obtain ⟨K,K1,hK⟩:=E1
 have K0:0< K:=by linarith
 let D:ℝ≥0∞:=2* (aa (E/1^4)* aa (|C| * K^(6*α)))
 refine toH (K:=aa ((2*K)^p)* aE (ac (0:Pl) 1)+ D* aa (p/(6*α-p)*(2*K)^(p-6*α))) (by linarith) ?_ fun f hf hn=> ?_
 ·have:aE (ac (0:Pl) 1)≠ ∞:=(bf (0:Pl) 1).measure_lt_top.ne
  simp only [D];finiteness
 refine WS (M_c hf.toLL).measurable (M_nn hf.toLL) _ (by linarith) h (by positivity) D fun m hm=> ?_
 have m0:0< m:=by linarith
 have a1:K/m≤ 1/2:=by rw [bN m0];linarith
 have l8:(K/m)^3≤ 1/8:=(bY (by positivity) a1 3).trans (by norm_num)
 refine (hK f hf hn m hm _ be.measurableSet (aG (by norm_num)) (aa (E/1^4)* aa (|C| * K^(6*α)* m^(-(6*α)))) fun k k0 hk=> ?_).trans (bz ?_)
 ·refine (hE 1 1 bJ one_pos bJ (by norm_num) f hf k k0 (by linarith)).1.trans (bP bJ ?_)
  refine (bi (aG (by norm_num))).trans ((hC f hf hn k k0 (hk.trans l8)).trans (af ?_))
  calc
   C* ‖k‖^(2*α)≤ |C| * ((K/m)^3)^(2*α):=by gcongr;exact ch C
   _= _:=by rw [← aQ,← bk (by positivity),Real.div_rpow K0.le m0.le,di m0.le];push_cast;rw [show 3*(2*α)= 6*α by ring];ring
 ·simp only [D];rw [ad (by positivity)];ring
lemma ab {a x:ℝ≥0∞} (h:a≠ ∞) (h1:a≤ x+ a/2):a≤ 2*x:=by
 have h2:a/2+ a/2≤ x+ a/2:=by rwa [ENNReal.add_halves]
 have h3:a/2≤ x:=ENNReal.le_of_add_le_add_right (by finiteness) h2
 calc
  a= a/2+ a/2:=(ENNReal.add_halves a).symm
  _≤ x+ x:=bu h3 h3
  _= 2*x:=(two_mul x).symm
def I2 (f:ℝ→ ℝ→ ℝ) (r:ℝ):ℝ≥0∞:=∫⁻ y in ac (0:Pl) r,aa (M f y^ 2)
lemma I2m (f:ℝ→ ℝ→ ℝ) {r s:ℝ} (h:r≤ s):I2 f r≤ I2 f s:=bi (aG h)
lemma I2t {f:ℝ→ ℝ→ ℝ} {r s:ℝ} {h:Pl} (hs:r+ ‖h‖≤ s):∫⁻ y in ac (0:Pl) r,aa (M f (y+h)^ 2)≤ I2 f s:=by
 have mB:∀ r,MeasurableSet (ac (0:Pl) r):=fun r=> be.measurableSet
 rw [I2,← aM (mB _),← aM (mB _),← lintegral_add_right_eq_self ((ac (0:Pl) s).indicator _) h]
 refine ah fun y=> ?_
 by_cases hy:y∈ ac (0:Pl) r
 ·rw [ag hy,ag]
  rw [az] at *;linarith [cQ y h]
 ·rw [ai hy];exact du
lemma lev:∃ C K:ℝ,0≤ C∧ 1≤ K∧ ∀ f,LL1 f→ Norm1 f→ ∀ r d m,1≤ r→ 0< d→ d≤ 1→ r+ d≤ 2→ K/d≤ m →
  aE (ac (0:Pl) r∩ {x | m< M f x})≤ aa (C/d^4)* I2 f (r+d)* aa (m^(-(397/100:ℝ))):=by
 obtain ⟨E,hE⟩:=wp2_E2
 obtain ⟨K,K1,hK⟩:=E1
 obtain ⟨c,c0,hc⟩:=wp4_D5 (ε:=1/200) (by norm_num) (by norm_num)
 have K0:0< K:=by linarith
 refine ⟨2*abs E*(c^2*K^(397/100:ℝ)*4),2*K,by positivity,by linarith,fun f hf hn r d m hr d0 d1 hrd hm=> ?_⟩
 have m1:2*K≤ m:=bD (by rw [cx d0];nlinarith) hm
 have m0:0< m:=by linarith
 have a1:K/m≤ d/2:=by rw [bN d0] at hm;rw [bN m0];linarith
 have a0:0< K/m:=by positivity
 have l8:(K/m)^3≤ d/2:=by
  have:(K/m)^3≤ (K/m)^1:=pow_le_pow_of_le_one a0.le (by linarith) (by norm_num)
  linarith
 have cM:=M_c hf.toLL;have p0:=M_nn hf.toLL
 refine (hK f hf hn m m1 _ be.measurableSet (aG (by linarith))
  (aa (|E|/d^4)* (aa (c^2*K^(397/100:ℝ)*m^(-(397/100:ℝ))*4)* I2 f (r+d))) fun h h0 hh=> ?_).trans (bz ?_)
 ·refine (hE r d hr d0 d1 (by linarith) f hf h h0 (by linarith)).1.trans (bP (af (by gcongr;exact ch E)) ?_)
  have e:(‖h‖^((2/3:ℝ)-1/200))^2≤ K^(397/100:ℝ)*m^(-(397/100:ℝ)):=by
   calc
    (‖h‖^((2/3:ℝ)-1/200))^2≤ (((K/m)^3)^((2/3:ℝ)-1/200))^2:=by gcongr
    _= _:=by rw [← aQ (K/m),← bk a0.le,← aQ,← bk a0.le,Real.div_rpow K0.le m0.le,di m0.le,dK];norm_num
  calc
   _≤ ∫⁻ y in ac (0:Pl) (r+d/2),aa (c^2*K^(397/100:ℝ)*m^(-(397/100:ℝ))*2)* (aa (M f y^ 2)+ aa (M f (y+h)^ 2)):=by
     refine bb be.measurableSet fun y hy=> ?_
     have hy:=az.1 hy
     refine (pow_le_pow_left' (hc f hf hn h y h0 (by linarith) (by linarith)).2 2).trans ?_
     have:=p0 y;have:=p0 (y+h)
     rw [← bG (by positivity),← aR (by positivity) (by positivity),← ad (by positivity)]
     refine af ?_
     calc
      _= c^2*(‖h‖^((2/3:ℝ)-1/200))^2*(M f y+ M f (y+h))^2:=by ring
      _≤ c^2*(K^(397/100:ℝ)*m^(-(397/100:ℝ)))*(2*(M f y^2+M f (y+h)^2)):=by gcongr;nlinarith [aU (M f y- M f (y+h))]
      _= _:=by ring
   _≤ aa (c^2*K^(397/100:ℝ)*m^(-(397/100:ℝ))*2)* (I2 f (r+d)+ I2 f (r+d)):=by
     rw [ay _ (by fun_prop),aK (by fun_prop)]
     gcongr
     ·exact I2m f (by linarith)
     ·exact I2t (by linarith)
   _= _:=by
     rw [← two_mul,← aL,← cW 2,← ad (by positivity)];congr 2;ring
 ·rw [show aa (2*abs E*(c^2*K^(397/100:ℝ)*4)/d^4)= aa 2* (aa (|E|/d^4)* aa (c^2*K^(397/100:ℝ)*4)) by
    rw [← ad (by positivity),← ad (by norm_num)];congr 1;ring,
   show c^2*K^(397/100:ℝ)*m^(-(397/100:ℝ))*4= c^2*K^(397/100:ℝ)*4*m^(-(397/100:ℝ)) by ring,ad (p:=c^2*K^(397/100:ℝ)*4) (by positivity),cW]
  ring
lemma L2:∃ X:ℝ≥0∞,X≠ ∞∧ ∀ f,LL1 f→ Norm1 f→ I2 f (3/2)≤ X:=by
 obtain ⟨C,K,C0,K1,hL⟩:=lev
 set k:=K+ 256*C with hk
 have k1:1≤ k:=by linarith
 have kp:0< k:=by linarith
 have fV:aE (ac (0:Pl) 2)≠ ∞:=(bf (0:Pl) 2).measure_lt_top.ne
 refine ⟨aa (4^6)* (2* (aa (k^6)* aE (ac (0:Pl) 2))),by finiteness,fun f hf hn=> ?_⟩
 have cM:=M_c hf.toLL
 have fI:I2 f 2≠ ∞:=by
  have i:cK (fun y=> M f y^ 2) (ac (0:Pl) 2):=(cM.pow 2).continuousOn.integrableOn_compact (bf _ _)
  exact i.lintegral_lt_top.ne
 let Ψ:ℝ≥0∞:=⨆ d:{d:ℝ // 0< d∧ d≤ 1/2},aa (d.1^6)* I2 f (2-2*d.1)
 have le:∀ d:ℝ,0< d→ d≤ 1/2→ aa (d^6)* I2 f (2-2*d)≤ Ψ:=fun d h1 h2=> le_iSup (fun d:{d:ℝ // 0< d∧ d≤ 1/2}=> aa (d.1^6)* I2 f (2-2*d.1)) ⟨d,h1,h2⟩
 have fP:Ψ≠ ∞:=by
  refine ne_top_of_le_ne_top fI (iSup_le fun ⟨d,h1,h2⟩=> ?_)
  calc
   _≤ 1* I2 f 2:=bP (ENNReal.ofReal_le_one.2 (pow_le_one₀ h1.le (by linarith))) (I2m f (by linarith))
   _= _:=dh _
 have st:Ψ≤ aa (k^6)* aE (ac (0:Pl) 2)+ Ψ/2:=by
  refine iSup_le fun ⟨d,d0,d1⟩=> ?_
  show aa (d^6)* I2 f (2-2*d)≤ _
  have kd:1≤ k/d:=by rw [cx d0];linarith
  have kd0:0< k/d:=by positivity
  have w:=WS cM.measurable (M_nn hf.toLL) (ac (0:Pl) (2-2*d)) (p:=2) (q:=397/100) (m₀:=(k/d)^3) (by norm_num) (by norm_num) (by positivity) (aa (C/d^4)* I2 f (2-2*d+d)) fun m hm =>
   hL f hf hn (2-2*d) d m (by linarith) d0 (by linarith) (by linarith) (bD (by
    have:(k/d)^1≤ (k/d)^3:=pow_le_pow_right₀ kd (by norm_num)
    have:K/d≤ k/d:=by gcongr;linarith
    linarith) hm)
  simp only [Real.rpow_two] at w
  have r1:(2:ℝ)/(397/100-2)*((k/d)^3)^((2:ℝ)-397/100)≤ 2*(d^4/k):=by
   have a:((k/d)^3)^((2:ℝ)-397/100)≤ ((k/d)^3)^(-(4/3):ℝ):=a9 (one_le_pow₀ kd) (by norm_num)
   have b:((k/d)^3)^(-(4/3):ℝ)= d^4/k^4:=by
    rw [← aQ (k/d),← bk kd0.le,show ((3:ℕ):ℝ)*(-(4/3))= -((4:ℕ):ℝ) by norm_num,di kd0.le,aQ,div_pow,inv_div]
   have c:d^4/k^4≤ d^4/k:=by gcongr;exact le_self_pow₀ k1 (by norm_num)
   have e:0≤ ((k/d)^3)^((2:ℝ)-397/100):=by positivity
   norm_num at a b e ⊢;linarith
  calc
   _≤ aa (d^6)* (aa (((k/d)^3)^2)* aE (ac (0:Pl) 2)+ aa (C/d^4)* I2 f (2-2*(d/2))* aa (2*(d^4/k))):=by
     refine bP bJ (w.trans (bu (bP bJ (bU (aG (by linarith)))) (bP (bz ?_) (af r1))))
     congr 2;ring
   _= aa (k^6)* aE (ac (0:Pl) 2)+ aa (128*C/k)* (aa ((d/2)^6)* I2 f (2-2*(d/2))):=by
     have e1:aa (k^6)= aa (d^6)* aa (((k/d)^3)^2):=by
      rw [← ad (by positivity)];congr 1;field_simp
     have e2:aa (128*C/k)* aa ((d/2)^6)= aa (d^6)* (aa (C/d^4)* aa (2*(d^4/k))):=by
      rw [← ad (by positivity),← ad (by positivity),← ad (by positivity)];congr 1;field_simp;ring
     rw [e1,← aL (aa (128*C/k)),e2];ring
   _≤ _:=by
     refine bu bJ ?_
     rw [ENNReal.div_eq_inv_mul]
     refine bP ?_ (le _ (by linarith) (by linarith))
     rw [← cW 2,← ENNReal.ofReal_inv_of_pos two_pos]
     refine af ?_
     rw [bN kp];linarith
 have q:=(le (1/4) (by norm_num) (by norm_num)).trans (ab fP st)
 calc
  I2 f (3/2)= aa (4^6)* (aa ((1/4)^6)* I2 f (2-2*(1/4))):=by
    rw [← aL,← ad (by norm_num)];norm_num
  _≤ _:=bP bJ q
lemma wp5_stage0:Hyp (79/20):=by
 obtain ⟨C,K,C0,K1,hL⟩:=lev
 obtain ⟨X,fX,hX⟩:=L2
 have fV:aE (ac (0:Pl) 1)≠ ∞:=(bf (0:Pl) 1).measure_lt_top.ne
 refine toH (K:=aa ((K/(1/2))^(79/20:ℝ))* aE (ac (0:Pl) 1)+ aa (C/(1/2)^4)* X* aa (79/20/(397/100-79/20)*(K/(1/2))^((79/20:ℝ)-397/100))) (by norm_num) (by finiteness) fun f hf hn=> ?_
 refine WS (M_c hf.toLL).measurable (M_nn hf.toLL) _ (by norm_num) (by norm_num) (by positivity) _ fun m hm=> ?_
 refine (hL f hf hn 1 (1/2) m bJ (by norm_num) (by norm_num) (by norm_num) hm).trans ?_
 gcongr
 exact (I2m f (by norm_num)).trans (hX f hf hn)
def ta (w:Pl):ℝ:=angle (rt w)
lemma ta_e (w:Pl):‖w‖• eV (ta w)= w:=by
 have h:‖w‖• nV (ta w)= rt w:=by have h:=nV_ang (rt w);rwa [rt_n] at h
 ext i;fin_cases i
 ·simpa [nV,eV,rt] using congrArg (fun z:Pl=> z 1) h
 ·simpa [nV,eV,rt] using congrArg (fun z:Pl=> z 0) h
lemma ta_m:Measurable ta:=Complex.measurable_arg.comp (by
  have:(fun w:Pl=> (⟨rt w 1,-rt w 0⟩:ℂ))= fun w=> ((w 0:ℝ):ℂ)+ ((w 1:ℝ):ℂ)* Complex.I:=by
   ext w;apply Complex.ext<;>simp [rt]
  rw [this];exact (by fun_prop:Continuous _).measurable)
lemma tra {f:ℝ→ ℝ→ ℝ} (hf:LL f) {L:Pl ≃L[ℝ] Pl} {S:ℝ} (hS:0< S) (hd:|av (L:Pl →ₗ[ℝ] Pl)| = S^ 2) (x:Pl)
  {Θ:ℝ→ ℝ≥0∞} (hm:Measurable Θ) (hΘ:∀ a b,eV a= eV b∨ eV a= -eV b→ Θ a= Θ b) :
  ∫⁻ t in Ico 0 π,aa (A (pull L f) x t)* Θ t =
   ∫⁻ t in Ico 0 π,aa (A f (L x) t)* (aa (S* ‖L.symm (eV t)‖)* Θ (ta (L.symm (eV t)))):=by
 have k:∀ (w w':Pl) (r:ℝ),r≠ 0→ w≠ 0→ w'= r• w→ Θ (ta w')= Θ (ta w):=fun w w' r hr hw e=> by
  have h1:=ta_e w;have h2:=ta_e w'
  have n:=aW.2 hw
  rw [e,bR,aP] at h2;nth_rw 3 [← h1] at h2
  rw [bS,mul_smul,smul_comm r] at h2
  have h3:=smul_right_injective Pl n.ne' h2
  rw [← e] at h3;change |r| • eV (ta w')= r• eV (ta w) at h3
  rcases lt_or_gt_of_ne hr with h | h
  ·rw [abs_of_neg h,neg_smul,← smul_neg] at h3
   exact hΘ _ _ (.inr (neg_eq_iff_eq_neg.1 (smul_right_injective Pl hr h3)))
  ·rw [aI h] at h3;exact hΘ _ _ (.inl (smul_right_injective Pl hr h3))
 have h:=C2h (g:=fun z=> aa ‖L.symm z‖* ps f (L x) z* Θ (ta (L.symm z)))
  (((L.symm.continuous.measurable.norm.ennreal_ofReal).mul (ps_m hf _)).mul (hm.comp (ta_m.comp L.symm.continuous.measurable)))
  (fun r z hr hz=> by
   rw [k (L.symm z) _ r hr.ne' (by simpa using hz) (map_smul _ _ _),map_smul,bR,aY hr.le,ad hr.le,ps_s f _ hr,← r12 hr];ring)
  (fun z hz=> by rw [k (L.symm z) (L.symm (-z)) (-1) (by norm_num) (by simpa using hz) (by simp),map_neg,norm_neg,ps_n hf _ hz]) L
 simp only [L.symm_apply_apply,n_e,ENNReal.ofReal_one,dh] at h
 have e:∀ t,Θ (ta (eV t))= Θ t:=fun t=> hΘ _ _ (.inl (by simpa [n_e] using ta_e (eV t)))
 simp only [e,hd] at h
 calc
  _= aa S* (aa (S^ 2)* ∫⁻ t in Ico 0 π,ps f (L x) (L (eV t))* Θ t):=by
    rw [← aL,← ad hS.le,← aq _ _ au]
    refine aB fun t=> ?_
    rw [pull_A hf hS hd,ad (by positivity),← aL];congr 3;ring
  _= _:=by
    rw [h,← aq _ _ au]
    refine cG co fun t ht=> ?_
    have e2:ps f (L x) (eV t)= aa (A f (L x) t):=by unfold ps;rw [rt_e,phi_n f _ ht];rfl
    simp only [e2,ad hS.le];ring
lemma ivl {g:ℝ→ ℝ} (hg:Continuous g) (h0:∀ t,0≤ g t):aa (∫ t in (0:ℝ)..π,g t)= ∫⁻ t in Ico 0 π,aa (g t):=by
 rw [aS bI.le,setLIntegral_congr Ico_ae_eq_Ioc,aH ((hg.intervalIntegrable _ _).1) (aX _ h0)]
lemma snn (a b:ℝ):|sin (a- b)| = |ap ℝ (eV a) (rt (eV b))|:=by rw [rt_e,inn,sin_sub];simp [eV,nV];ring_nf
lemma Ftr {f:ℝ→ ℝ→ ℝ} (hf:LL f) {L:Pl ≃L[ℝ] Pl} {S:ℝ} (hS:0< S) (hd:|av (L:Pl →ₗ[ℝ] Pl)| = S^ 2) (x:Pl) (t:ℝ) :
  S* ‖L.symm (eV t)‖* F (pull L f) x (ta (L.symm (eV t)))= F f (L x) t:=by
 have hf':=pull_LL hf L
 have nn:∀ {g:ℝ→ ℝ→ ℝ},LL g→ ∀ x t,0≤ F g x t:=fun {g} hg x t =>
  de bI.le fun s _=> aV (al _) (hg.pos _ _).le
 have e:∀ {g:ℝ→ ℝ→ ℝ},LL g→ ∀ x t,aa (F g x t)= ∫⁻ s in Ico 0 π,aa (A g x s)* aa |sin (t- s)|:=fun {g} hg x t=> by
  unfold F P;rw [ivl (g:=fun s=> |sin (t- s)| * A g x s) (by have:=hg.Ac x;fun_prop) fun s=> aV (al _) (hg.pos _ _).le]
  exact aB fun s=> by rw [bS,ad (p:=A g x s) (hg.pos _ _).le]
 set w:=L.symm (eV t) with hw
 rw [← ENNReal.ofReal_eq_ofReal_iff (aV (by positivity) (nn hf' _ _)) (nn hf _ _),ad (by positivity),e hf',e hf,
  tra hf hS hd x (Θ:=fun s=> aa |sin (ta w- s)|) (by fun_prop) (fun a b h=> by
   simp only [snn];rcases h with h | h<;>rw [h];rw [rt_neg,inner_neg_right,dC]),← aq _ _ au]
 refine aB fun s=> ?_
 have k:=det2 L w (L.symm (eV s))
 rw [hw,L.apply_symm_apply,L.apply_symm_apply,← hw] at k
 rw [snn t s,k,bc,hd,bO,← ad (by positivity),← ad (by positivity)]
 congr 2
 conv_rhs=> rw [← ta_e w,← ta_e (L.symm (eV s)),rt_sm,cA,inner_smul_right,bc,bc]
 rw [← snn];simp only [conj_trivial,abs_norm];ring
lemma HLt (g:Pl→ ℝ) (L:Pl ≃L[ℝ] Pl) (S:ℝ) (z:Pl) (t:ℝ) :
  HalfLap (fun y=> S* g (L.symm y)) z t= S* ‖L.symm (eV t)‖* HalfLap g (L.symm z) (ta (L.symm (eV t))):=by
 set w:=L.symm (eV t) with hw
 have c:0< ‖w‖:=aW.2 (by simpa [hw] using eV_0 t)
 have h:=integral_comp_mul_left_Ioi (fun s=> (2* g (L.symm z)- g (L.symm z+ s• eV (ta w))- g (L.symm z- s• eV (ta w)))/ s^ 2) 0 c
 rw [mul_zero,smul_eq_mul] at h
 unfold HalfLap
 rw [show ∀ I:ℝ,S* ‖w‖* (1/ π* I)= 1/ π* (S* ‖w‖^ 2* (‖w‖⁻¹* I)) from fun I => by field_simp,← h]
 refine congrArg (1/ π* ·) (Eq.trans (integral_congr_ae (aX _ fun s=> ?_)) (aO _ _))
 beta_reduce
 simp only [map_add,map_sub,map_smul,← hw]
 rw [show s• w= (‖w‖* s)• eV (ta w) by rw [bS,mul_smul,ta_e]]
 rcases eq_or_ne s 0 with rfl | hs
 ·simp
 ·field_simp
def DF (f:ℝ→ ℝ→ ℝ) (v z:Pl) (t:ℝ):ℝ:=F f (z+ v) t- F f z t
def AdmG (Φ:Pl→ ℝ→ ℝ):Prop:=∃ r₀:ℝ,∀ ε> 0,∃ g:Pl→ ℝ,ContDiff ℝ 2 g∧ tsupport g⊆ ac 0 r₀∧ ∀ z t,|Φ z t- HalfLap g z t| ≤ ε
def Ta (f:ℝ→ ℝ→ ℝ) (v:Pl) (Φ:Pl→ ℝ→ ℝ) (z:Pl):ℝ≥0∞:=∫⁻ t in Ico 0 π,aa ((A f z t+ A f (z+ v) t)* |Φ z t|)
def T0 (f:ℝ→ ℝ→ ℝ) (v:Pl) (Φ:Pl→ ℝ→ ℝ) (z:Pl):ℝ:=∫ t in (0:ℝ)..π,(A f z t+ A f (z+ v) t)* Φ z t
lemma cur {Ψ:Pl→ ℝ→ ℝ} (h:Continuous fun q:Pl × ℝ=> Ψ q.1 q.2) (z:Pl):Continuous (Ψ z):=h.comp (by fun_prop:Continuous fun t:ℝ=> (z,t))
lemma csu {g:Pl→ ℝ} {r:ℝ} (h:tsupport g⊆ ac 0 r):HasCompactSupport g:=
 (bf (0:Pl) r).of_isClosed_subset (isClosed_tsupport _) h
lemma AdmG.c {Φ:Pl→ ℝ→ ℝ} (h:AdmG Φ):Continuous fun q:Pl × ℝ=> Φ q.1 q.2:=by
 obtain ⟨r,h⟩:=h
 refine continuous_of_uniform_approx_of_continuous fun u hu=> ?_
 obtain ⟨ε,e0,he⟩:=Metric.mem_uniformity_dist.1 hu
 obtain ⟨g,h1,h2,h3⟩:=h (ε/ 2) (half_pos e0)
 exact ⟨_,HL_c h1 (csu h2),fun q=> he ((h3 q.1 q.2).trans_lt (half_lt_self e0))⟩
lemma AdmG.a {Φ:Pl→ ℝ→ ℝ} (h:AdmG Φ):∃ r₀:ℝ,∀ r,r₀≤ r→ Admissible r Φ:=by
 obtain ⟨r,h⟩:=h
 refine ⟨r,fun r' hr ε he=> ?_⟩
 obtain ⟨g,h1,h2,h3⟩:=h ε he
 exact ⟨g,h1,h2.trans (aG hr),fun z _=> h3 z⟩
lemma AdmG.m {Φ Ψ:Pl→ ℝ→ ℝ} (h:AdmG Φ) (h':AdmG Ψ):AdmG fun z t=> (Φ z t+ Ψ z t)/ 2:=by
 obtain ⟨r,h⟩:=h;obtain ⟨r',h'⟩:=h'
 refine ⟨max r r',fun ε he=> ?_⟩
 obtain ⟨g,h1,h2,h3⟩:=h ε he
 obtain ⟨g',h1',h2',h3'⟩:=h' ε he
 refine ⟨fun z=> (g z+ g' z)/ 2,(h1.add h1').div_const 2,closure_minimal (fun z hz=> ?_) be,fun z t=> ?_⟩
 ·by_contra hc
  have a:g z= 0:=by_contra fun h=> hc (aG (bp _ _) (h2 (subset_tsupport _ h)))
  have b:g' z= 0:=by_contra fun h=> hc (aG (bn _ _) (h2' (subset_tsupport _ h)))
  exact hz (by simp [a,b])
 ·have e:HalfLap (fun z=> (g z+ g' z)/ 2) z t= (HalfLap g z t+ HalfLap g' z t)/ 2:=by
   unfold HalfLap
   rw [← mul_add,← integral_add (gi h1 (csu h2) z t) (gi h1' (csu h2') z t),mul_div_assoc,← integral_div]
   congr 1;refine integral_congr_ae (aX _ fun s=> ?_);beta_reduce;ring
  rw [e,b9]
  have:=b9.1 (h3 z t);have:=b9.1 (h3' z t)
  constructor<;>linarith
section
variable {f:ℝ→ ℝ→ ℝ} (hf:LL1 f) (v:Pl)
include hf
lemma F_c:Continuous fun q:Pl × ℝ=> F f q.1 q.2:=by
 refine aD (f:=fun (q:Pl × ℝ) s=> |sin (q.2- s)| * A f q.1 s) ?_ 0 π
 have c:Continuous fun x:(Pl × ℝ) × ℝ=> (x.1.1,x.2):=(cF.comp cF).prodMk bt
 have d:Continuous fun x:(Pl × ℝ) × ℝ=> x.1.2- x.2:=(bt.comp cF).sub bt
 have h0:Continuous fun x:Pl × ℝ=> A f x.1 x.2:=by simpa using A_c hf.toLL 0
 have:=h0.comp c;simp only [Function.comp_def] at this
 exact (Real.continuous_sin.comp d).abs.mul this
lemma DF_c:Continuous fun q:Pl × ℝ=> DF f v q.1 q.2:=
 ((F_c hf).comp (by fun_prop:Continuous fun q:Pl × ℝ=> (q.1+ v,q.2))).sub (F_c hf)
lemma WD (z:Pl):∫ t in (0:ℝ)..π,(A f z t+ A f (z+ v) t)* DF f v z t= 0∧ ∫ t in (0:ℝ)..π,(A f (z+ v) t- A f z t)* DF f v z t= -(2* del f v z):=by
 obtain ⟨S,D,cS,cD,-,eD,eS,-,q1,q2,-,-,hU⟩:=w1_two hf z v
 have D1:=(hU D cD).1;have D2:=(hU D cD).2
 rw [q1] at D1;rw [QQ_comm,q2] at D2
 have hD:∀ t,DF f v z t= D t:=fun t=> (eD t).symm
 simp only [hD];constructor<;>linarith
lemma Tle {Ψ:Pl→ ℝ→ ℝ} (z:Pl) (hΨ:Continuous (Ψ z)) {w:ℝ→ ℝ} (hw:∀ t,|w t| ≤ A f z t+ A f (z+ v) t) :
  aa |∫ t in (0:ℝ)..π,w t* Ψ z t| ≤ Ta f v Ψ z:=by
 have c:=((hf.toLL.Ac z).add (hf.toLL.Ac (z+ v))).mul hΨ.abs
 have p0:∀ z t,0≤ A f z t:=fun z t=> (hf.pos _ _).le
 rw [Ta,← ivl (g:=fun t=> (A f z t+ A f (z+ v) t)* |Ψ z t|) c fun t=> aV (add_nonneg (p0 _ _) (p0 _ _)) (al _)]
 exact af (dF (f:=fun t=> w t* Ψ z t) bI.le (aX _ fun t _=> by
  rw [norm_mul];exact aC (hw t) (al _)) (c.intervalIntegrable _ _))
end
lemma Adt {Φ':Pl→ ℝ→ ℝ} (h:AdmG Φ') (L:Pl ≃L[ℝ] Pl) {S:ℝ} (hS:0< S) :
  AdmG fun z t=> S* ‖L.symm (eV t)‖* Φ' (L.symm z) (ta (L.symm (eV t))):=by
 obtain ⟨r,h⟩:=h
 have wb:∀ t,‖L.symm (eV t)‖≤ ‖(L.symm:Pl →L[ℝ] Pl)‖:=fun t=> by simpa [n_e] using (L.symm:Pl →L[ℝ] Pl).le_opNorm (eV t)
 refine ⟨‖(L:Pl →L[ℝ] Pl)‖* r,fun ε he=> ?_⟩
 set k:=S* ‖(L.symm:Pl →L[ℝ] Pl)‖
 have k0:0≤ k:=by positivity
 obtain ⟨g,g1,g2,g3⟩:=h (ε/ (k+ 1)) (by positivity)
 refine ⟨fun y=> S* g (L.symm y),cZ.mul (g1.comp L.symm.contDiff),closure_minimal (fun z hz=> ?_) be,fun z t=> ?_⟩
 ·have:=g2 (subset_tsupport _ (right_ne_zero_of_mul hz:g (L.symm z)≠ 0))
  rw [az] at this ⊢
  have h2:=(L:Pl →L[ℝ] Pl).le_opNorm (L.symm z)
  simp only [ContinuousLinearEquiv.coe_coe,L.apply_symm_apply] at h2
  exact h2.trans (by gcongr)
 ·rw [HLt,← mul_sub,bc,bm (by positivity)]
  calc
   _≤ k* (ε/ (k+ 1)):=dw (aw (wb t) hS.le) (g3 _ _) (al _) k0
   _≤ ε:=by rw [mul_div_assoc',bN (by positivity)];nlinarith
lemma bdl {f:ℝ→ ℝ→ ℝ} (hf:LL f) {L:Pl ≃L[ℝ] Pl} {S:ℝ} (hS:0< S) (hd:|av (L:Pl →ₗ[ℝ] Pl)| = S^ 2) (v:Pl)
  {η:Pl→ ℝ} {E ρ:ℝ} (H:Cut η E ρ) (z:Pl) :
  Ta f v (fun z t=> S* ‖L.symm (eV t)‖* Err η (Vh (pull L f) (L.symm v)) (L.symm z) (ta (L.symm (eV t)))) z≤ aa E* TT (pull L f) (L.symm v) (L.symm z):=by
 have hf':=pull_LL hf L
 obtain ⟨-,-,cV,-⟩:=VQ hf' (L.symm v)
 have cE:=Err_c H.cd H.c hf' (L.symm v)
 set V:=Vh (pull L f) (L.symm v) with hV
 set x:=L.symm z with hx
 set Θ:ℝ→ ℝ≥0∞:=fun t=> aa |Err η V x t| with hΘ
 have mΘ:Measurable Θ:=(cE.comp (by fun_prop:Continuous fun t:ℝ=> (x,t))).abs.measurable.ennreal_ofReal
 have sΘ:∀ a b,eV a= eV b∨ eV a= -eV b→ Θ a= Θ b:=fun a b hab=> by
  simp only [Θ,Err]
  rcases hab with h | h<;>rw [h]
  simp only [smul_neg,sub_neg_eq_add,← sub_eq_add_neg,add_comm ((η x- η (x- _))* _)]
 have t1:=tra hf hS hd x mΘ sΘ
 have t2:=tra hf hS hd (x+ L.symm v) mΘ sΘ
 rw [map_add,hx,L.apply_symm_apply,L.apply_symm_apply,← hx] at t2;rw [hx,L.apply_symm_apply,← hx] at t1
 have p0:∀ {g:ℝ→ ℝ→ ℝ},LL g→ ∀ z t,0≤ A g z t:=fun hg z t=> (hg.pos _ _).le
 have mw:Measurable fun t=> aa (S* ‖L.symm (eV t)‖):=by have:=eV_c;fun_prop
 have mt:Measurable fun t=> Θ (ta (L.symm (eV t))):=mΘ.comp (ta_m.comp (L.symm.continuous.comp eV_c).measurable)
 calc
  _= (∫⁻ t in Ico 0 π,aa (A (pull L f) x t)* Θ t)+ ∫⁻ t in Ico 0 π,aa (A (pull L f) (x+ L.symm v) t)* Θ t:=by
    rw [t1,t2]
    refine Eq.trans (aB fun t=> ?_) (aK ((hf.Ac z).measurable.ennreal_ofReal.mul (mw.mul mt)) _)
    simp only [Pi.mul_apply];rw [← add_mul,← aR (p0 hf _ _) (p0 hf _ _),ad (add_nonneg (p0 hf _ _) (p0 hf _ _)),bc,bm (by positivity:0≤ S* ‖L.symm (eV t)‖),ad (by positivity)]
  _= ∫⁻ t in Ico 0 π,aa (A (pull L f) x t+ A (pull L f) (x+ L.symm v) t)* Θ t:=by
    refine (aK ((hf'.Ac x).measurable.ennreal_ofReal.mul mΘ) _).symm.trans (aB fun t=> ?_)
    simp only [Pi.mul_apply];rw [← add_mul,← aR (p0 hf' _ _) (p0 hf' _ _)]
  _≤ _:=by
    rw [TT,← aq _ _ au]
    refine ah fun t=> ?_
    rw [bO]
    exact bP bJ (B6 H.e1 H.s2 H.s1 H.b (fun z hz=> H.o z (H.r1.trans_lt hz)) cV _ t)
lemma fr2 {f:ℝ→ ℝ→ ℝ} (hf:LL1 f) {v:Pl} {Φ E':Pl→ ℝ→ ℝ} {κ:Pl→ ℝ} {B:Pl→ ℝ≥0∞} (hΦ:AdmG Φ) (key:∀ z t,Φ z t= κ z* DF f v z t+ E' z t)
  (bd:∀ z,Ta f v E' z≤ B z):(∀ z,aa |T0 f v Φ z| ≤ B z)∧ ∀ z,κ z= 1→ Ta f v (fun z t=> Φ z t- DF f v z t) z≤ B z:=by
 refine ⟨fun z=> ?_,fun z hz=> bD (bz (aB fun t=> by beta_reduce;rw [key,hz];congr 3;ring)) (bd z)⟩
 have cD:Continuous (DF f v z):=cur (Ψ:=DF f v) (DF_c hf v) z
 have cE':Continuous (E' z):=by
  have:=(cur hΦ.c z).sub (a7.mul cD:Continuous fun t=> κ z* DF f v z t)
  exact this.congr fun t=> by change Φ z t- κ z* DF f v z t= _;rw [key];ring
 have c:=(hf.toLL.Ac z).add (hf.toLL.Ac (z+ v))
 have e:T0 f v Φ z= ∫ t in (0:ℝ)..π,(A f z t+ A f (z+ v) t)* E' z t:=by
  have i1:IntervalIntegrable (fun t=> κ z* ((A f z t+ A f (z+ v) t)* DF f v z t)) aE 0 π:=(a7.mul (c.mul cD)).intervalIntegrable _ _
  have i2:IntervalIntegrable (fun t=> (A f z t+ A f (z+ v) t)* E' z t) aE 0 π:=(c.mul cE').intervalIntegrable _ _
  have a:=cf i1 i2
  rw [bg,(WD hf v z).1,mul_zero,zero_add] at a
  rw [← a,T0];congr 1;ext t;rw [key];ring
 rw [e]
 exact (Tle hf v z cE' fun t=> (bm (add_nonneg (hf.pos _ _).le (hf.pos _ _).le)).le).trans (bd z)
lemma frame:∃ C:ℝ,1≤ C∧ ∀ f,LL1 f→ ∀ (L:Pl ≃L[ℝ] Pl) (S:ℝ),0< S→ av (L:Pl →ₗ[ℝ] Pl)= S^ 2→ ∀ v:Pl,v≠ 0→ ‖L.symm v‖≤ 1 →
  ∃ Φ:Pl→ ℝ→ ℝ,AdmG Φ∧ (∀ z,aa |T0 f v Φ z| ≤ aa C* TT (pull L f) (L.symm v) (L.symm z)) ∧
   ∀ z,‖L.symm z‖≤ 1→ Ta f v (fun z t=> Φ z t- DF f v z t) z≤ aa C* TT (pull L f) (L.symm v) (L.symm z):=by
 obtain ⟨C,C1,hC⟩:=cut
 obtain ⟨η,H,h1⟩:=hC 1 1 bJ one_pos bJ (by norm_num)
 refine ⟨C/ 1^ 2,H.e1,fun f hf L S hS hd v hv hv1=> ?_⟩
 have hd':|av (L:Pl →ₗ[ℝ] Pl)| = S^ 2:=by rw [hd,aI (by positivity)]
 have hΦ:=Adt ⟨_,field0 (pull_LL hf.toLL L) (by simpa using hv) hv1 H.cd H.t H.r1⟩ L hS
 obtain ⟨a,b⟩:=fr2 hf hΦ (κ:=fun z=> η (L.symm z)) (fun z t=> by
  have e1:=Ftr hf.toLL hS hd' (L.symm z) t
  have e2:=Ftr hf.toLL hS hd' (L.symm z+ L.symm v) t
  rw [map_add,L.apply_symm_apply,L.apply_symm_apply] at e2;rw [L.apply_symm_apply] at e1
  rw [DF,← e1,← e2,mul_add];congr 1;ring) (bdl hf.toLL hS hd' v H)
 exact ⟨_,hΦ,a,fun z hz=> b z (h1 _ hz)⟩
lemma T0_c {f:ℝ→ ℝ→ ℝ} (hf:LL1 f) (v:Pl) {Φ:Pl→ ℝ→ ℝ} (h:AdmG Φ):Continuous (T0 f v Φ):=
 pic (H:=fun z t=> (A f z t+ A f (z+ v) t)* Φ z t) (((A_c8 hf.toLL).add (A_c hf.toLL v)).mul h.c)
lemma en {f:ℝ→ ℝ→ ℝ} (hf:LL1 f) {v:Pl} {Φ:Pl→ ℝ→ ℝ} (h:AdmG Φ) {c:ℝ} (hc:0< c) {z₀:Pl} {r₀:ℝ}
  (hb:∀ z∈ ac z₀ r₀,c≤ del f v z∧ Ta f v (fun z t=> Φ z t- DF f v z t) z≤ aa c) :
  aa c* aE (ac z₀ r₀)≤ ∫⁻ z,aa (T0 f v Φ z^ 2):=by
 obtain ⟨r₁,ha⟩:=h.a
 set r:=max r₁ (max 1 (‖z₀‖+ r₀))
 have hr:0< r:=lt_of_lt_of_le one_pos ((bp _ _).trans (bn _ _))
 have w:=wp2_energy hf v hr (ha r (bp _ _)) hc
 set X:Pl→ ℝ:=fun z=> ∫ t in (0:ℝ)..π,(A f (z+ v) t- A f z t)* Φ z t
 have cX:Continuous X:=pic (H:=fun z t=> (A f (z+ v) t- A f z t)* Φ z t) (((A_c hf.toLL v).sub (A_c8 hf.toLL)).mul h.c)
 have cd:=del_c hf.toLL v
 have d0:∀ z,0< del f v z+ c:=fun z=> add_pos_of_nonneg_of_pos (wp1_mass hf z v).1 hc
 have cq:Continuous fun z=> X z^ 2/ (del f v z+ c):=(cX.pow 2).div (cd.add a7) fun z=> (d0 z).ne'
 have K:=bf (0:Pl) r
 have cT:=(T0_c hf v h).pow 2
 have lo:∀ z∈ ac z₀ r₀,c≤ 2* (X z^ 2/ (del f v z+ c)):=fun z hz=> by
  obtain ⟨h1,h2⟩:=hb z hz
  have ca:=hf.toLL.Ac z;have cb:=hf.toLL.Ac (z+ v)
  have cD:Continuous (DF f v z):=cur (Ψ:=DF f v) (DF_c hf v) z
  have cP:Continuous (Φ z):=cur h.c z
  have h3:=(Tle hf v (Ψ:=fun z t=> Φ z t- DF f v z t) z (cP.sub cD) (w:=fun t=> A f (z+ v) t- A f z t) fun t=> by
   have:=(hf.pos (ap ℝ z (nV t)) t).le;have:=(hf.pos (ap ℝ (z+ v) (nV t)) t).le
   unfold A;rw [b9];constructor<;>linarith).trans h2
  rw [cy hc.le] at h3
  have a:=c9 (μ:=aE) (((cb.sub ca).mul cP).intervalIntegrable 0 π) (((cb.sub ca).mul cD).intervalIntegrable 0 π)
  have h4:=(WD hf v z).2
  have e:X z= -(2* del f v z)+ ∫ t in (0:ℝ)..π,(A f (z+ v) t- A f z t)* (Φ z t- DF f v z t):=by
   rw [← h4];simp only [mul_sub];simp only [Pi.mul_apply,Pi.sub_apply] at a;rw [a];simp only [X];ring
  have:=b9.1 h3
  have h5:del f v z≤ -X z:=by linarith
  rw [mul_div_assoc',cx (d0 z)];nlinarith
 calc
  _= ∫⁻ z in ac z₀ r₀,aa c:=by rw [bB]
  _≤ ∫⁻ z in ac z₀ r₀,aa (2* (X z^ 2/ (del f v z+ c))):=bb aA fun z hz=> af (lo z hz)
  _≤ ∫⁻ z in ac 0 r,aa (2* (X z^ 2/ (del f v z+ c))):=bi fun z hz=> by
    rw [az];rw [mem_closedBall_iff_norm] at hz
    have:=cQ z₀ (z- z₀);rw [add_sub_cancel] at this
    exact (this.trans (by linarith)).trans ((bn 1 (‖z₀‖+ r₀)).trans (bn _ _))
  _≤ ∫⁻ z in ac 0 r,aa (T0 f v Φ z^ 2):=by
    rw [← aH (f:=fun z=> 2* (X z^ 2/ (del f v z+ c))) ((a7.mul cq).continuousOn.integrableOn_compact K) (aX _ fun z=> aV dk (div_nonneg (aU _) (d0 z).le)),
     ← aH (f:=fun z=> T0 f v Φ z^ 2) (cT.continuousOn.integrableOn_compact K) (aX _ fun z=> aU _),aO]
    refine af ?_
    change _≤ 1/2* ∫ z in ac 0 r,T0 f v Φ z^ 2 at w
    linarith
  _≤ _:=c4 _ _
lemma Mle9 {f:ℝ→ ℝ→ ℝ} (hf:LL f) {L:Pl ≃L[ℝ] Pl} {S k:ℝ} (hS:0< S) (hk:0≤ k) (hd:|av (L:Pl →ₗ[ℝ] Pl)| = S^ 2) (hL:∀ x,‖L.symm x‖≤ k* ‖x‖) (x:Pl) :
  M (pull L f) x≤ S* k* M f (L x):=by
 have h:=tra hf hS hd x (Θ:=1) bZ fun _ _ _=> rfl
 simp only [Pi.one_apply,bW] at h
 rw [← cy (aV (by positivity) (M_pos hf _).le),ad (by positivity),M_l (pull_LL hf L),M_l hf,h,← aq _ _ au]
 refine ah fun t=> ?_
 rw [bS]
 refine mul_le_mul_left (af (aw ?_ hS.le)) _
 simpa [n_e] using hL (eV t)
lemma fld (h:Hyp (53/10)) (h':∃ C:ℝ,∀ f,LL1 f→ Norm1 f→ ∀ h:Pl,h≠ 0 →
  ‖h‖≤ 1/8→ ∫⁻ y,TT f h y^ 2≤ aa (C* ‖h‖^ 2)):∃ C:ℝ,0< C∧ ∀ f,LL1 f→ Norm1 f →
  ∀ (L:Pl ≃L[ℝ] Pl) (S:ℝ),1≤ S→ av (L:Pl →ₗ[ℝ] Pl)= S^ 2→ Norm1 (pull L f)→ ∀ v:Pl,v≠ 0→ ‖L.symm v‖≤ 1/8 →
  ∃ Φ:Pl→ ℝ→ ℝ,AdmG Φ∧ ∫⁻ z,aa (T0 f v Φ z^ 2)≤ aa (C* (S* ‖L.symm v‖)^ 2) ∧
   ∀ z,‖L.symm z‖≤ 1→ Ta f v (fun z t=> Φ z t- DF f v z t) z≤ aa (C* ((S* ‖L.symm v‖)^ (3/5:ℝ)* S^ (-(1/5):ℝ))* (M f z+ M f (z+ v))):=by
 obtain ⟨C₁,hC₁⟩:=h'
 obtain ⟨C₂,c2,hC₂⟩:=frame
 obtain ⟨C₃,c3,hC₃⟩:=wp4_D5 (ε:=1/15) (by norm_num) (by norm_num)
 obtain ⟨C₄,hC₄⟩:=wp6_ecc (by norm_num) (by norm_num) h
 have c20:0< C₂:=by linarith
 refine ⟨C₂^ 2* |C₁| + C₂* C₃* (|C₄| + 1),by positivity,fun f hf hn L S hS hd hn' v hv hv8=> ?_⟩
 have S0:0< S:=by linarith
 have hd':|av (L:Pl →ₗ[ℝ] Pl)| = S^ 2:=by rw [hd,aI (by positivity)]
 have hf':=(wp3_pull hf L).1
 have hv0:L.symm v≠ 0:=by simpa using hv
 obtain ⟨Φ,a,b,c⟩:=hC₂ f hf L S S0 hd v hv (by linarith)
 set H:=‖L.symm v‖
 have H0:0< H:=aW.2 hv0
 refine ⟨Φ,a,?_,fun z hz=> (c z hz).trans ?_⟩
 ·have e:=lin_cov L (fun z=> aa (T0 f v Φ z^ 2)) ((T0_c hf v a).pow 2).measurable.ennreal_ofReal univ MeasurableSet.univ
  rw [image_univ,L.surjective.range_eq,Measure.restrict_univ,hd'] at e
  rw [e]
  have i:=hC₁ _ hf' hn' _ hv0 hv8
  calc
   _≤ aa (S^ 2)* (aa C₂^ 2* aa (C₁* H^ 2)):=by
     refine ax ?_ _
     refine bD ?_ (ax i _)
     rw [← aq _ _ (by finiteness)]
     refine ah fun x=> ?_
     rw [← sq_abs,bG (al _),← cO]
     have:=b (L x);rw [L.symm_apply_apply] at this
     exact pow_le_pow_left' this 2
   _≤ _:=by
     rw [← bG c20.le,← ad (by positivity),← ad (by positivity)]
     refine af ?_
     have h1:C₂^ 2* C₁≤ C₂^ 2* |C₁| + C₂* C₃* (|C₄| + 1):=by
      have:=aw (ch C₁) (aU C₂)
      have:0≤ C₂* C₃* (|C₄| + 1):=by positivity
      linarith
     calc
      _= C₂^ 2* C₁* (S* H)^ 2:=by ring
      _≤ _:=by gcongr
 ·obtain ⟨-,d⟩:=hC₃ _ hf' hn' (L.symm v) (L.symm z) hv0 (by linarith) (by linarith)
  refine (ax d _).trans ?_
  rw [← ad c20.le]
  refine af ?_
  have hk:∀ x,‖L.symm x‖≤ (|C₄| + 1)* S^ (-(3/5):ℝ)* ‖x‖:=fun x=> by
   refine (hC₄ f hf hn L S hS hd hn' x).2.trans (aC (dw (by linarith [ch C₄]) (a9 hS (by norm_num)) (by positivity) (by positivity)) (aJ _))
  have m1:=Mle9 hf.toLL S0 (by positivity) hd' hk (L.symm z)
  have m2:=Mle9 hf.toLL S0 (by positivity) hd' hk (L.symm z+ L.symm v)
  rw [map_add,L.apply_symm_apply,L.apply_symm_apply] at m2;rw [L.apply_symm_apply] at m1
  have p1:=M_pos hf.toLL z;have p2:=M_pos hf.toLL (z+ v)
  have e1:S* S^ (-(3/5):ℝ)= S^ (3/5:ℝ)* S^ (-(1/5):ℝ):=by
   rw [← Real.rpow_one_add' S0.le (by norm_num),← bM S0];norm_num
  rw [show (2/3- 1/15:ℝ)= 3/5 by norm_num,ck S0.le H0.le]
  calc
   _≤ C₂* (C₃* H^ (3/5:ℝ)* (S* ((|C₄| + 1)* S^ (-(3/5):ℝ))* M f z+ S* ((|C₄| + 1)* S^ (-(3/5):ℝ))* M f (z+ v))):=by gcongr
   _= C₂* C₃* (|C₄| + 1)* (S* S^ (-(3/5):ℝ)* H^ (3/5:ℝ))* (M f z+ M f (z+ v)):=by ring
   _≤ _:=by
    rw [e1,show S^ (3/5:ℝ)* S^ (-(1/5):ℝ)* H^ (3/5:ℝ)= S^ (3/5:ℝ)* H^ (3/5:ℝ)* S^ (-(1/5):ℝ) by ring]
    have:0≤ C₂^ 2* |C₁|:=by positivity
    gcongr;linarith
def Gd (f:ℝ→ ℝ→ ℝ) (v:Pl) (ρ ε e:ℝ):Prop:=∃ Φ:Pl→ ℝ→ ℝ,AdmG Φ∧ ∫⁻ z,aa (T0 f v Φ z^ 2)≤ aa e ∧
 ∀ z,‖z‖≤ ρ→ Ta f v (fun z t=> Φ z t- DF f v z t) z≤ aa ε
section
variable {f:ℝ→ ℝ→ ℝ} (hf:LL1 f)
include hf
lemma del_c2:Continuous fun q:Pl × Pl=> del f q.1 q.2:=by
 have h1:Continuous fun x:(Pl × Pl) × ℝ=> (x.1.2,x.2):=(bt.comp cF).prodMk bt
 have h2:Continuous fun x:(Pl × Pl) × ℝ=> (x.1.2+ x.1.1,x.2):=((bt.comp cF).add (cF.comp cF)).prodMk bt
 have a:=(A_c8 hf.toLL).comp h1;have b:=(F_c hf).comp h2
 simp only [Function.comp_def] at a b
 exact (aD (f:=fun (q:Pl × Pl) t=> A f q.2 t* F f (q.2+ q.1) t)
  (a.mul b) 0 π).sub a7
lemma en' {v:Pl} {ρ ε e c r₀:ℝ} {z₀:Pl} (h:Gd f v ρ ε e) (hc:0< c) (h1:ε≤ c) (h2:‖z₀‖+ r₀≤ ρ) (h3:∀ z∈ ac z₀ r₀,c≤ del f v z) :
  aa c* aE (ac z₀ r₀)≤ aa e:=by
 obtain ⟨Φ,a,b,d⟩:=h
 refine (en hf a hc fun z hz=> ⟨h3 z hz,(d z ?_).trans (af h1)⟩).trans b
 rw [mem_closedBall_iff_norm] at hz
 have:=cQ z₀ (z- z₀);rw [add_sub_cancel] at this;linarith
lemma cpt (h:∀ n:ℕ,∃ v:Pl,‖v‖= 1∧ Gd f v n (1/ ((n:ℝ)+ 1)) (1/ ((n:ℝ)+ 1))):∃ v:Pl,‖v‖= 1∧ ∀ z,del f v z= 0:=by
 choose v h1 h2 using h
 obtain ⟨w,hw,φ,hφ,hl⟩:=(isCompact_sphere (0:Pl) 1).tendsto_subseq (x:=v) fun n=> by simp [h1 n]
 refine ⟨w,by simpa using hw,fun z₀=> le_antisymm (not_lt.1 fun hp=> ?_) (wp1_mass hf z₀ w).1⟩
 obtain ⟨δ,d0,hδ⟩:=Metric.mem_nhds_iff.1 (((del_c2 hf).tendsto (w,z₀)).eventually (lt_mem_nhds (half_lt_self hp)))
 have a1:∀ᶠ n in atTop,aa (del f w z₀/ 2)* aE (ac z₀ (δ/ 2))≤ aa (1/ ((φ n:ℝ)+ 1)):=by
  have t1:=(tendsto_natCast_atTop_atTop (R:=ℝ)).comp hφ.tendsto_atTop
  have t2:=(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).comp hφ.tendsto_atTop
  filter_upwards [t1.eventually_ge_atTop (‖z₀‖+ δ/ 2),t2.eventually (ge_mem_nhds (half_pos hp)),hl.eventually (Metric.ball_mem_nhds w d0)] with n n1 n2 n3
  refine en' hf (h2 (φ n)) (half_pos hp) n2 n1 fun z hz=> (hδ (show (v (φ n),z)∈ _ from ?_)).le
  rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
  exact ⟨n3,(Metric.mem_closedBall.1 hz).trans_lt (half_lt_self d0)⟩
 have t2:=ENNReal.tendsto_ofReal ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).comp hφ.tendsto_atTop)
 rw [ENNReal.ofReal_zero] at t2
 have:=ge_of_tendsto t2 a1
 rw [nonpos_iff_eq_zero,mul_eq_zero] at this
 exact this.elim (fun h=> by rw [ENNReal.ofReal_eq_zero] at h;linarith) fun h=> (Metric.measure_closedBall_pos aE z₀ (half_pos d0)).ne' h
omit hf in
lemma tail {g:Pl→ ℝ≥0∞} (hi:∫⁻ z,g z≠ ⊤) {e:ℝ≥0∞} (he:0< e) (ρ:ℝ):∃ R,ρ≤ R∧ ∫⁻ z in (ac 0 R)ᶜ,g z≤ e:=by
 have t:=tendsto_measure_iInter_atTop (μ:=aE.withDensity g) (s:=fun n:ℕ=> (ac (0:Pl) n)ᶜ) (fun n=> aA.compl.nullMeasurableSet)
  (fun m n h=> compl_subset_compl.2 (aG (by exact_mod_cast h))) ⟨0,((bU (subset_univ _)).trans_lt (by rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ];exact hi.lt_top)).ne⟩
 rw [← compl_iUnion,Metric.iUnion_closedBall_nat,compl_univ,measure_empty] at t
 obtain ⟨n,h1,h2⟩:=((t.eventually (ge_mem_nhds he)).and ((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop ρ)).exists
 exact ⟨n,h2,by rw [← withDensity_apply _ aA.compl];exact h1⟩
lemma T0_D (v:Pl) {Φ:Pl→ ℝ→ ℝ} (h:AdmG Φ) (z:Pl):aa |T0 f v Φ z| ≤ Ta f v (fun z t=> Φ z t- DF f v z t) z:=by
 have c:=(hf.toLL.Ac z).add (hf.toLL.Ac (z+ v))
 have cD:Continuous (DF f v z):=cur (Ψ:=DF f v) (DF_c hf v) z
 have cP:Continuous (Φ z):=cur h.c z
 have a:=c9 (μ:=aE) ((c.mul cP).intervalIntegrable 0 π) ((c.mul cD).intervalIntegrable 0 π)
 have e:T0 f v Φ z= ∫ t in (0:ℝ)..π,(A f z t+ A f (z+ v) t)* (Φ z t- DF f v z t):=by
  simp only [mul_sub];simp only [Pi.mul_apply,Pi.add_apply] at a;rw [a,(WD hf v z).1,sub_zero,T0]
 rw [e]
 exact Tle hf v (Ψ:=fun z t=> Φ z t- DF f v z t) z (cP.sub cD) fun t=> (bm (add_nonneg (hf.pos _ _).le (hf.pos _ _).le)).le
lemma avg {v:Pl} {e:ℝ} (he:0< e) (h:∀ ρ ε,0< ε→ Gd f v ρ ε e) (ρ ε:ℝ) (hε:0< ε):Gd f v ρ ε (7/8* e):=by
 obtain ⟨Φ₁,a1,b1,c1⟩:=h ρ ε hε
 have m1:Measurable fun z=> aa (T0 f v Φ₁ z^ 2):=((T0_c hf v a1).pow 2).measurable.ennreal_ofReal
 obtain ⟨R,hR,tl⟩:=tail (b1.trans_lt ENNReal.ofReal_lt_top).ne (e:=aa (e/ 12)) (by simpa using he) ρ
 set V:=aE.real (ac (0:Pl) R)
 have V0:0≤ V:=measureReal_nonneg
 set δ:=√(e/ (12* (V+ 1)))
 have d0:0< δ:=Real.sqrt_pos.2 (by positivity)
 obtain ⟨Φ₂,a2,b2,c2⟩:=h R (min ε δ) (lt_min hε d0)
 have m2:Measurable fun z=> aa (T0 f v Φ₂ z^ 2):=((T0_c hf v a2).pow 2).measurable.ennreal_ofReal
 have s2:∫⁻ z in ac 0 R,aa (T0 f v Φ₂ z^ 2)≤ aa (e/ 12):=by
  refine (bb (g:=fun _=> aa (δ^ 2)) aA fun z hz=> ?_).trans ?_
  ·have:=((T0_D hf v a2 z).trans (c2 z (az.1 hz))).trans (af (min_le_right _ _))
   rw [cy d0.le] at this
   exact af (sq_le_sq' (b9.1 this).1 (b9.1 this).2)
  ·rw [bB,← ofReal_measureReal (by exact c5.ne),← ad (aU _),Real.sq_sqrt (by positivity)]
   refine af ?_
   rw [db,div_le_div_iff₀ (by positivity) (by norm_num)];nlinarith
 have eT:∀ z,T0 f v (fun z t=> (Φ₁ z t+ Φ₂ z t)/ 2) z= (T0 f v Φ₁ z+ T0 f v Φ₂ z)/ 2:=fun z=> by
  have c:=(hf.toLL.Ac z).add (hf.toLL.Ac (z+ v))
  have:=cf (μ:=aE) ((c.mul (cur a1.c z)).intervalIntegrable 0 π) ((c.mul (cur a2.c z)).intervalIntegrable 0 π)
  simp only [Pi.mul_apply,Pi.add_apply] at this
  unfold T0;rw [← this,← intervalIntegral.integral_div];congr 1;ext t;ring
 refine ⟨_,a1.m a2,?_,fun z hz=> ?_⟩
 ·set B:=ac (0:Pl) R
  have mB:MeasurableSet B:=aA
  calc
   _≤ ∫⁻ z,(aa (3/8)* (aa (T0 f v Φ₁ z^ 2)+ aa (T0 f v Φ₂ z^ 2)) +
     aa (3/4)* (B.indicator (fun z=> aa (T0 f v Φ₂ z^ 2)) z+ Bᶜ.indicator (fun z=> aa (T0 f v Φ₁ z^ 2)) z)):=by
     refine ah fun z=> ?_
     rw [eT,← aR (aU _) (aU _),← ad (by norm_num)]
     by_cases hz:z∈ B
     ·rw [ag hz,ai (show z ∉ Bᶜ from fun h=> h hz),add_zero,← ad (by norm_num),← aR (by positivity) (by positivity)]
      exact af (by nlinarith [aU (T0 f v Φ₁ z- 2* T0 f v Φ₂ z)])
     ·rw [ai hz,ag (show z∈ Bᶜ from hz),zero_add,← ad (by norm_num),← aR (by positivity) (by positivity)]
      exact af (by nlinarith [aU (T0 f v Φ₂ z- 2* T0 f v Φ₁ z)])
   _= aa (3/8)* ((∫⁻ z,aa (T0 f v Φ₁ z^ 2))+ ∫⁻ z,aa (T0 f v Φ₂ z^ 2)) +
     aa (3/4)* ((∫⁻ z in B,aa (T0 f v Φ₂ z^ 2))+ ∫⁻ z in Bᶜ,aa (T0 f v Φ₁ z^ 2)):=by
     have m3:Measurable fun z=> aa (3/8)* (aa (T0 f v Φ₁ z^ 2)+ aa (T0 f v Φ₂ z^ 2)):=(m1.add m2).const_mul _
     rw [aK m3,aq _ _ au,aq _ _ au,
      aK m1,aK (m2.indicator mB),aM mB,aM mB.compl]
   _≤ aa (3/8)* (aa e+ aa e)+ aa (3/4)* (aa (e/ 12)+ aa (e/ 12)):=by gcongr
   _= _:=by
     rw [← aR he.le he.le,← aR (by positivity) (by positivity),← ad (by norm_num),← ad (by norm_num),← aR (by positivity) (by positivity)]
     congr 1;ring
 ·have c:=(hf.toLL.Ac z).add (hf.toLL.Ac (z+ v))
  have cD:Continuous (DF f v z):=cur (Ψ:=DF f v) (DF_c hf v) z
  have w0:∀ t,0≤ A f z t+ A f (z+ v) t:=fun t=> add_nonneg (hf.pos _ _).le (hf.pos _ _).le
  calc
   _≤ ∫⁻ t in Ico 0 π,aa (1/2)* (aa ((A f z t+ A f (z+ v) t)* |Φ₁ z t- DF f v z t|)+ aa ((A f z t+ A f (z+ v) t)* |Φ₂ z t- DF f v z t|)):=by
     refine ah fun t=> ?_
     rw [← aR (aV (w0 t) (al _)) (aV (w0 t) (al _)),← ad (by norm_num),← mul_add,bO]
     refine af (aw ?_ (w0 t))
     beta_reduce;have:=abs_add_le (Φ₁ z t- DF f v z t) (Φ₂ z t- DF f v z t)
     rw [show (Φ₁ z t+ Φ₂ z t)/ 2- DF f v z t= 1/2* ((Φ₁ z t- DF f v z t)+ (Φ₂ z t- DF f v z t)) by ring,bc,aI (by norm_num:(0:ℝ)< 1/2)]
     gcongr
   _= aa (1/2)* (Ta f v (fun z t=> Φ₁ z t- DF f v z t) z+ Ta f v (fun z t=> Φ₂ z t- DF f v z t) z):=by
     rw [aq _ _ au];congr 1
     exact aK (c.mul ((cur a1.c z).sub cD).abs).measurable.ennreal_ofReal _
   _≤ aa (1/2)* (aa ε+ aa ε):=by
     gcongr
     ·exact c1 z hz
     ·exact (c2 z (hz.trans hR)).trans (af (min_le_left _ _))
   _= _:=by rw [← aR hε.le hε.le,← ad (by norm_num)];congr 1;ring
lemma ces {v:Pl} {e:ℝ} (he:0< e) (h:∀ ρ ε,0< ε→ Gd f v ρ ε e) (z₀:Pl):del f v z₀= 0:=by
 refine le_antisymm (not_lt.1 fun hp=> ?_) (wp1_mass hf z₀ v).1
 have hn:∀ n:ℕ,∀ ρ ε,0< ε→ Gd f v ρ ε ((7/8)^ n* e):=fun n=> by
  induction n with
  | zero=> simpa using h
  | succ n ih=> rw [pow_succ',aL];exact avg hf (by positivity) ih
 obtain ⟨δ,d0,hδ⟩:=Metric.mem_nhds_iff.1 (((del_c hf.toLL v).tendsto z₀).eventually (lt_mem_nhds (half_lt_self hp)))
 have t:=ENNReal.tendsto_ofReal ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num:(7/8:ℝ)< 1)).mul_const e)
 rw [zero_mul,ENNReal.ofReal_zero] at t
 have:=ge_of_tendsto' t fun n=> en' hf (hn n (‖z₀‖+ δ/ 2) _ (half_pos hp)) (half_pos hp) bJ bJ fun z hz =>
  (hδ ((Metric.mem_closedBall.1 hz).trans_lt (half_lt_self d0))).le
 rw [nonpos_iff_eq_zero,mul_eq_zero] at this
 exact this.elim (fun h=> by rw [ENNReal.ofReal_eq_zero] at h;linarith) fun h=> (Metric.measure_closedBall_pos aE z₀ (half_pos d0)).ne' h
end
lemma perd {f:ℝ→ ℝ→ ℝ} (hf:LL1 f) {v:Pl} (h:∀ z,del f v z= 0) (p t:ℝ):f p t= f (p+ ap ℝ v (nV t)) t:=by
 have:=wp1_rigid hf (p• nV t) v (h _) t
 simpa [A,inner_add_left,cA,dJ,n_n] using this
lemma pbd {f:ℝ→ ℝ→ ℝ} (hf:LL1 f) {v:Pl} (hv:‖v‖= 1) (h:∀ z,del f v z= 0) :
  ∃ B:ℝ,0< B∧ ∀ᵐ t ∂(aE.restrict (Ico 0 π)),∀ p,f p t≤ B:=by
 obtain ⟨B,hB⟩:=(dx.prod dx:IsCompact (Icc (-1:ℝ) 1 ×ˢ Icc 0 π)).exists_bound_of_continuousOn hf.cont.continuousOn
 have b0:=hB (0,0) ⟨by norm_num,by simp [bI.le]⟩
 refine ⟨B,lt_of_lt_of_le (aW.2 (hf.pos 0 0).ne') b0,?_⟩
 filter_upwards [zer (u:=v) (by rintro rfl;simp at hv),bK co] with t ht h2 p
 have P:Function.Periodic (fun p=> f p t) (ap ℝ v (nV t)):=fun p=> (perd hf h p t).symm
 have hx:=ip_le4 v t;rw [hv] at hx
 obtain ⟨y,hy,e⟩:∃ y∈ Ico 0 |ap ℝ v (nV t)|,f p t= f y t:=by
  rcases abs_cases (ap ℝ v (nV t)) with ⟨a,-⟩ | ⟨a,-⟩<;>rw [a]
  ·exact P.exists_mem_Ico₀ (by rw [← a];exact abs_pos.2 ht) p
  ·exact P.neg.exists_mem_Ico₀ (by rw [← a];exact abs_pos.2 ht) p
 rw [e]
 exact (ch _).trans (hB (y,t) ⟨⟨by linarith [hy.1],by linarith [hy.2]⟩,h2.1,h2.2.le⟩)
lemma bdg {f:ℝ→ ℝ→ ℝ} (hf:LL f) {B:ℝ} (hB0:0< B) (hB:∀ᵐ t ∂(aE.restrict (Ico 0 π)),∀ p,f p t≤ B) {L:Pl ≃L[ℝ] Pl} {S:ℝ} (hS:0< S)
  (hd:av (L:Pl →ₗ[ℝ] Pl)= S^ 2) (hn:Norm1 (pull L f)) (x:Pl):‖L x‖≤ 8* π* B* S* ‖x‖:=by
 obtain ⟨y,hy,hm,hy2⟩:=nmax L.symm
 set m:=‖L.symm y‖
 have ds:av (L.symm:Pl →ₗ[ℝ] Pl)= S⁻¹^ 2:=by
  have:av (L:Pl →ₗ[ℝ] Pl)* av (L.symm:Pl →ₗ[ℝ] Pl)= 1:=by
   rw [← LinearMap.det_comp,show (L:Pl →ₗ[ℝ] Pl) ∘ₗ (L.symm:Pl →ₗ[ℝ] Pl)= LinearMap.id by ext x;simp,LinearMap.det_id]
  rw [hd] at this;field_simp;linarith
 have h1:=nsymm ds hy2 x
 rw [L.symm_symm,inv_pow,inv_mul_le_iff₀ (by positivity)] at h1
 suffices S* m≤ 8* π* B by
  calc
   _≤ S* m* (S* ‖x‖):=by linarith
   _≤ 8* π* B* (S* ‖x‖):=by gcongr
   _= _:=by ring
 set u:=m⁻¹• L.symm y with hu
 have u1:‖u‖= 1:=by rw [bR,norm_inv,norm_norm,inv_mul_cancel₀ hm.ne']
 have Lu:L u= m⁻¹• y:=by rw [hu,map_smul,L.apply_symm_apply]
 set G:={q:ℝ × Pl | |q.1| ≤ ‖q.2‖∧ ‖q.2‖≤ 2* |ap ℝ q.2 u|} with hG
 have Gm:MeasurableSet G:=by
  have g1:IsClosed {q:ℝ × Pl | |q.1| ≤ ‖q.2‖}:=bQ (by fun_prop) (by fun_prop)
  have g2:IsClosed {q:ℝ × Pl | ‖q.2‖≤ 2* |ap ℝ q.2 u|}:=bQ (by fun_prop) (by fun_prop)
  exact (g1.inter g2).measurableSet
 have e:=mu_pull hf hS (by rw [hd,aI (by positivity)]) (G:=G.indicator 1) (bZ.indicator Gm) (fun r hr p ν=> by
  have:(r* p,r• ν)∈ G↔ (p,ν)∈ G:=by
   have:=abs_pos.2 hr
   simp only [hG,dg,bR,cA,bc,aP,conj_trivial,mul_le_mul_iff_right₀ this,bO (2:ℝ)]
  by_cases h:(p,ν)∈ G
  ·rw [ag h,ag (this.2 h)];rfl
  ·rw [ai h,ai (fun h'=> h (this.1 h'))])
 have Tm:MeasurableSet {l:ℝ × ℝ | (l.1,nV l.2)∈ G}:=Gm.preimage (bh.prodMk (nV_c.measurable.comp ba))
 have lo:aa (1/2)≤ ∫⁻ l,G.indicator 1 (l.1,nV l.2) ∂(mu (pull L f)):=by
  refine (hn u u1).trans (bD (bU fun l hl=> ?_) (bw Tm).symm.le)
  change |l.1| ≤ ‖nV l.2‖∧ _;rw [n_n];exact ⟨hl.1,by linarith [hl.2]⟩
 have Rm:MeasurableSet {l:ℝ × ℝ | |l.1| ≤ 2/ m}:=bq (by fun_prop) an
 have hi:∫⁻ l,G.indicator 1 (l.1,aF (L:Pl →L[ℝ] Pl) (nV l.2)) ∂(mu f)≤ aa (4/ m* B* π):=by
  calc
   _≤ ∫⁻ l,{l:ℝ × ℝ | |l.1| ≤ 2/ m}.indicator 1 l ∂(mu f):=ah fun l=> by
     by_cases h:(l.1,aF (L:Pl →L[ℝ] Pl) (nV l.2))∈ G
     ·have k:|l.1| ≤ 2/ m:=by
       refine (h.1.trans h.2).trans ?_
       change 2* |ap ℝ (aF (L:Pl →L[ℝ] Pl) (nV l.2)) u| ≤ _
       rw [ContinuousLinearMap.adjoint_inner_left]
       change 2* |ap ℝ (nV l.2) (L u)| ≤ _
       rw [Lu,inner_smul_right,bc,aI (inv_pos.2 hm),real_inner_comm]
       have:=ip_le4 y l.2;rw [hy] at this
       rw [dK];nlinarith [inv_pos.2 hm]
      rw [ag h,ag (show l∈ {l:ℝ × ℝ | |l.1| ≤ 2/ m} from k)];rfl
     ·rw [ai h];exact du
   _= ∫⁻ t in Ico 0 π,∫⁻ p,{l:ℝ × ℝ | |l.1| ≤ 2/ m}.indicator 1 (p,t)* aa (f p t):=mu_l hf (bZ.indicator Rm)
   _≤ ∫⁻ t in Ico 0 π,aa (4/ m* B):=by
     refine lintegral_mono_ae (hB.mono fun t ht=> ?_)
     calc
      _≤ ∫⁻ p,(Icc (-(2/ m)) (2/ m)).indicator (fun _=> aa B) p:=ah fun p=> by
        by_cases h:|p| ≤ 2/ m
        ·rw [ag (show (p,t)∈ {l:ℝ × ℝ | |l.1| ≤ 2/ m} from h),ag (show p∈ Icc (-(2/ m)) (2/ m) from b9.1 h)]
         simpa using af (ht p)
        ·rw [ai (show (p,t) ∉ {l:ℝ × ℝ | |l.1| ≤ 2/ m} from h),zero_mul];exact du
      _= _:=by
        rw [aM b8,bB,Real.volume_Icc,← ad hB0.le];congr 1;ring
   _= _:=by rw [bB,Real.volume_Ico,sub_zero,← ad (by positivity)]
 have:=(ax lo (aa S)).trans (e.le.trans hi)
 rw [← ad hS.le,cy (by positivity)] at this
 have h3:=aC this hm.le
 rw [show 4/ m* B* π* m= 4* B* π by field_simp] at h3;linarith
lemma Mbd {f:ℝ→ ℝ→ ℝ} (hf:LL1 f) (R:ℝ):∃ B:ℝ,0< B∧ ∀ z v:Pl,‖z‖≤ R→ ‖v‖≤ R→ M f z+ M f (z+ v)≤ B:=by
 obtain ⟨B,hB⟩:=(bf (0:Pl) (R+ R)).exists_bound_of_continuousOn (M_c hf.toLL).continuousOn
 have h:∀ z:Pl,‖z‖≤ R+ R→ M f z≤ |B|:=fun z hz=> ((ch _).trans (hB z (by simpa using hz))).trans (ch _)
 exact ⟨|B| + |B| + 1,by positivity,fun z v h1 h2=> by linarith [h z (by linarith [aJ z]),h (z+ v) ((cQ _ _).trans (bu h1 h2))]⟩
lemma c2 {C K:ℝ} (C0:0< C) (K0:0< K) (H:∀ f,LL1 f→ Norm1 f →
  ∀ (L:Pl ≃L[ℝ] Pl) (S:ℝ),1≤ S→ av (L:Pl →ₗ[ℝ] Pl)= S^ 2→ Norm1 (pull L f)→ ∀ v:Pl,v≠ 0→ ‖L.symm v‖≤ 1/8 →
  ∃ Φ:Pl→ ℝ→ ℝ,AdmG Φ∧ ∫⁻ z,aa (T0 f v Φ z^ 2)≤ aa (C* (S* ‖L.symm v‖)^ 2) ∧
   ∀ z,‖L.symm z‖≤ 1→ Ta f v (fun z t=> Φ z t- DF f v z t) z≤ aa (C* ((S* ‖L.symm v‖)^ (3/5:ℝ)* S^ (-(1/5):ℝ))* (M f z+ M f (z+ v))))
  {f:ℝ→ ℝ→ ℝ} (hf:LL1 f) (hn:Norm1 f) (hK:∀ (L:Pl ≃L[ℝ] Pl) (S:ℝ),1≤ S→ av (L:Pl →ₗ[ℝ] Pl)= S^ 2→ Norm1 (pull L f)→ ∀ x,‖L x‖≤ K* S* ‖x‖)
  {v:Pl} (hv:v≠ 0) (z:Pl):del f v z= 0:=by
 have v0:=aW.2 hv
 refine ces hf (e:=C* (K* ‖v‖)^ 2) (by positivity) (fun ρ ε he=> ?_) z
 obtain ⟨B,B0,hB⟩:=Mbd hf (max ρ ‖v‖)
 have t:=(tendsto_rpow_neg_atTop (by norm_num:(0:ℝ)< 1/5)).const_mul (C* (K* ‖v‖)^ (3/5:ℝ)* B)
 rw [mul_zero] at t
 obtain ⟨S,s1,s2,s3,s4⟩:=((eventually_ge_atTop (1:ℝ)).and ((eventually_ge_atTop (K* ‖v‖* 8)).and ((eventually_ge_atTop (K* ρ)).and (t.eventually (ge_mem_nhds he))))).exists
 have S0:0< S:=by linarith
 obtain ⟨L,hd,hn'⟩:=wp3_normal hf S0
 have hs:∀ y,S* ‖L.symm y‖≤ K* ‖y‖:=fun y=> by
  have:=nsymm hd (hK L S s1 hd hn') y
  exact le_of_mul_le_mul_left (by linarith) S0
 obtain ⟨Φ,a,b,c⟩:=H f hf hn L S s1 hd hn' v hv (by have:=hs v;by_contra h;push Not at h;nlinarith)
 refine ⟨Φ,a,b.trans (af (by have:=hs v;gcongr)),fun z hz=> (c z ?_).trans (af (bD ?_ s4))⟩
 ·have:=(hs z).trans (aw hz K0.le)
  by_contra h;push Not at h;nlinarith
 ·have m:=hB z v (hz.trans (bp _ _)) (bn _ _)
  have p1:=M_pos hf.toLL z;have p2:=M_pos hf.toLL (z+ v)
  calc
   _≤ C* ((K* ‖v‖)^ (3/5:ℝ)* S^ (-(1/5):ℝ))* B:=by have:=hs v;gcongr
   _= _:=by ring
lemma c1 {C E:ℝ} (C0:0< C) (E1:1≤ E) (H:∀ f,LL1 f→ Norm1 f →
  ∀ (L:Pl ≃L[ℝ] Pl) (S:ℝ),1≤ S→ av (L:Pl →ₗ[ℝ] Pl)= S^ 2→ Norm1 (pull L f)→ ∀ v:Pl,v≠ 0→ ‖L.symm v‖≤ 1/8 →
  ∃ Φ:Pl→ ℝ→ ℝ,AdmG Φ∧ ∫⁻ z,aa (T0 f v Φ z^ 2)≤ aa (C* (S* ‖L.symm v‖)^ 2) ∧
   ∀ z,‖L.symm z‖≤ 1→ Ta f v (fun z t=> Φ z t- DF f v z t) z≤ aa (C* ((S* ‖L.symm v‖)^ (3/5:ℝ)* S^ (-(1/5):ℝ))* (M f z+ M f (z+ v))))
  {f:ℝ→ ℝ→ ℝ} (hf:LL1 f) (hn:Norm1 f) (hE:∀ (L:Pl ≃L[ℝ] Pl) (S:ℝ),1≤ S→ av (L:Pl →ₗ[ℝ] Pl)= S^ 2→ Norm1 (pull L f) →
   ∀ x,‖L x‖≤ E* S^ (1+ 2/(53/10):ℝ)* ‖x‖∧ ‖L.symm x‖≤ E* S^ (2/(53/10)- 1:ℝ)* ‖x‖)
  (hK:∀ K:ℝ,0< K→ ∃ (L:Pl ≃L[ℝ] Pl) (S:ℝ),1≤ S∧ av (L:Pl →ₗ[ℝ] Pl)= S^ 2∧ Norm1 (pull L f)∧ ∃ x,K* S* ‖x‖< ‖L x‖) :
  ∃ v:Pl,‖v‖= 1∧ ∀ z,del f v z= 0:=by
 refine cpt hf fun n=> ?_
 have he:(0:ℝ)< 1/ ((n:ℝ)+ 1):=by positivity
 obtain ⟨B,B0,hB⟩:=Mbd hf (max n 1)
 have t0:=tendsto_inv_atTop_zero (𝕜:=ℝ)
 have t1:=(t0.pow 2).const_mul C
 have t2:=(t0.rpow_const (p:=(3/5:ℝ)) (.inr (by norm_num))).const_mul (C* B)
 rw [zero_pow two_ne_zero,mul_zero] at t1;rw [Real.zero_rpow (by norm_num),mul_zero] at t2
 obtain ⟨N,n1,n2,n3,n4⟩:=((eventually_ge_atTop (8:ℝ)).and ((eventually_ge_atTop (E* E* n)).and ((t1.eventually (ge_mem_nhds he)).and (t2.eventually (ge_mem_nhds he))))).exists
 have N0:0< N:=by linarith
 obtain ⟨L,S,s1,hd,hn',x,hx⟩:=hK N N0
 have S0:0< S:=by linarith
 obtain ⟨x0,h1,hg,h2⟩:=nmax L
 have e0:=hE L S s1 hd hn'
 have e1:=(e0 x0).1
 set g:=‖L x0‖
 have hx0:0< ‖x‖:=by
  rcases (aJ x).eq_or_lt with h | h
  ·have:=h2 x;rw [← h] at hx this;linarith
  ·exact h
 have gN:N* S< g:=lt_of_mul_lt_mul_right (hx.trans_le (h2 x)) hx0.le
 have v1:‖g⁻¹• L x0‖= 1:=by rw [bR,norm_inv,norm_norm,inv_mul_cancel₀ hg.ne']
 have v2:‖L.symm (g⁻¹• L x0)‖= g⁻¹:=by rw [map_smul,L.symm_apply_apply,bR,h1,bW,norm_inv,norm_norm]
 have sg:S* g⁻¹≤ N⁻¹:=by rw [← dK,bN hg,inv_mul_eq_div,cx N0];linarith
 have v3:g⁻¹≤ 1/8:=by rw [inv_eq_one_div];exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
 obtain ⟨Φ,a,b,c⟩:=H f hf hn L S s1 hd hn' (g⁻¹• L x0) (by rw [← aW,v1];exact one_pos) (by rw [v2];exact v3)
 rw [v2] at b c
 refine ⟨_,v1,Φ,a,b.trans (af (bD (by gcongr) n3)),fun z hz=> (c z ?_).trans (af (bD ?_ n4))⟩
 ·have e2:N≤ E* S^ (2/(53/10):ℝ):=by
   rw [h1,bW,bM S0,dy] at e1
   exact le_of_mul_le_mul_right (by linarith) S0
  have e3:S^ (2/(53/10)- 1:ℝ)* S^ (2/(53/10):ℝ)≤ 1:=by
   rw [← bM S0];exact Real.rpow_le_one_of_one_le_of_nonpos s1 (by norm_num)
  refine le_of_mul_le_mul_right ?_ N0
  have p1:0< S^ (2/(53/10)- 1:ℝ):=by positivity
  calc
   _≤ E* S^ (2/(53/10)- 1:ℝ)* n* (E* S^ (2/(53/10):ℝ)):=dw ((e0 z).2.trans (by gcongr)) e2 N0.le (by positivity)
   _= E* E* n* (S^ (2/(53/10)- 1:ℝ)* S^ (2/(53/10):ℝ)):=by ring
   _≤ E* E* n* 1:=by gcongr
   _≤ _:=by linarith
 ·have m:=hB z (g⁻¹• L x0) (hz.trans (bp _ _)) (by rw [v1];exact bn _ _)
  have p1:=M_pos hf.toLL z;have p2:=M_pos hf.toLL (z+ g⁻¹• L x0)
  have:=Real.rpow_le_one_of_one_le_of_nonpos s1 (by norm_num:(-(1/5):ℝ)≤ 0)
  calc
   _≤ C* ((N⁻¹)^ (3/5:ℝ)* 1)* B:=by gcongr
   _= _:=by ring
lemma wp9_end (h:Hyp (53/10)) (h':∃ C:ℝ,∀ f,LL1 f→ Norm1 f→ ∀ h:Pl,h≠ 0 →
  ‖h‖≤ 1/8→ ∫⁻ y,TT f h y^ 2≤ aa (C* ‖h‖^ 2)) {f:ℝ→ ℝ→ ℝ} (hf:LL1 f) :
  ∀ p q t,f p t= f q t:=by
 obtain ⟨C,C0,H⟩:=fld h h'
 obtain ⟨E,hE⟩:=wp6_ecc (by norm_num) (by norm_num) h
 have key:∀ f,LL1 f→ Norm1 f→ ∀ v:Pl,v≠ 0→ ∀ z,del f v z= 0:=fun f hf hn=> by
  by_cases hK:∃ K:ℝ,0< K∧ ∀ (L:Pl ≃L[ℝ] Pl) (S:ℝ),1≤ S→ av (L:Pl →ₗ[ℝ] Pl)= S^ 2→ Norm1 (pull L f)→ ∀ x,‖L x‖≤ K* S* ‖x‖
  ·obtain ⟨K,K0,hK⟩:=hK
   exact fun v hv z=> c2 C0 K0 H hf hn hK hv z
  ·push Not at hK
   obtain ⟨v,v1,hv⟩:=c1 C0 (bn E 1) H hf hn (fun L S s1 hd hn' x=> by
    have:=hE f hf hn L S s1 hd hn' x;have:=bp E 1
    have:0< S:=by linarith
    exact ⟨(hE f hf hn L S s1 hd hn' x).1.trans (by gcongr),(hE f hf hn L S s1 hd hn' x).2.trans (by gcongr)⟩) hK
   obtain ⟨B,B0,hB⟩:=pbd hf v1 hv
   obtain ⟨L,S,s1,hd,hn',x,hx⟩:=hK (8* π* B) (by positivity)
   exact absurd (bdg hf.toLL B0 hB (by linarith) hd hn' x) (not_le.2 hx)
 obtain ⟨L,hd,hn⟩:=wp3_normal hf one_pos
 obtain ⟨g1,g2⟩:=wp3_pull hf L
 intro p q t
 rcases eq_or_ne p q with rfl | hpq
 ·rfl
 have:=perd hf (v:=(q- p)• nV t) (fun z=> by
  have:=key _ g1 hn (L.symm ((q- p)• nV t)) (by
   rw [← aW,aW];simpa using ⟨sub_ne_zero.2 hpq.symm,aW.1 (by rw [n_n];exact one_pos)⟩) (L.symm z)
  rwa [g2,L.apply_symm_apply,L.apply_symm_apply] at this) p t
 rw [this];congr 1
 rw [cA,dJ,n_n];simp
lemma hyp53:Hyp (53/10)∧ Stage (89/100):=by
 have h1:Hyp (91/20):=wp5_close (α:=77/100) (by norm_num) (by norm_num) (by norm_num) (wp7_stage1 wp5_stage0)
 exact ⟨wp5_close (α:=89/100) (by norm_num) (by norm_num) (by norm_num) (wp7_stage2 h1),wp7_stage2 h1⟩
lemma main:∀ f:ℝ→ ℝ→ ℝ,Continuous (fun q:ℝ × ℝ=> f q.1 q.2)→ (∀ p θ,f p (θ+ 2* π)= f p θ) →
   (∀ p θ,0< f p θ)→ (∀ p θ,f (-p) (θ+ π)= f p θ) →
   ((∃ c:ℝ,∀ x y:ℝ,transform f x y= c)↔ ∀ p q θ:ℝ,f p θ= f q θ):=by
 intro f hc _ hpos hev
 have hf:LL f:=⟨hc,hpos,hev⟩
 constructor
 ·rintro ⟨c,hcst⟩ p q θ
  have key:∀ z,BB (A f z) (A f z)= 2* π* c:=fun z=> by rw [← wp1_link hf z,hcst]
  have hk:0< 2* π* c:=by rw [← key 0];exact BB_pos hf 0
  set k:=Real.sqrt (2* π* c) with hkdef
  have hk0:0< k:=Real.sqrt_pos.2 hk
  have hkk:k* k= 2* π* c:=Real.mul_self_sqrt hk.le
  have hg:LL1 (fun p t=> k⁻¹* f p t):=by
   refine ⟨⟨a7.mul hc,fun p t=> mul_pos (inv_pos.2 hk0) (hpos p t),fun p t=> by rw [hev]⟩,fun z=> ?_⟩
   have h1:A (fun p t=> k⁻¹* f p t) z= fun t=> k⁻¹* A f z t:=rfl
   have h2:∀ t,P (fun t=> k⁻¹* A f z t) t= k⁻¹* P (A f z) t:=fun t=> by
    unfold P;rw [← bg];congr 1;ext s;ring
   rw [h1];unfold BB;simp_rw [h2]
   have h3:(fun t=> k⁻¹* A f z t* (k⁻¹* P (A f z) t))= fun t=> (k⁻¹* k⁻¹)* (A f z t* P (A f z) t):=by ext t;ring
   rw [h3,bg]
   have:=key z;unfold BB at this
   rw [this,← hkk];field_simp
  have:=wp9_end hyp53.1 (wp8_sharp hyp53.1 hyp53.2) hg p q θ
  exact mul_left_cancel₀ (inv_pos.2 hk0).ne' this
 ·intro h
  refine ⟨transform f 0 0,fun x y=> ?_⟩
  unfold transform
  simp_rw [fun a θ=> h a 0 θ]
end HF
end

theorem OMA.solution : type_of% @OMA.S_mo_406703.main := HF.main
