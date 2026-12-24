import OMAReductions.R_arxiv_2404_05308_R1
/-!
# Asymptotic upper bound on crossing numbers of twisted knots (`arxiv-2404.05308.R1.H2`)

Given a smooth knot `K` in `axisComplement` with wrapping number `w ≥ 2`, we construct for each
sufficiently large `n` a smooth knot `L_n` isotopic to `twist n ∘ K` with a regular diagram
having at most `n * w * (w - 1) + C` crossings.
-/
namespace OMA.P_arxiv_2404_05308_R1_H2
open Filter OMA.S_arxiv_2404_05308
open Real hiding exp
open scoped Real
open Set hiding mem_univ mem_insert mem_union mem_image mem_singleton
open Complex (I ofReal_ne_zero reCLM imCLM ofRealCLM sq_norm normSq_apply norm_real norm_exp_ofReal_mul_I ofReal_re ofReal_im I_ne_zero mul_re mul_im norm_mul_exp_arg_mul_I ofReal_injective arg_le_pi neg_pi_lt_arg sub_re sub_im exp_eq_exp_iff_exists_int real_smul abs_re_le_norm abs_im_le_norm re_le_norm exp_pi_mul_I exp_ofReal_mul_I_re exp_ofReal_mul_I_im norm_I add_re add_im ofReal_mul ofReal_add arg_eq_zero_iff)
open Circle (exp exp_arg exp_two_pi exp_eq_exp exp_injOn_Icc)
open Finset (mem_univ mem_insert mem_filter mem_image mem_product mem_union mem_insert_of_mem mem_union_left mem_union_right mem_image_of_mem inf'_le mem_insert_self le_sup' lt_inf'_iff mem_singleton_self subset_insert mem_coe sum_congr sum_add_distrib sum_ite_eq' mem_singleton mem_biUnion card_biUnion_le sum_le_sum card_image_le sum_const max'_mem le_max')
open Prod (snd_sub fst_sub norm_def fst_zero snd_zero smul_snd smul_fst snd_add)
open scoped ContDiff Topology
noncomputable section
lemma _z (t:ℝ):smoothTransition t∈Icc (0:ℝ) 1 :=⟨smoothTransition.nonneg t,smoothTransition.le_one t⟩
lemma _av {U:Set ThreeSphere} {K₁ K₂ K₃:Knot}
  (h12:IsotopicIn U K₁ K₂) (h23:IsotopicIn U K₂ K₃):IsotopicIn U K₁ K₃:=by
 obtain⟨H₁,w,j,l,e⟩:=h12;obtain⟨H₂,h3,h4,o,r⟩:=h23;let α:ℝ→ℝ:=fun s=>smoothTransition (4*s-1/2);let β:ℝ→ℝ:=fun s=>smoothTransition (4*s-5/2);let H:ℝ → Knot:=fun s=>if s≤1/2 then H₁ (α s) else H₂ (β s);have v:ContDiff ℝ ∞ α :=smoothTransition.contDiff.comp (by fun_prop);have h2:ContDiff ℝ ∞ β :=smoothTransition.contDiff.comp (by fun_prop);refine⟨H,?_,?_,?_,?_⟩
 ·show (if (0:ℝ)≤1/2 then H₁ (α 0) else H₂ (β 0))=K₁
  rw[if_pos (by norm_num)];have:α 0=0:=smoothTransition.zero_of_nonpos (by norm_num)
  rw[this,w]
 ·show (if (1:ℝ)≤1/2 then H₁ (α 1) else H₂ (β 1))=K₃
  rw[if_neg (by norm_num)];have:β 1=1:=smoothTransition.one_of_one_le (by norm_num)
  rw[this,h4]
 ·rw[contDiff_iff_contDiffAt]
  rintro⟨s,t⟩
  by_cases h5 : s<7/16
  ·have k:ContDiff ℝ ∞ (fun p:ℝ × ℝ=>lift (H₁ (α p.1)) p.2) :=l.comp ((v.comp contDiff_fst).prodMk contDiff_snd)
   refine k.contDiffAt.congr_of_eventuallyEq ?_
   filter_upwards [(isOpen_Iio.preimage continuous_fst).mem_nhds h5] with p hp
   have hp':p.1≤1/2:=le_of_lt (lt_trans hp (by norm_num));dsimp only[H];rw[if_pos hp']
  ·by_cases h6 : 9/16 < s
   ·have k:ContDiff ℝ ∞ (fun p:ℝ × ℝ=>lift (H₂ (β p.1)) p.2) :=o.comp ((h2.comp contDiff_fst).prodMk contDiff_snd)
    refine k.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_Ioi.preimage continuous_fst).mem_nhds h6] with p hp
    have hp':¬ p.1≤1/2:=not_le.mpr (lt_trans (by norm_num) hp);dsimp only[H];rw[if_neg hp']
   ·have q:ContDiff ℝ ∞ (fun p:ℝ × ℝ=>lift K₂ p.2):=by
     have h1:=(e 1 (by norm_num)).1.2.1;rw[j] at h1;exact h1.comp contDiff_snd
    have u:IsOpen {p:ℝ × ℝ | 3/8<p.1∧p.1<5/8} :=(isOpen_Ioi.preimage continuous_fst).inter (isOpen_Iio.preimage continuous_fst);have h0:(s,t)∈{p:ℝ × ℝ | 3/8<p.1∧p.1<5/8}:=by
     constructor <;> linarith
    refine q.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [u.mem_nhds h0] with p ⟨hp1,hp2⟩
    dsimp only[H];by_cases i : p.1≤1/2
    ·have hα:α p.1=1:=smoothTransition.one_of_one_le (by linarith)
     rw[if_pos i,hα,j]
    ·have hβ:β p.1=0:=smoothTransition.zero_of_nonpos (by linarith)
     rw[if_neg i,hβ,h3]
 ·intro s _
  dsimp only[H];by_cases i : s≤1/2
  ·rw[if_pos i];exact e (α s) (_z _)
  ·rw[if_neg i];exact r (β s) (_z _)
lemma _e4 {U V:Set ThreeSphere} (hUV:U⊆V) {K L:Knot}
  (h:IsotopicIn U K L):IsotopicIn V K L:=by
 obtain⟨H,k,j,i,e⟩:=h;exact⟨H,k,j,i,fun s hs=>⟨(e s hs).1,fun z=>hUV ((e s hs).2 z)⟩⟩
def _an (n:ℕ) (z:ℂ × ℂ):ℂ × ℂ :=((z.2/(‖z.2‖:ℂ))^n*z.1,z.2)
def _bt (n:ℕ) (z:ℂ × ℂ):ℂ × ℂ :=(((‖z.2‖:ℂ)/z.2)^n*z.1,z.2)
lemma _al {n:ℕ} {z:ThreeSphere} (hz:z∈axisComplement) :
  (twist n z).val=_an n z.val:=by
 have e:z.val.2≠0:=hz;simp[twist,_an,phase,e]
lemma _ar {n:ℕ} {z:ℂ × ℂ} (hz:z.2≠0) :
  _bt n (_an n z)=z:=by
 have e:(‖z.2‖:ℂ)≠0:=ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz);ext
 ·simp only[_bt,_an]
  rw[← mul_assoc,← mul_pow,div_mul_div_cancel₀ hz,div_self e,one_pow,one_mul]
 ·rfl
lemma _0 {z:ℂ} (hz:z≠0) :
  ContDiffAt ℝ ∞ (fun w:ℂ=>‖w‖) z:=by
 have j:ContDiff ℝ ∞ (fun w:ℂ=>w.re^2+w.im^2) :=((reCLM.contDiff).pow 2).add ((imCLM.contDiff).pow 2);have e:z.re^2+z.im^2≠0:=by
  have:0<‖z‖^2:=sq_pos_of_pos (norm_pos_iff.mpr hz)
  rw[sq_norm,normSq_apply] at this;linarith
 have i:(fun w:ℂ=>‖w‖)=fun w=>sqrt (w.re^2+w.im^2):=by
  funext w
  rw[← sqrt_sq (norm_nonneg w),sq_norm,normSq_apply];ring_nf
 rw[i];exact (contDiffAt_sqrt e).comp z j.contDiffAt
lemma _aw {n:ℕ} {z:ℂ × ℂ} (hz:z.2≠0) :
  ContDiffAt ℝ ∞ (_an n) z:=by
 unfold _an;have e:ContDiffAt ℝ ∞ (fun w:ℂ × ℂ=>‖w.2‖) z :=(_0 hz).comp z contDiffAt_snd;have i:ContDiffAt ℝ ∞ (fun w:ℂ × ℂ=>((‖w.2‖⁻¹:ℝ):ℂ)) z :=ofRealCLM.contDiff.contDiffAt.comp z (e.inv (norm_ne_zero_iff.mpr hz));have j:ContDiffAt ℝ ∞ (fun w:ℂ × ℂ=>w.2/(‖w.2‖:ℂ)) z:=by
  have k:(fun w:ℂ × ℂ=>w.2/(‖w.2‖:ℂ))=fun w=>w.2*((‖w.2‖⁻¹:ℝ):ℂ):=by funext w;simp[div_eq_mul_inv]
  rw[k];exact contDiffAt_snd.mul i
 exact ((j.pow n).mul contDiffAt_fst).prodMk contDiffAt_snd
lemma _cy {n:ℕ} {z:ℂ × ℂ} (hz:z.2≠0) :
  ContDiffAt ℝ ∞ (_bt n) z:=by
 unfold _bt;have e:ContDiffAt ℝ ∞ (fun w:ℂ × ℂ=>(‖w.2‖:ℂ)) z :=
  ofRealCLM.contDiff.contDiffAt.comp z
   ((_0 hz).comp z contDiffAt_snd)
 have j:ContDiffAt ℝ ∞ (fun w:ℂ × ℂ=>w.2⁻¹) z :=
  ((contDiffAt_inv (𝕜:=ℂ) hz).restrict_scalars ℝ).comp z contDiffAt_snd
 have i:ContDiffAt ℝ ∞ (fun w:ℂ × ℂ=>(‖w.2‖:ℂ)/w.2) z:=by
  have k:(fun w:ℂ × ℂ=>(‖w.2‖:ℂ)/w.2)=fun w=>(‖w.2‖:ℂ)*w.2⁻¹:=by funext w;simp[div_eq_mul_inv]
  rw[k];exact e.mul j
 exact ((i.pow n).mul contDiffAt_fst).prodMk contDiffAt_snd
lemma _b2 {n:ℕ} {z:ThreeSphere} (hz:z∈axisComplement) :
  twist n z∈axisComplement:=hz
lemma _c4 (n:ℕ) :
  InjOn (twist n) axisComplement:=by
 intro z₁ hz₁ z₂ hz₂ e;apply Subtype.ext
 have i:_an n z₁.val=_an n z₂.val:=by rw[← _al hz₁,← _al hz₂,e]
 have j:=congrArg (_bt n) i;rwa[_ar hz₁,_ar hz₂] at j
lemma _9 {F G:ℂ × ℂ→ℂ × ℂ} {γ:ℝ→ℂ × ℂ} {t:ℝ} (hγ:DifferentiableAt ℝ γ t) (hγ':deriv γ t≠0) (hF:DifferentiableAt ℝ F (γ t)) (hG:DifferentiableAt ℝ G (F (γ t))) (hinv:∀ u,G (F (γ u))=γ u) :
  deriv (fun u=>F (γ u)) t≠0:=by
 intro e;have k:HasDerivAt (fun u=>F (γ u)) 0 t:=by
  rw[← e];exact (hF.comp t hγ).hasDerivAt
 have j:HasDerivAt (fun u=>G (F (γ u))) (fderiv ℝ G (F (γ t)) 0) t :=hG.hasFDerivAt.comp_hasDerivAt t k;rw[map_zero] at j;have i:(fun u=>G (F (γ u)))=γ:=funext hinv;rw[i] at j;exact hγ' j.deriv
lemma _b9 {n:ℕ} {K:Knot} (hK:IsSmoothKnot K)
  (hax:∀ z:Circle,K z∈axisComplement):IsSmoothKnot (twist n ∘ K):=by
 have e:lift (twist n ∘ K)=fun s=>_an n (lift K s):=by
  funext s
  exact _al (hax (exp s))
 refine⟨?_,?_,?_⟩
 ·intro a b hab
  exact hK.1 (_c4 n (hax a) (hax b) hab)
 ·rw[e,contDiff_iff_contDiffAt]
  intro t;exact (_aw (hax (exp t))).comp t hK.2.1.contDiffAt
 ·intro t
  rw[e];exact _9 (hK.2.1.differentiable (by decide) t) (hK.2.2 t) ((_aw (hax (exp t))).differentiableAt (by decide))
   ((_cy (z:=_an n (lift K t)) (hax (exp t))).differentiableAt (by decide))
   (fun u=>_ar (hax (exp u)))
lemma _dz {n:ℕ} {K L:Knot} (h:IsotopicIn axisComplement K L) :
  IsotopicIn axisComplement (twist n ∘ K) (twist n ∘ L):=by
 obtain⟨H,o,q,k,i⟩:=h;refine⟨fun s=>twist n ∘ H (smoothTransition s),?_,?_,?_,?_⟩
 ·show twist n ∘ H (smoothTransition 0)=twist n ∘ K
  rw[smoothTransition.zero_of_nonpos le_rfl,o]
 ·show twist n ∘ H (smoothTransition 1)=twist n ∘ L
  rw[smoothTransition.one_of_one_le le_rfl,q]
 ·have hsm':ContDiff ℝ ∞ (fun p:ℝ × ℝ=>lift (H (smoothTransition p.1)) p.2) :=k.comp ((smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)
  have j:∀ p:ℝ × ℝ,(lift (H (smoothTransition p.1)) p.2).2≠0:=fun p =>
   (i (smoothTransition p.1) (_z p.1)).2 (exp p.2)
  have l:(fun p:ℝ × ℝ=>lift (twist n ∘ H (smoothTransition p.1)) p.2) =
    fun p:ℝ × ℝ=>_an n (lift (H (smoothTransition p.1)) p.2):=by
   funext p
   exact _al (j p)
  rw[l,contDiff_iff_contDiffAt];intro p;exact (_aw (j p)).comp p hsm'.contDiffAt
 ·intro s _
  have e:=_z s;exact⟨_b9 (i _ e).1 (i _ e).2,fun z=>_b2 ((i _ e).2 z)⟩
def _S (ε:ℝ) (z:ℂ × ℂ):ℂ × ℂ :=((ε:ℂ)*z.1,((sqrt (1 - ε^2*‖z.1‖^2)/‖z.2‖:ℝ):ℂ)*z.2)
def _cf (ε:ℝ) (z:ℂ × ℂ):ℂ × ℂ :=(((ε⁻¹:ℝ):ℂ)*z.1,((sqrt (1 - ε⁻¹^2*‖z.1‖^2)/‖z.2‖:ℝ):ℂ)*z.2)
lemma _dv {ε:ℝ} (hε0:0<ε) (hε1:ε≤1) {z:ThreeSphere} (hz:z∈axisComplement) :
  ‖(_S ε z.val).1‖^2+‖(_S ε z.val).2‖^2=1:=by
 have i:z.val.2≠0:=hz;have e:0<‖z.val.2‖:=norm_pos_iff.mpr i;have j:‖z.val.1‖^2+‖z.val.2‖^2=1:=z.property;have k:0≤1 - ε^2*‖z.val.1‖^2:=by nlinarith[sq_nonneg ‖z.val.1‖,sq_nonneg ‖z.val.2‖]
 simp only[_S,norm_mul,norm_real,norm_eq_abs,abs_of_pos hε0,abs_of_nonneg (div_nonneg (sqrt_nonneg _) e.le)]
 rw[div_mul_cancel₀ _ e.ne',mul_pow,sq_sqrt k];ring
lemma _ap {ε:ℝ} (hε0:0<ε) (hε1:ε≤1) {z:ThreeSphere} (hz:z∈axisComplement) :
  _cf ε (_S ε z.val)=z.val:=by
 have q:z.val.2≠0:=hz;have e:0<‖z.val.2‖:=norm_pos_iff.mpr q;have r:‖z.val.1‖^2+‖z.val.2‖^2=1:=z.property;have o:0<1 - ε^2*‖z.val.1‖^2:=by
  have:ε^2≤1:=by nlinarith
  nlinarith[sq_nonneg ‖z.val.1‖,sq_pos_of_pos e]
 have i:0 < sqrt (1 - ε^2*‖z.val.1‖^2):=sqrt_pos.mpr o;have k:‖(_S ε z.val).2‖=sqrt (1 - ε^2*‖z.val.1‖^2):=by
  simp only[_S,norm_mul,norm_real,norm_eq_abs,abs_of_nonneg (div_nonneg i.le e.le)]
  exact div_mul_cancel₀ _ e.ne'
 have l:ε⁻¹^2*‖(_S ε z.val).1‖^2=‖z.val.1‖^2:=by
  simp only[_S,norm_mul,norm_real,norm_eq_abs,abs_of_pos hε0]
  field_simp[hε0.ne']
 have j:sqrt (1 - ε⁻¹^2*‖(_S ε z.val).1‖^2)=‖z.val.2‖:=by rw[l,show 1-‖z.val.1‖^2=‖z.val.2‖^2 by linarith,sqrt_sq e.le]
 ext
 ·simp only[_cf,_S]
  rw[← mul_assoc,← ofReal_mul,inv_mul_cancel₀ hε0.ne',Complex.ofReal_one,one_mul]
 ·simp only[_cf]
  rw[j,k];simp only[_S]
  rw[← mul_assoc,← ofReal_mul,div_mul_div_cancel₀ i.ne',div_self e.ne',Complex.ofReal_one,one_mul]
lemma _az {ε:ℝ} {z:ℂ × ℂ} (hz2:z.2≠0) (hpos:0<1 - ε^2*‖z.1‖^2) :
  ContDiffAt ℝ ∞ (_S ε) z:=by
 unfold _S;have i:ContDiff ℝ ∞ (fun w:ℂ × ℂ=>‖w.1‖^2):=by
  have:(fun w:ℂ × ℂ=>‖w.1‖^2)=fun w=>w.1.re^2+w.1.im^2:=by funext w;rw[sq_norm,normSq_apply];ring
  rw[this];exact ((reCLM.contDiff.comp contDiff_fst).pow 2).add ((imCLM.contDiff.comp contDiff_fst).pow 2)
 have j:ContDiffAt ℝ ∞ (fun w:ℂ × ℂ=>sqrt (1 - ε^2*‖w.1‖^2)) z :=(contDiffAt_sqrt hpos.ne').comp z (contDiff_const.sub (contDiff_const.mul i)).contDiffAt;have k:ContDiffAt ℝ ∞ (fun w:ℂ × ℂ=>‖w.2‖) z :=(_0 hz2).comp z contDiffAt_snd;have e:ContDiffAt ℝ ∞ (fun w:ℂ × ℂ =>
   ((sqrt (1 - ε^2*‖w.1‖^2)/‖w.2‖:ℝ):ℂ)) z :=
  ofRealCLM.contDiff.contDiffAt.comp z (j.div k (norm_ne_zero_iff.mpr hz2))
 exact (contDiff_const.mul contDiff_fst).contDiffAt.prodMk (e.mul contDiffAt_snd)
def _bo (ε:ℝ) (hε0:0<ε) (hε1:ε≤1) (K:Knot)
  (hax:∀ z:Circle,K z∈axisComplement):Knot :=
 fun z=>⟨_S ε (K z).val,_dv hε0 hε1 (hax z)⟩
lemma _V {ε:ℝ} (hε0:0<ε) (hε1:ε≤1) {K:Knot} (hax:∀ z:Circle,K z∈axisComplement) (z:Circle) :
  _bo ε hε0 hε1 K hax z∈axisComplement:=by
 show (_S ε (K z).val).2≠0
 have i:(K z).val.2≠0:=hax z;have e:0<‖(K z).val.2‖:=norm_pos_iff.mpr i;have k:‖(K z).val.1‖^2+‖(K z).val.2‖^2=1:=(K z).property;have j:0<1 - ε^2*‖(K z).val.1‖^2:=by
  have:ε^2≤1:=by nlinarith
  nlinarith[sq_nonneg ‖(K z).val.1‖,sq_pos_of_pos e]
 simp only[_S,ne_eq,mul_eq_zero,Complex.ofReal_eq_zero,i,or_false]
 exact div_ne_zero (sqrt_pos.mpr j).ne' e.ne'
lemma _cv {ε:ℝ} (hε0:0<ε) (hε1:ε≤1) {K:Knot} (hK:IsSmoothKnot K) (hax:∀ z:Circle,K z∈axisComplement) :
  IsotopicIn axisComplement K (_bo ε hε0 hε1 K hax):=by
 let lam:ℝ→ℝ:=fun s=>1-smoothTransition s*(1 - ε);have e:∀ s,0<lam s:=fun s=>by
  have hs:=_z s;dsimp[lam];nlinarith[hs.1,hs.2]
 have i:∀ s,lam s≤1:=fun s=>by
  have hs:=_z s;dsimp[lam];nlinarith[hs.1,hs.2]
 refine⟨fun s=>_bo (lam s) (e s) (i s) K hax,?_,?_,?_,?_⟩
 ·funext z
  apply Subtype.ext
  have h3:lam 0=1:=by simp[lam,smoothTransition.zero_of_nonpos le_rfl]
  have k:(K z).val.2≠0:=hax z;have j:0<‖(K z).val.2‖:=norm_pos_iff.mpr k;have q:‖(K z).val.1‖^2+‖(K z).val.2‖^2=1:=(K z).property;have h8:sqrt (1-‖(K z).val.1‖^2)=‖(K z).val.2‖:=by rw[show 1-‖(K z).val.1‖^2=‖(K z).val.2‖^2 by linarith,sqrt_sq j.le]
  show _S (lam 0) (K z).val=(K z).val
  rw[h3];ext
  ·simp[_S]
  ·simp[_S,h8,div_self j.ne']
 ·funext z
  apply Subtype.ext
  have w:lam 1=ε:=by simp[lam,smoothTransition.one_of_one_le le_rfl]
  show _S (lam 1) (K z).val=_S ε (K z).val
  rw[w]
 ·rw[contDiff_iff_contDiffAt]
  rintro⟨s,t⟩
  have k:(lift K t).2≠0:=hax (exp t);have j:0<‖(lift K t).2‖:=norm_pos_iff.mpr k;have q:‖(lift K t).1‖^2+‖(lift K t).2‖^2=1:=(K (exp t)).property;have l:0<1-(lam s)^2*‖(lift K t).1‖^2:=by
   have:(lam s)^2≤1:=by nlinarith[e s,i s]
   nlinarith[sq_nonneg ‖(lift K t).1‖,sq_pos_of_pos j]
  have o:ContDiff ℝ ∞ lam:=contDiff_const.sub (smoothTransition.contDiff.mul contDiff_const);have v:ContDiff ℝ ∞ (fun p:ℝ × ℝ=>(lift K p.2).1) :=contDiff_fst.comp (hK.2.1.comp contDiff_snd);have h4:ContDiff ℝ ∞ (fun p:ℝ × ℝ=>(lift K p.2).2) :=contDiff_snd.comp (hK.2.1.comp contDiff_snd);have h6:ContDiff ℝ ∞ (fun p:ℝ × ℝ=>‖(lift K p.2).1‖^2):=by
   have:(fun p:ℝ × ℝ=>‖(lift K p.2).1‖^2) =
     fun p=>(lift K p.2).1.re^2+(lift K p.2).1.im^2:=by
    funext p;rw[sq_norm,normSq_apply];ring
   rw[this];exact ((reCLM.contDiff.comp v).pow 2).add ((imCLM.contDiff.comp v).pow 2)
  have h7:ContDiffAt ℝ ∞ (fun p:ℝ × ℝ =>
    sqrt (1-(lam p.1)^2*‖(lift K p.2).1‖^2)) (s,t) :=
   (contDiffAt_sqrt l.ne').comp (s,t)
    (contDiff_const.sub (((o.comp contDiff_fst).pow 2).mul h6)).contDiffAt
  have h9:ContDiffAt ℝ ∞ (fun p:ℝ × ℝ=>‖(lift K p.2).2‖) (s,t) :=(_0 k).comp (s,t) h4.contDiffAt;have r:ContDiffAt ℝ ∞ (fun p:ℝ × ℝ =>
    ((sqrt (1-(lam p.1)^2*‖(lift K p.2).1‖^2)/‖(lift K p.2).2‖:ℝ):ℂ)) (s,t) :=
   ofRealCLM.contDiff.contDiffAt.comp (s,t) (h7.div h9 j.ne')
  have h5:ContDiffAt ℝ ∞ (fun p:ℝ × ℝ=>((lam p.1:ℝ):ℂ)*(lift K p.2).1) (s,t) :=((ofRealCLM.contDiff.comp (o.comp contDiff_fst)).contDiffAt).mul v.contDiffAt;exact h5.prodMk (r.mul h4.contDiffAt)
 ·intro s _
  refine⟨⟨?_,?_,?_⟩,_V (e s) (i s) hax⟩
  ·intro a b hab
   apply hK.1
   apply Subtype.ext
   have h1:_S (lam s) (K a).val=_S (lam s) (K b).val:=congrArg Subtype.val hab;have h2:=congrArg (_cf (lam s)) h1;rwa[_ap (e s) (i s) (hax a),
    _ap (e s) (i s) (hax b)] at h2
  ·rw[contDiff_iff_contDiffAt]
   intro t;have k:(lift K t).2≠0:=hax (exp t);have j:0<‖(lift K t).2‖:=norm_pos_iff.mpr k;have q:‖(lift K t).1‖^2+‖(lift K t).2‖^2=1:=(K (exp t)).property;have l:0<1-(lam s)^2*‖(lift K t).1‖^2:=by
    have:(lam s)^2≤1:=by nlinarith[e s,i s]
    nlinarith[sq_nonneg ‖(lift K t).1‖,sq_pos_of_pos j]
   exact (_az k l).comp t hK.2.1.contDiffAt
  ·intro t
   have k:(lift K t).2≠0:=hax (exp t);have j:0<‖(lift K t).2‖:=norm_pos_iff.mpr k;have q:‖(lift K t).1‖^2+‖(lift K t).2‖^2=1:=(K (exp t)).property;have l:0<1-(lam s)^2*‖(lift K t).1‖^2:=by
    have:(lam s)^2≤1:=by nlinarith[e s,i s]
    nlinarith[sq_nonneg ‖(lift K t).1‖,sq_pos_of_pos j]
   have hz2':(_S (lam s) (lift K t)).2≠0 :=
    _V (e s) (i s) hax (exp t)
   have hpos':0<1-(lam s)⁻¹^2*‖(_S (lam s) (lift K t)).1‖^2:=by
    have h0:(lam s)⁻¹^2*‖(_S (lam s) (lift K t)).1‖^2=‖(lift K t).1‖^2:=by
     simp only[_S,norm_mul,norm_real,norm_eq_abs,abs_of_pos (e s)]
     field_simp[(e s).ne']
    rw[h0];nlinarith[sq_pos_of_pos j]
   exact _9 (hK.2.1.differentiable (by decide) t) (hK.2.2 t) ((_az k l).differentiableAt (by decide))
    ((_az (ε:=(lam s)⁻¹) hz2' hpos').differentiableAt (by decide))
    (fun u=>_ap (e s) (i s) (hax (exp u)))
def _g (w:ℂ):ℝ :=sqrt (1-‖w‖^2)/(1-w.re)
lemma _e5 {w:ℂ} (hw:‖w‖<1):0<_g w:=by
 have e:0<1-‖w‖^2:=by nlinarith[norm_nonneg w]
 have i:0<1-w.re:=by linarith[re_le_norm w]
 exact div_pos (sqrt_pos.mpr e) i
lemma _bf {z:ThreeSphere} (hz:z∈axisComplement) :
  diagramProjection z =
   (_g z.val.1*(phase z.val.2).re,_g z.val.1*(phase z.val.2).im):=by
 have i:z.val.2≠0:=hz;have e:0<‖z.val.2‖:=norm_pos_iff.mpr i;have k:‖z.val.1‖^2+‖z.val.2‖^2=1:=z.property;have j:sqrt (1-‖z.val.1‖^2)=‖z.val.2‖:=by rw[show 1-‖z.val.1‖^2=‖z.val.2‖^2 by linarith,sqrt_sq e.le]
 simp only[diagramProjection,_g,phase,if_neg i,j,Complex.div_ofReal_re,Complex.div_ofReal_im]
 ext <;> field_simp[e.ne']
lemma _ac {z:ThreeSphere} (hz:z∈axisComplement) :
  z.val.1.re≠1:=by
 have e:0<‖z.val.2‖:=norm_pos_iff.mpr hz;have i:‖z.val.1‖^2+‖z.val.2‖^2=1:=z.property;have h1:‖z.val.1‖<1:=by nlinarith[norm_nonneg z.val.1,sq_pos_of_pos e]
 linarith[re_le_norm z.val.1]
def _b (φ₀:ℝ) (w:ℂ):ℝ :=φ₀+arctan ((w*Complex.exp (-(I*φ₀))).im / (w*Complex.exp (-(I*φ₀))).re)
lemma _Q {φ₀:ℝ} {w:ℂ} (hpos:0<(w*Complex.exp (-(I*φ₀))).re) :
  Complex.exp (I*_b φ₀ w)=phase w:=by
 set u:ℂ:=w*Complex.exp (-(I*φ₀)) with hu_def;have j:u≠0:=fun h=>by simp[h] at hpos
 have l:w≠0:=fun h=>j (by simp[hu_def,h]);have e:‖u‖=‖w‖:=by rw[hu_def,norm_mul,show -(I*(φ₀:ℂ))=((-φ₀:ℝ):ℂ)*I by push_cast;ring,norm_exp_ofReal_mul_I,mul_one]
 set α:ℝ:=arctan (u.im/u.re);have q:cos α=u.re/‖u‖:=by
  rw[cos_arctan];have k:1+(u.im/u.re)^2=(‖u‖ / u.re)^2:=by
   rw[div_pow,div_pow,sq_norm,normSq_apply];field_simp[hpos.ne']
  rw[k,sqrt_sq (div_nonneg (norm_nonneg u) hpos.le),one_div_div]
 have r:sin α=u.im/‖u‖:=by
  rw[sin_arctan];have k:1+(u.im/u.re)^2=(‖u‖ / u.re)^2:=by
   rw[div_pow,div_pow,sq_norm,normSq_apply];field_simp[hpos.ne']
  rw[k,sqrt_sq (div_nonneg (norm_nonneg u) hpos.le)];field_simp[hpos.ne',(norm_pos_iff.mpr j).ne']
 have o:Complex.exp (I*α)=u/(‖u‖:ℂ):=by
  rw[mul_comm I,Complex.exp_mul_I];apply Complex.ext
  ·simp[Complex.cos_ofReal_re,q,Complex.div_ofReal_re]
  ·simp[Complex.sin_ofReal_re,r,Complex.div_ofReal_im]
 rw[_b,ofReal_add,mul_add,Complex.exp_add,o,e,hu_def,phase,if_neg l];have i:Complex.exp (I*φ₀)*Complex.exp (-(I*φ₀))=1:=by rw[← Complex.exp_add,add_neg_cancel,Complex.exp_zero]
 calc Complex.exp (I*φ₀)*(w*Complex.exp (-(I*φ₀))/(‖w‖:ℂ))
       = (Complex.exp (I*φ₀)*Complex.exp (-(I*φ₀)))*w/(‖w‖:ℂ):=by ring
  _ = w/(‖w‖:ℂ):=by rw[i,one_mul]
lemma _x {φ₀:ℝ} {w:ℂ} (hpos:0<(w*Complex.exp (-(I*φ₀))).re) :
  ContDiffAt ℝ ∞ (_b φ₀) w:=by
 unfold _b;have e:ContDiff ℝ ∞ (fun z:ℂ=>z*Complex.exp (-(I*φ₀))) :=contDiff_id.mul contDiff_const;have j:ContDiff ℝ ∞ (fun z:ℂ=>(z*Complex.exp (-(I*φ₀))).re) :=reCLM.contDiff.comp e;have i:ContDiff ℝ ∞ (fun z:ℂ=>(z*Complex.exp (-(I*φ₀))).im) :=imCLM.contDiff.comp e;exact contDiffAt_const.add (contDiff_arctan.contDiffAt.comp w (i.contDiffAt.div j.contDiffAt hpos.ne'))
lemma _cb {F:ℝ→ℝ} (hper:Function.Periodic F (2*π)) {φ₀:ℝ} {w:ℂ} (hpos:0<(w*Complex.exp (-(I*φ₀))).re) :
  F (Complex.arg w)=F (_b φ₀ w):=by
 have e:w≠0:=fun h=>by simp[h] at hpos
 have i:Complex.exp (I*Complex.arg w)=Complex.exp (I*_b φ₀ w):=by
  rw[_Q hpos,phase,if_neg e];have l:=norm_mul_exp_arg_mul_I w;have s:(‖w‖:ℂ)≠0:=ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr e);rw[mul_comm I,eq_div_iff s,mul_comm];exact l
 rw[exp_eq_exp_iff_exists_int] at i;obtain⟨k,q⟩:=i;have j:Complex.arg w=_b φ₀ w+k*(2*π):=by
  have o:I*(Complex.arg w:ℂ) =
    I*((_b φ₀ w+k*(2*π):ℝ):ℂ):=by
   push_cast;linear_combination q
  have r:(Complex.arg w:ℂ)=((_b φ₀ w+k*(2*π):ℝ):ℂ) :=mul_left_cancel₀ I_ne_zero o;exact ofReal_injective r
 rw[j];exact hper.int_mul k (_b φ₀ w)
lemma _ag {F:ℝ→ℝ} (hsm:ContDiff ℝ ∞ F) (hper:Function.Periodic F (2*π)) {w:ℂ} (hw:w≠0) :
  ContDiffAt ℝ ∞ (fun z:ℂ=>F (Complex.arg z)) w:=by
 set e:ℝ:=Complex.arg w;have i:0<(w*Complex.exp (-(I*e))).re:=by
  have k:=norm_mul_exp_arg_mul_I w;have l:w*Complex.exp (-(I*e))=(‖w‖:ℂ):=by
   calc w*Complex.exp (-(I*e))
         = (‖w‖:ℂ)*Complex.exp ((e:ℂ)*I)*Complex.exp (-(I*e)):=by
         rw[k]
    _ = (‖w‖:ℂ)*Complex.exp ((e:ℂ)*I+-(I*e)):=by rw[mul_assoc,← Complex.exp_add]
    _ = (‖w‖:ℂ):=by rw[show (e:ℂ)*I+-(I*e)=0 by ring,Complex.exp_zero,mul_one]
  rw[l,ofReal_re];exact norm_pos_iff.mpr hw
 have j:IsOpen {z:ℂ | 0<(z*Complex.exp (-(I*e))).re} :=isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_id.mul continuous_const));refine (hsm.contDiffAt.comp w (_x i)).congr_of_eventuallyEq ?_
 filter_upwards [j.mem_nhds i] with z hz
 exact _cb hper hz
def _o (ψ:ℝ→ℝ) (z:ℂ × ℂ):ℂ × ℂ :=(z.1,Complex.exp (((ψ (Complex.arg z.2)-Complex.arg z.2:ℝ):ℂ)*I)*z.2)
lemma _cr (ψ:ℝ→ℝ) (z:ThreeSphere) :
  ‖(_o ψ z.val).1‖^2+‖(_o ψ z.val).2‖^2=1:=by
 simp only[_o,norm_mul,norm_exp_ofReal_mul_I,one_mul]
 exact z.property
def _B (ψ:ℝ→ℝ) (K:Knot):Knot :=fun z=>⟨_o ψ (K z).val,_cr ψ (K z)⟩
lemma _s (ψ:ℝ→ℝ) {K:Knot} (hax:∀ z:Circle,K z∈axisComplement) (z:Circle) :
  _B ψ K z∈axisComplement:=by
 show (_o ψ (K z).val).2≠0
 simp only[_o,ne_eq,mul_eq_zero,Complex.exp_ne_zero,false_or]
 exact hax z
lemma _bj {ψ:ℝ→ℝ} {z:ℂ × ℂ} (hz:z.2≠0) :
  phase (_o ψ z).2=Complex.exp (I*ψ (Complex.arg z.2)):=by
 have i:(_o ψ z).2≠0:=by simp[_o,Complex.exp_ne_zero,hz]
 rw[phase,if_neg i];simp only[_o,norm_mul,norm_exp_ofReal_mul_I,one_mul]
 have e:=norm_mul_exp_arg_mul_I z.2;have j:(‖z.2‖:ℂ)≠0:=ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz);rw[div_eq_iff j]
 calc Complex.exp (((ψ (Complex.arg z.2)-Complex.arg z.2:ℝ):ℂ)*I)*z.2
       = Complex.exp (((ψ (Complex.arg z.2)-Complex.arg z.2:ℝ):ℂ)*I) *
       (↑‖z.2‖*Complex.exp (↑(Complex.arg z.2)*I)):=by rw[e]
  _ = ↑‖z.2‖*(Complex.exp (((ψ (Complex.arg z.2)-Complex.arg z.2:ℝ):ℂ)*I) *
       Complex.exp (↑(Complex.arg z.2)*I)):=by ring
  _ = ↑‖z.2‖*Complex.exp (I*↑(ψ (Complex.arg z.2))):=by
       rw[← Complex.exp_add];congr 2;push_cast;ring
  _ = Complex.exp (I*↑(ψ (Complex.arg z.2)))*↑‖z.2‖:=mul_comm _ _
lemma _ci {ψ:ℝ→ℝ} (hsm:ContDiff ℝ ∞ ψ) (hshift:∀ φ,ψ (φ+2*π)=ψ φ+2*π) (hpos:∀ φ,0<deriv ψ φ) :
  ∃ ψinv:ℝ→ℝ,ContDiff ℝ ∞ ψinv ∧(∀ φ,ψinv (φ+2*π)=ψinv φ+2*π) ∧
   (∀ φ,ψinv (ψ φ)=φ)∧(∀ φ,ψ (ψinv φ)=φ):=by
 have j:StrictMono ψ :=strictMono_of_deriv_pos hpos;have r:Function.Surjective ψ:=by
  intro y;have s:Continuous ψ:=hsm.continuous;have o:∀ k:ℤ,ψ (k*(2*π))=ψ 0+k*(2*π):=by
   intro k;induction k using Int.induction_on with
   | zero=>simp
   | succ n ih =>
    push_cast at ih ⊢;rw[show ((n:ℝ)+1)*(2*π)=(n:ℝ)*(2*π)+2*π by ring,hshift,ih];ring
   | pred n ih =>
    push_cast at ih ⊢;have h:=hshift ((-(n:ℝ)-1)*(2*π));rw[show (-(n:ℝ)-1)*(2*π)+2*π=-(n:ℝ)*(2*π) by ring] at h;linarith
  have v:(0:ℝ)<2*π:=by positivity
  obtain⟨k₁,h0⟩:=exists_int_lt ((y - ψ 0)/(2*π));obtain⟨k₂,u⟩:=exists_int_gt ((y - ψ 0)/(2*π));have h5:ψ (k₁*(2*π))≤y:=by rw[o k₁];linarith[(lt_div_iff₀ v).mp h0]
  have h2:y≤ψ (k₂*(2*π)):=by rw[o k₂];linarith[(div_lt_iff₀ v).mp u]
  have h4:(k₁:ℝ)*(2*π)≤(k₂:ℝ)*(2*π):=by
   have:(k₁:ℝ)<(k₂:ℝ):=lt_trans h0 u
   nlinarith
  obtain⟨x,-,hx⟩:=intermediate_value_Icc h4 s.continuousOn ⟨h5,h2⟩;exact⟨x,hx⟩
 let e:ℝ ≃ ℝ:=Equiv.ofBijective ψ ⟨j.injective,r⟩;have h1:∀ x,e x=ψ x:=fun _=>rfl;have i:∀ y,ψ (e.symm y)=y:=fun y=>e.apply_symm_apply y;have q:∀ x,e.symm (ψ x)=x:=fun x=>e.symm_apply_apply x;refine⟨e.symm,?_,?_,q,i⟩
 ·rw[contDiff_iff_contDiffAt]
  intro y;set x:=e.symm y;have w:ψ x=y:=i y;have hd:HasDerivAt ψ (deriv ψ x) x:=(hsm.differentiable (by decide) x).hasDerivAt;let f':ℝ ≃L[ℝ] ℝ:=(LinearEquiv.smulOfNeZero ℝ ℝ (deriv ψ x) (hpos x).ne').toContinuousLinearEquiv;have hf':HasFDerivAt ψ (f':ℝ →L[ℝ] ℝ) x:=by
   have h6:(f':ℝ →L[ℝ] ℝ)=ContinuousLinearMap.smulRight (1:ℝ →L[ℝ] ℝ) (deriv ψ x):=by ext;simp[f']
   rw[h6];exact hd.hasFDerivAt
  have h3:ContDiffAt ℝ ∞ ((hsm.contDiffAt (x:=x)).localInverse hf' (by decide)) y:=by
   rw[← w];exact (hsm.contDiffAt (x:=x)).to_localInverse hf' (by decide)
  refine h3.congr_of_eventuallyEq ?_
  have l:=((hsm.contDiffAt (x:=x)).hasStrictFDerivAt' hf' (by decide)).eventually_right_inverse;rw[w] at l;filter_upwards [l] with z hz
  exact j.injective ((i z).trans hz.symm)
 ·intro φ
  apply j.injective
  rw[i,hshift,i]
lemma _b8 {ψ:ℝ→ℝ} (hsm:ContDiff ℝ ∞ ψ) (hshift:∀ φ,ψ (φ+2*π)=ψ φ+2*π) (hpos:∀ φ,0<deriv ψ φ) {K:Knot} (hK:IsSmoothKnot K) (hax:∀ z:Circle,K z∈axisComplement) :
  IsotopicIn axisComplement K (_B ψ K):=by
 let e:ℝ→ℝ→ℝ:=fun s φ=>(1-smoothTransition s)*φ+smoothTransition s*ψ φ;have q:∀ s φ,e s (φ+2*π)=e s φ+2*π:=fun s φ=>by
  dsimp[e];rw[hshift];ring
 have a4:∀ s,Function.Periodic (fun φ=>e s φ - φ) (2*π):=fun s φ=>by
  dsimp;linarith[q s φ]
 have a1:∀ s,ContDiff ℝ ∞ (e s):=fun s =>
  (contDiff_const.mul contDiff_id).add (contDiff_const.mul hsm)
 have a6:∀ s φ,0<deriv (e s) φ:=fun s φ=>by
  have b5:HasDerivAt (fun x=>(1-smoothTransition s)*x) (1-smoothTransition s) φ:=by simpa using (hasDerivAt_id φ).const_mul (1-smoothTransition s)
  have b4:HasDerivAt (fun x=>smoothTransition s*ψ x) (smoothTransition s*deriv ψ φ) φ :=(hsm.differentiable (by decide) φ).hasDerivAt.const_mul (smoothTransition s);have b1:deriv (e s) φ=(1-smoothTransition s)+smoothTransition s*deriv ψ φ :=(b5.add b4).deriv;rw[b1];have ht:=_z s;have hp:=hpos φ;by_cases h0 : smoothTransition s=0
  ·rw[h0];norm_num
  ·have b6:0 < smoothTransition s:=lt_of_le_of_ne ht.1 (Ne.symm h0)
   nlinarith[ht.2]
 refine⟨fun s=>_B (e s) K,?_,?_,?_,?_⟩
 ·funext z
  apply Subtype.ext
  have h0:e 0=id:=by funext φ;simp[e,smoothTransition.zero_of_nonpos le_rfl]
  simp[_B,_o,h0]
 ·funext z
  apply Subtype.ext
  have h1:e 1=ψ:=by funext φ;simp[e,smoothTransition.one_of_one_le le_rfl]
  simp[_B,_o,h1]
 ·rw[contDiff_iff_contDiffAt]
  rintro⟨s,t⟩
  have b3:ContDiff ℝ ∞ (fun p:ℝ × ℝ=>(lift K p.2).1) :=contDiff_fst.comp (hK.2.1.comp contDiff_snd);have a9:ContDiff ℝ ∞ (fun p:ℝ × ℝ=>(lift K p.2).2) :=contDiff_snd.comp (hK.2.1.comp contDiff_snd);have a3:Function.Periodic (fun φ=>ψ φ - φ) (2*π):=fun φ=>by
   dsimp;linarith[hshift φ]
  have a7:ContDiff ℝ ∞ (fun φ=>ψ φ - φ):=hsm.sub contDiff_id;have l:ContDiffAt ℝ ∞
    (fun p:ℝ × ℝ=>ψ (Complex.arg (lift K p.2).2)-Complex.arg (lift K p.2).2) (s,t):=by
   exact (_ag (F:=fun φ=>ψ φ - φ) a7 a3 (hax (exp t))).comp (s,t) a9.contDiffAt
  have h8:(fun p:ℝ × ℝ=>e p.1 (Complex.arg (lift K p.2).2)-Complex.arg (lift K p.2).2) =
    fun p=>smoothTransition p.1*(ψ (Complex.arg (lift K p.2).2)-Complex.arg (lift K p.2).2):=by
   funext p;dsimp[e];ring
  have r:ContDiff ℝ ∞ Complex.exp :=
   (Complex.contDiff_exp (n:=∞) (𝕜:=ℂ)).restrict_scalars ℝ
  have h2:ContDiffAt ℝ ∞ (fun p:ℝ × ℝ =>
    Complex.exp (((e p.1 (Complex.arg (lift K p.2).2)-Complex.arg (lift K p.2).2:ℝ):ℂ)*I)) (s,t):=by
   have a8:ContDiffAt ℝ ∞ (fun p:ℝ × ℝ =>
     e p.1 (Complex.arg (lift K p.2).2)-Complex.arg (lift K p.2).2) (s,t):=by
    rw[h8];exact (smoothTransition.contDiff.comp contDiff_fst).contDiffAt.mul l
   have hc:ContDiffAt ℝ ∞ (fun p:ℝ × ℝ =>
     ((e p.1 (Complex.arg (lift K p.2).2)-Complex.arg (lift K p.2).2:ℝ):ℂ)*I) (s,t) :=
    (ofRealCLM.contDiff.contDiffAt.comp (s,t) a8).mul contDiffAt_const
   exact r.contDiffAt.comp (s,t) hc
  show ContDiffAt ℝ ∞ (fun p:ℝ × ℝ =>
   ((lift K p.2).1,Complex.exp (((e p.1 (Complex.arg (lift K p.2).2)-Complex.arg (lift K p.2).2:ℝ):ℂ)*I) *(lift K p.2).2)) (s,t)
  exact b3.contDiffAt.prodMk (h2.mul a9.contDiffAt)
 ·intro s _
  obtain⟨ψinv,h9,j,a5,b2⟩ :=
   _ci (a1 s) (q s) (a6 s)
  have i:∀ z:ℂ × ℂ,z.2≠0→_o ψinv (_o (e s) z)=z:=by
   intro z hz;have hz':(_o (e s) z).2≠0:=(by simp[_o,Complex.exp_ne_zero,hz]);have h3:=_bj (ψ:=e s) hz;have h6:Function.Periodic (fun φ=>ψinv φ - φ) (2*π):=fun φ=>by
    dsimp;linarith[j φ]
   have o:(Complex.exp (I*Complex.arg (_o (e s) z).2)) =
     Complex.exp (I*e s (Complex.arg z.2)):=by
    rw[← h3,phase,if_neg hz'];have b0:=norm_mul_exp_arg_mul_I (_o (e s) z).2;have hn:(‖(_o (e s) z).2‖:ℂ)≠0 :=ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz');rw[mul_comm I,eq_div_iff hn,mul_comm];exact b0
   rw[exp_eq_exp_iff_exists_int] at o;obtain⟨k,hk⟩:=o;have h7:Complex.arg (_o (e s) z).2=e s (Complex.arg z.2)+k*(2*π):=by
    have h1:I*(Complex.arg (_o (e s) z).2:ℂ) =
      I*((e s (Complex.arg z.2)+k*(2*π):ℝ):ℂ):=by
     push_cast;linear_combination hk
    exact ofReal_injective (mul_left_cancel₀ I_ne_zero h1)
   have h4:ψinv (Complex.arg (_o (e s) z).2)-Complex.arg (_o (e s) z).2 =
     -(e s (Complex.arg z.2)-Complex.arg z.2):=by
    have hp:=h6.int_mul k (e s (Complex.arg z.2));rw[h7,hp,a5];ring
   ext
   ·rfl
   ·show Complex.exp (((ψinv (_o (e s) z).2.arg - (_o (e s) z).2.arg:ℝ):ℂ)*I) *(_o (e s) z).2=z.2
    rw[h4];simp only[_o,← mul_assoc,← Complex.exp_add]
    have:(↑(-(e s (Complex.arg z.2)-Complex.arg z.2)):ℂ)*I +
      (↑(e s (Complex.arg z.2)-Complex.arg z.2):ℂ)*I=0:=by push_cast;ring
    rw[this,Complex.exp_zero,one_mul]
  have r:ContDiff ℝ ∞ Complex.exp :=
   (Complex.contDiff_exp (n:=∞) (𝕜:=ℂ)).restrict_scalars ℝ
  have v:∀ {w:ℂ × ℂ},w.2≠0 → ContDiffAt ℝ ∞ (_o (e s)) w:=fun {w} hw=>by
   have l:ContDiffAt ℝ ∞ (fun z:ℂ × ℂ=>e s (Complex.arg z.2)-Complex.arg z.2) w :=
    (_ag (F:=fun φ=>e s φ - φ) ((a1 s).sub contDiff_id) (a4 s) hw).comp w contDiffAt_snd
   have a0:ContDiffAt ℝ ∞ (fun z:ℂ × ℂ =>
     Complex.exp (((e s (Complex.arg z.2)-Complex.arg z.2:ℝ):ℂ)*I)) w :=
    r.contDiffAt.comp w
     ((ofRealCLM.contDiff.contDiffAt.comp w l).mul contDiffAt_const)
   exact contDiffAt_fst.prodMk (a0.mul contDiffAt_snd)
  have a2:∀ {w:ℂ × ℂ},w.2≠0 → ContDiffAt ℝ ∞ (_o ψinv) w:=fun {w} hw=>by
   have h5:Function.Periodic (fun φ=>ψinv φ - φ) (2*π):=fun φ=>by
    dsimp;linarith[j φ]
   have l:ContDiffAt ℝ ∞ (fun z:ℂ × ℂ=>ψinv (Complex.arg z.2)-Complex.arg z.2) w :=
    (_ag (F:=fun φ=>ψinv φ - φ) (h9.sub contDiff_id) h5 hw).comp w contDiffAt_snd
   have a0:ContDiffAt ℝ ∞ (fun z:ℂ × ℂ =>
     Complex.exp (((ψinv (Complex.arg z.2)-Complex.arg z.2:ℝ):ℂ)*I)) w :=
    r.contDiffAt.comp w
     ((ofRealCLM.contDiff.contDiffAt.comp w l).mul contDiffAt_const)
   exact contDiffAt_fst.prodMk (a0.mul contDiffAt_snd)
  refine⟨⟨?_,?_,?_⟩,_s (e s) hax⟩
  ·intro a b hab
   apply hK.1
   apply Subtype.ext
   have h1:=congrArg (fun x:ThreeSphere=>_o ψinv x.val) hab;simpa[_B,i _ (hax a),i _ (hax b)] using h1
  ·rw[contDiff_iff_contDiffAt]
   intro t;show ContDiffAt ℝ ∞ (fun u=>_o (e s) (lift K u)) t
   exact (v (hax (exp t))).comp t hK.2.1.contDiffAt
  ·intro t
   have hw':(_o (e s) (lift K t)).2≠0 :=
    _s (e s) hax (exp t)
   show deriv (fun u=>_o (e s) (lift K u)) t≠0
   exact _9 (hK.2.1.differentiable (by decide) t) (hK.2.2 t) ((v (hax (exp t))).differentiableAt (by decide)) ((a2 hw').differentiableAt (by decide)) (fun u=>i (lift K u) (hax (exp u)))
lemma _ai (c:ℂ) {r:ℝ} (hr:0<r) (lines:Finset (ℂ × ℂ)) (hne:∀ L∈lines,L.2≠0) :
  ∃ p:ℂ,‖p-c‖<r∧∀ L∈lines,
   (p-L.1).re*L.2.im≠(p-L.1).im*L.2.re:=by
 let v:Finset ℝ:=lines.image (fun L=>L.1.im);have q:(Ioo (c.im-r/2) (c.im+r/2)).Infinite :=Set.Ioo_infinite (by linarith);obtain⟨y,i,s⟩:=(q.sdiff v.finite_toSet).nonempty;let u:Finset ℝ:=lines.image (fun L=>L.1.re+(y-L.1.im)*L.2.re/L.2.im);have k:(Ioo (c.re-r/2) (c.re+r/2)).Infinite :=Set.Ioo_infinite (by linarith);obtain⟨x,e,l⟩:=(k.sdiff u.finite_toSet).nonempty;refine⟨⟨x,y⟩,?_,?_⟩
 ·have h0:|x-c.re| < r/2:=abs_lt.mpr ⟨by linarith[e.1],by linarith[e.2]⟩
  have w:|y-c.im| < r/2:=abs_lt.mpr ⟨by linarith[i.1],by linarith[i.2]⟩;have h5:‖(⟨x,y⟩:ℂ)-c‖^2<r^2:=by
   rw[sq_norm,normSq_apply];have h1:(x-c.re)^2<(r/2)^2:=(by nlinarith[abs_lt.mp h0]);have h2:(y-c.im)^2<(r/2)^2:=(by nlinarith[abs_lt.mp w]);simp only[sub_re,sub_im]
   nlinarith
  nlinarith[norm_nonneg ((⟨x,y⟩:ℂ)-c)]
 ·intro L hL heq
  simp only[sub_re,sub_im] at heq
  by_cases o : L.2.im=0
  ·have h3:L.2.re≠0:=by
    intro h4;exact hne L hL (Complex.ext h4 o)
   rw[o,mul_zero] at heq;have h6:y-L.1.im=0:=(mul_eq_zero.mp heq.symm).resolve_right h3;apply s
   exact mem_coe.mpr (mem_image.mpr ⟨L,hL,by linarith⟩)
  ·have j:x=L.1.re+(y-L.1.im)*L.2.re/L.2.im:=by
    have h1:x-L.1.re=(y-L.1.im)*L.2.re/L.2.im:=by rw[eq_div_iff o];exact heq
    linarith
   apply l
   exact mem_coe.mpr (mem_image.mpr ⟨L,hL,j.symm⟩)
lemma _bm {w:ℕ} (c:Fin w→ℂ) {r:ℝ} (hr:0<r) :
  ∃ p:Fin w→ℂ,(∀ i,‖p i-c i‖<r) ∧(∀ i j,i≠j→(p i).re≠(p j).re) ∧
   (∀ i₁ j₁ i₂ j₂:Fin w,i₁<j₁ → i₂<j₂→(i₁,j₁)≠(i₂,j₂) →
    (p i₁ - p j₁).re*(p i₂ - p j₂).im≠(p i₁ - p j₁).im*(p i₂ - p j₂).re):=by
 induction w with
 | zero =>
  exact⟨Fin.elim0,fun i=>i.elim0,fun i=>i.elim0,fun i=>i.elim0⟩
 | succ m ih =>
  obtain⟨p₀,h4,h3,h7⟩:=ih (fun i:Fin m=>c i.castSucc);let h6:Finset (ℂ × ℂ):=Finset.univ.image (fun i:Fin m=>(p₀ i,I));let a0:Finset (Fin m × Fin m):=Finset.univ.filter (fun q:Fin m × Fin m=>q.1<q.2);let h9:Finset (ℂ × ℂ) :=
   (Finset.univ ×ˢ a0).image (fun kp:Fin m × (Fin m × Fin m) =>
    (p₀ kp.1,p₀ kp.2.1-p₀ kp.2.2))
  let lines:Finset (ℂ × ℂ):=h6∪h9;have v:∀ L∈lines,L.2≠0:=by
   intro L hL;rcases mem_union.mp hL with hv | hp
   ·obtain⟨i,-,rfl⟩:=mem_image.mp hv
    exact I_ne_zero
   ·obtain⟨⟨k,⟨i,j⟩⟩,s,rfl⟩:=mem_image.mp hp
    have a1:i<j:=(mem_filter.mp (mem_product.mp s).2).2;intro h0;have u:p₀ i=p₀ j:=sub_eq_zero.mp h0;exact h3 i j a1.ne (congrArg Complex.re u)
  obtain⟨q,h5,l⟩:=_ai (c (Fin.last m)) hr lines v;let p:Fin (m+1)→ℂ:=Fin.snoc p₀ q;have e:∀ i:Fin m,p i.castSucc=p₀ i:=fun i=>by simp[p]
  have o:p (Fin.last m)=q:=by simp[p]
  refine⟨p,?_,?_,?_⟩
  ·intro i
   refine Fin.lastCases ?_ (fun j=>?_) i
   ·rw[o];exact h5
   ·rw[e];exact h4 j
  ·intro i j a1
   revert a1
   refine Fin.lastCases ?_ (fun i'=>?_) i
   ·refine Fin.lastCases (fun h=>absurd rfl h) (fun j'=>?_) j
    intro _ u;have s:(p₀ j',I)∈lines :=mem_union_left _ (mem_image.mpr ⟨j',mem_univ _,rfl⟩);have h8:=l _ s;rw[o,e] at u;apply h8
    simp[u]
   ·refine Fin.lastCases ?_ (fun j'=>?_) j
    ·intro _ u
     have s:(p₀ i',I)∈lines :=mem_union_left _ (mem_image.mpr ⟨i',mem_univ _,rfl⟩);have h8:=l _ s;rw[o,e] at u;apply h8
     simp[u]
    ·intro hne
     rw[e,e];exact h3 i' j' (fun h=>hne (congrArg Fin.castSucc h))
  ·intro i₁ j₁ i₂ j₂ h1 h2 hne
   have a6:i₁≠Fin.last m:=fun h=>by
    rw[h] at h1;exact not_lt_of_ge (Fin.le_last j₁) h1
   have a5:i₂≠Fin.last m:=fun h=>by
    rw[h] at h2;exact not_lt_of_ge (Fin.le_last j₂) h2
   obtain⟨i₁',rfl⟩:=Fin.exists_castSucc_eq.mpr a6;obtain⟨i₂',rfl⟩:=Fin.exists_castSucc_eq.mpr a5;revert h1 h2 hne
   refine Fin.lastCases ?_ (fun j₁'=>?_) j₁
   ·refine Fin.lastCases ?_ (fun j₂'=>?_) j₂
    ·intro _ _ hneq
     have a2:i₁'≠i₂':=fun h=>hneq (by simp[h]);rcases lt_or_gt_of_ne a2 with hlt | hgt
     ·have s:(p₀ i₁',p₀ i₁'-p₀ i₂')∈lines :=
       mem_union_right _ (mem_image.mpr
        ⟨(i₁',(i₁',i₂')),mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,hlt⟩⟩,rfl⟩)
      intro u;apply l _ s
      rw[e,e,o] at u;simp only[sub_re,sub_im] at u ⊢
      linarith
     ·have s:(p₀ i₂',p₀ i₂'-p₀ i₁')∈lines :=
       mem_union_right _ (mem_image.mpr
        ⟨(i₂',(i₂',i₁')),mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,hgt⟩⟩,rfl⟩)
      intro u;apply l _ s
      rw[e,e,o] at u;simp only[sub_re,sub_im] at u ⊢
      linarith
    ·intro _ h2' _ u
     have a4:i₂'<j₂':=Fin.castSucc_lt_castSucc_iff.mp h2';have s:(p₀ i₁',p₀ i₂'-p₀ j₂')∈lines :=
      mem_union_right _ (mem_image.mpr
       ⟨(i₁',(i₂',j₂')),mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,a4⟩⟩,rfl⟩)
     apply l _ s
     rw[e,e,e,o] at u;simp only[sub_re,sub_im] at u ⊢
     linarith
   ·refine Fin.lastCases ?_ (fun j₂'=>?_) j₂
    ·intro h1' _ _ u
     have a3:i₁'<j₁':=Fin.castSucc_lt_castSucc_iff.mp h1';have s:(p₀ i₂',p₀ i₁'-p₀ j₁')∈lines :=
      mem_union_right _ (mem_image.mpr
       ⟨(i₂',(i₁',j₁')),mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,a3⟩⟩,rfl⟩)
     apply l _ s
     rw[e,e,e,o] at u;simp only[sub_re,sub_im] at u ⊢
     linarith
    ·intro h1' h2' hneq
     rw[e,e,e,e];exact h7 i₁' j₁' i₂' j₂' (Fin.castSucc_lt_castSucc_iff.mp h1') (Fin.castSucc_lt_castSucc_iff.mp h2') (fun h=>hneq (by cases h;rfl))
lemma _bv {K:Knot} (hw:2≤wrappingNumber K) :
  ∃ L₀:Knot,IsotopicIn axisComplement K L₀ ∧(∀ t:ℝ,L₀ (exp t)∈meridianInterior →deriv (fun s:ℝ ↦ (lift L₀ s).2.im) t≠0) ∧(L₀ ⁻¹' meridianInterior).Finite ∧
   (L₀ ⁻¹' meridianInterior).ncard=wrappingNumber K:=by
 let S:Set ℕ:={m:ℕ | ∃ L:Knot,IsotopicIn axisComplement K L ∧
  (∀ t:ℝ,L (exp t)∈meridianInterior →deriv (fun s:ℝ ↦ (lift L s).2.im) t≠0) ∧
  (L ⁻¹' meridianInterior).Finite∧(L ⁻¹' meridianInterior).ncard=m}
 have i:S.Nonempty:=by
  by_contra e
  rw[Set.not_nonempty_iff_eq_empty] at e;have:wrappingNumber K=0:=by
   change sInf S=0;rw[e,Nat.sInf_empty]
  omega
 exact Nat.sInf_mem i
lemma _b6 (w:ℂ):_b 0 w=arctan (w.im/w.re):=by
 simp[_b]
lemma _l {w:ℂ} (hre:0<w.re) :
  Complex.arg w=_b 0 w:=by
 have v:w≠0:=fun h=>by simp[h] at hre
 have q:0<(w*Complex.exp (-(I*(0:ℝ)))).re:=by simpa using hre
 have e:Complex.exp (I*Complex.arg w)=Complex.exp (I*_b 0 w):=by
  rw[_Q q,phase,if_neg v];have o:=norm_mul_exp_arg_mul_I w;have hn:(‖w‖:ℂ)≠0:=ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr v);rw[mul_comm I,eq_div_iff hn,mul_comm];exact o
 rw[exp_eq_exp_iff_exists_int] at e;obtain⟨k,hk⟩:=e;have l:Complex.arg w=_b 0 w+k*(2*π):=by
  have u:I*(Complex.arg w:ℂ) =
    I*((_b 0 w+k*(2*π):ℝ):ℂ):=by
   push_cast;linear_combination hk
  exact ofReal_injective (mul_left_cancel₀ I_ne_zero u)
 have h0:-(π / 2)<_b 0 w∧_b 0 w<π / 2:=by
  rw[_b6];exact⟨neg_pi_div_two_lt_arctan _,arctan_lt_pi_div_two _⟩
 have s:-π<Complex.arg w∧Complex.arg w≤π :=⟨neg_pi_lt_arg w,arg_le_pi w⟩;have r:k=0:=by
  have h3:0<π:=pi_pos;have u:(k:ℝ)*(2*π)<3/2*π:=by linarith
  have h2:-(3/2*π)<(k:ℝ)*(2*π):=by linarith
  have i:(k:ℝ)<1:=by nlinarith
  have j:(-1:ℝ)<(k:ℝ):=by nlinarith
  have h4:k<1:=by exact_mod_cast i
  have h5:-1<k:=by exact_mod_cast j
  omega
 simp[l,r]
lemma _bp {w:ℂ} (hw:w≠0) :
  phase w=1↔w.im=0∧0<w.re:=by
 rw[phase,if_neg hw];have k:0<‖w‖:=norm_pos_iff.mpr hw;have j:(‖w‖:ℂ)≠0:=ofReal_ne_zero.mpr k.ne';rw[div_eq_one_iff_eq j];constructor
 ·intro h
  refine⟨by rw[h];simp,by rw[h];simpa using k⟩
 ·rintro⟨i,o⟩
  have e:‖w‖=w.re:=by
   have l:‖w‖^2=w.re^2:=by rw[sq_norm,normSq_apply,i];ring
   nlinarith[norm_nonneg w]
  exact Complex.ext (by simp[e]) (by simp[i])
lemma _d5 (θ:ℝ) :
  ‖Complex.exp ((θ:ℂ)*I)-1‖≤|θ|:=by
 have j:‖Complex.exp ((θ:ℂ)*I)-1‖^2≤θ^2:=by
  rw[sq_norm,normSq_apply,Complex.exp_mul_I];simp only[sub_re,add_re,Complex.cos_ofReal_re,mul_re,Complex.sin_ofReal_re,Complex.I_re,mul_zero,Complex.sin_ofReal_im,Complex.I_im,mul_one,sub_self,add_zero,Complex.one_re,sub_im,add_im,Complex.cos_ofReal_im,mul_im,zero_add,Complex.one_im,sub_zero]
  have e:(cos θ - 1)*(cos θ - 1)+sin θ*sin θ =
    4*sin (θ / 2)^2:=by
   have k:cos θ=1-2*sin (θ / 2)^2:=by
    have:=Real.cos_two_mul (θ / 2)
    have i:=sin_sq_add_cos_sq (θ / 2);rw[show 2*(θ / 2)=θ by ring] at this;linarith
   have l:sin θ=2*sin (θ / 2)*cos (θ / 2):=by
    have:=sin_two_mul (θ / 2)
    rwa[show 2*(θ / 2)=θ by ring] at this
   have i:=sin_sq_add_cos_sq (θ / 2);rw[k,l];nlinarith
  rw[e];have hs:|sin (θ / 2)|≤|θ / 2|:=abs_sin_le_abs;have o:sin (θ / 2)^2≤(θ / 2)^2:=by
   rw[← sq_abs (sin (θ / 2)),← sq_abs (θ / 2)];nlinarith[abs_nonneg (sin (θ / 2)),abs_nonneg (θ / 2)]
  linarith
 have hsq':‖Complex.exp ((θ:ℂ)*I)-1‖^2≤|θ|^2:=by rwa[sq_abs]
 nlinarith[norm_nonneg (Complex.exp ((θ:ℂ)*I)-1),abs_nonneg θ]
lemma _T {w:ℂ} (hw:w≠0) :
  ‖phase w-1‖≤|Complex.arg w|:=by
 have e:=norm_mul_exp_arg_mul_I w;have j:(‖w‖:ℂ)≠0:=ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw);have i:phase w=Complex.exp ((Complex.arg w:ℂ)*I):=by rw[phase,if_neg hw,div_eq_iff j,mul_comm];exact e.symm
 rw[i];exact _d5 (Complex.arg w)
lemma _at {γ:ℝ→ℂ × ℂ} {t:ℝ} (hγ:DifferentiableAt ℝ γ t) (him:(γ t).2.im=0) (hre:0<(γ t).2.re) :
  HasDerivAt (fun s=>_b 0 (γ s).2)
   (deriv (fun s=>(γ s).2.im) t/(γ t).2.re) t:=by
 have r:DifferentiableAt ℝ (fun s=>(γ s).2) t:=differentiableAt_snd.comp t hγ;have l:HasDerivAt (fun s=>(γ s).2.re) (deriv (fun s=>(γ s).2.re) t) t :=(reCLM.differentiableAt.comp t r).hasDerivAt;have k:HasDerivAt (fun s=>(γ s).2.im) (deriv (fun s=>(γ s).2.im) t) t :=(imCLM.differentiableAt.comp t r).hasDerivAt;have i:HasDerivAt (fun s=>(γ s).2.im/(γ s).2.re)
   ((deriv (fun s=>(γ s).2.im) t*(γ t).2.re-(γ t).2.im*deriv (fun s=>(γ s).2.re) t) /
    (γ t).2.re^2) t:=k.div l hre.ne'
 have o:(deriv (fun s=>(γ s).2.im) t*(γ t).2.re-(γ t).2.im*deriv (fun s=>(γ s).2.re) t) /
   (γ t).2.re^2=deriv (fun s=>(γ s).2.im) t/(γ t).2.re:=by
  rw[him];field_simp[hre.ne'];ring
 rw[o] at i;have e:HasDerivAt arctan (1/(1+((γ t).2.im/(γ t).2.re)^2))
   ((γ t).2.im/(γ t).2.re):=Real.hasDerivAt_arctan _
 have j:=e.comp t i;have q:(fun s=>_b 0 (γ s).2)=fun s=>arctan ((γ s).2.im/(γ s).2.re):=by funext s;exact _b6 (γ s).2
 rw[q];simpa[Function.comp_def,him] using j
def _X (η u:ℝ):ℝ :=smoothTransition ((9/4*η^2-u^2)/(5/4*η^2))
lemma _dq (η:ℝ):ContDiff ℝ ∞ (_X η):=by
 unfold _X;exact smoothTransition.contDiff.comp (by fun_prop)
lemma _cw (η u:ℝ):_X η u∈Icc (0:ℝ) 1 :=
 _z _
lemma _e7 {η u:ℝ} (hη:0<η) (hu:|u|≤η):_X η u=1:=by
 apply smoothTransition.one_of_one_le
 have e:0<5/4*η^2:=by positivity
 rw[le_div_iff₀ e];have i:u^2≤η^2:=by nlinarith[abs_le.mp hu]
 linarith
lemma _dt {η u:ℝ} (hη:0<η) (hu:3/2*η≤|u|):_X η u=0:=by
 apply smoothTransition.zero_of_nonpos
 have e:0<5/4*η^2:=by positivity
 rw[div_nonpos_iff];right
 have i:9/4*η^2≤u^2:=by
  rcases le_or_gt 0 u with h | h
  ·rw[abs_of_nonneg h] at hu;nlinarith
  ·rw[abs_of_neg h] at hu;nlinarith
 exact⟨by linarith,e.le⟩
lemma _a3 {t₀ σ:ℝ} (_hσ0:0<σ) (hσ:σ<π / 2) (z:Circle) :
  z∈exp '' Ioo (t₀ - σ) (t₀+σ) ↔
   0<((z:ℂ)*Complex.exp (-(I*t₀))).re ∧
    |_b t₀ (z:ℂ)-t₀| < σ:=by
 constructor
 ·rintro⟨t,⟨s,u⟩,rfl⟩
  have j:(exp t:ℂ)*Complex.exp (-(I*t₀)) =
    Complex.exp (((t-t₀:ℝ):ℂ)*I):=by
   rw[Circle.coe_exp,← Complex.exp_add];congr 1;push_cast;ring
  have e:|t-t₀| < π / 2:=by rw[abs_lt];constructor <;> linarith
  have o:0<cos (t-t₀) :=cos_pos_of_mem_Ioo (abs_lt.mp e);have k:0<((exp t:ℂ)*Complex.exp (-(I*t₀))).re:=by
   rw[j,exp_ofReal_mul_I_re];exact o
  refine⟨k,?_⟩
  have i:((exp t:ℂ)*Complex.exp (-(I*t₀))).im /
    ((exp t:ℂ)*Complex.exp (-(I*t₀))).re=Real.tan (t-t₀):=by
   rw[j,exp_ofReal_mul_I_im,exp_ofReal_mul_I_re,Real.tan_eq_sin_div_cos]
  have l:_b t₀ (exp t:ℂ)=t:=by
   unfold _b;rw[i,Real.arctan_tan (abs_lt.mp e).1 (abs_lt.mp e).2];ring
  rw[l,abs_lt];exact⟨by linarith,by linarith⟩
 ·rintro⟨k,q⟩
  refine⟨_b t₀ (z:ℂ),⟨by linarith[(abs_lt.mp q).1],by linarith[(abs_lt.mp q).2]⟩,?_⟩
  apply Subtype.ext
  rw[Circle.coe_exp,mul_comm _ I,_Q k,phase];have r:(z:ℂ)≠0:=Circle.coe_ne_zero z;rw[if_neg r,Circle.norm_coe,Complex.ofReal_one,div_one]
lemma _c8 {t₀ σ:ℝ} (hσ0:0<σ) (hσ:σ<π / 2) :
  IsOpen (exp '' Ioo (t₀ - σ) (t₀+σ)):=by
 have j:exp '' Ioo (t₀ - σ) (t₀+σ) =
   {z:Circle | 0<((z:ℂ)*Complex.exp (-(I*t₀))).re ∧
    |_b t₀ (z:ℂ)-t₀| < σ}:=by
  ext z;exact _a3 hσ0 hσ z
 rw[j];have o:IsOpen {z:Circle | 0<((z:ℂ)*Complex.exp (-(I*t₀))).re} :=
  isOpen_lt continuous_const
   (Complex.continuous_re.comp ((continuous_subtype_val.mul continuous_const)))
 rw[isOpen_iff_mem_nhds];intro z ⟨i,k⟩;have e:ContinuousAt (fun w:Circle=>|_b t₀ (w:ℂ)-t₀|) z :=
  ((_x i).continuousAt.comp continuous_subtype_val.continuousAt).sub
   continuousAt_const |>.abs
 have l:{w:Circle | |_b t₀ (w:ℂ)-t₀| < σ}∈𝓝 z :=e.preimage_mem_nhds (Iio_mem_nhds k);exact Filter.inter_mem (o.mem_nhds i) l
lemma _e3 {K:Knot} (hK:IsSmoothKnot K):Continuous K:=by
 have l:Continuous (fun z:Circle=>(K z).val):=by
  rw[continuous_iff_continuousAt];intro z;set t₀:=Complex.arg (z:ℂ);have q:exp t₀=z:=exp_arg z;have j:exp '' Ioo (t₀ - 1) (t₀+1)∈𝓝 z :=
   (_c8 (t₀:=t₀) (σ:=1) (by norm_num) (by linarith[pi_gt_three])).mem_nhds
    ⟨t₀,⟨by linarith,by linarith⟩,q⟩
  have o:0<((z:ℂ)*Complex.exp (-(I*t₀))).re :=
   ((_a3 (t₀:=t₀) (σ:=1) (by norm_num) (by linarith[pi_gt_three]) z).mp
    ⟨t₀,⟨by linarith,by linarith⟩,q⟩).1
  have e:ContinuousAt (fun w:Circle=>_b t₀ (w:ℂ)) z :=(_x o).continuousAt.comp continuous_subtype_val.continuousAt;have i:ContinuousAt (fun w:Circle=>lift K (_b t₀ (w:ℂ))) z :=hK.2.1.continuous.continuousAt.comp e;refine i.congr ?_
  filter_upwards [j] with w r
  have hw':=(_a3 (t₀:=t₀) (σ:=1) (by norm_num) (by linarith[pi_gt_three]) w).mp r;have k:exp (_b t₀ (w:ℂ))=w:=by
   apply Subtype.ext
   rw[Circle.coe_exp,mul_comm _ I,_Q hw'.1,phase,if_neg (Circle.coe_ne_zero w),Circle.norm_coe,Complex.ofReal_one,div_one]
  simp[lift,k]
 exact l.subtype_mk _
structure _ad (K:Knot) (w:ℕ) where
 L:Knot
 isotopic:IsotopicIn axisComplement K L
 smooth:IsSmoothKnot L
 inAxis:∀ z:Circle,L z∈axisComplement
 η:ℝ
 hη_pos:0<η
 hη_lt:η<π / 4
 p:Fin w→ℂ
 hp_norm:∀ j,‖p j‖<1
 hp_re:∀ i j,i≠j→(p i).re≠(p j).re
 hp_nonpar:∀ i₁ j₁ i₂ j₂:Fin w,i₁<j₁ → i₂<j₂→(i₁,j₁)≠(i₂,j₂) →
  (p i₁ - p j₁).re*(p i₂ - p j₂).im≠(p i₁ - p j₁).im*(p i₂ - p j₂).re
 a:Fin w→ℝ
 b:Fin w→ℝ
 hab:∀ j,a j<b j
 hordered:∀ j:Fin w,∀ h:j.val+1<w,b j<a ⟨j.val+1,h⟩
 hwrap:∀ hw:0<w,b ⟨w-1,by omega⟩<a ⟨0,hw⟩+2*π
 hstrand_const:∀ j,∀ t∈Icc (a j) (b j),(lift L t).1=p j
 hstrand_re:∀ j,∀ t∈Icc (a j) (b j),0<(lift L t).2.re
 hstrand_deriv:∀ j,∀ t∈Icc (a j) (b j),deriv (fun u=>_b 0 (lift L u).2) t≠0
 hstrand_end:∀ j,
  (_b 0 (lift L (a j)).2=-η∧_b 0 (lift L (b j)).2=η) ∨
  (_b 0 (lift L (a j)).2=η∧_b 0 (lift L (b j)).2=-η)
 hstrand_range:∀ j,∀ t∈Ioo (a j) (b j),|_b 0 (lift L t).2| < η
 hout_arg:∀ z:Circle,z∉(⋃ j:Fin w,exp '' Icc (a j) (b j)) →
  η < |Complex.arg (L z).val.2|
structure _bb (K:Knot) (w:ℕ) where
 hw:2≤w
 L₀:Knot
 hiso0:IsotopicIn axisComplement K L₀
 hL₀:IsSmoothKnot L₀
 hax₀:∀ z:Circle,L₀ z∈axisComplement
 τ:Fin w→ℝ
 c:Fin w→ℂ
 p:Fin w→ℂ
 d₀:ℝ
 hd₀_pos:0<d₀
 hd₀_dist:∀ i j,i≠j→10*d₀≤‖c i-c j‖
 hd₀_margin:∀ j,10*d₀≤1-‖c j‖
 hp_ball:∀ j,‖p j-c j‖<d₀
 hp_norm:∀ j,‖p j‖<1
 hp_re:∀ i j,i≠j→(p i).re≠(p j).re
 hp_nonpar:∀ i₁ j₁ i₂ j₂:Fin w,i₁<j₁ → i₂<j₂→(i₁,j₁)≠(i₂,j₂) →
  (p i₁ - p j₁).re*(p i₂ - p j₂).im≠(p i₁ - p j₁).im*(p i₂ - p j₂).re
 σ:ℝ
 hσ_pos:0<σ
 hσ_pi:σ<π / 4
 hτ_sep:∀ j:Fin w,∀ h:j.val+1<w,τ j+σ<τ ⟨j.val+1,h⟩ - σ
 hτ_wrap:τ ⟨w-1,by omega⟩+σ<τ ⟨0,by omega⟩+2*π - σ
 hφ_zero:∀ j:Fin w,_b 0 (lift L₀ (τ j)).2=0
 hprop_σ:∀ j,∀ t∈Icc (τ j - σ) (τ j+σ),
  0<(lift L₀ t).2.re∧‖(lift L₀ t).1-c j‖<d₀ ∧
  deriv (fun u=>_b 0 (lift L₀ u).2) t≠0
 harcs_disj:∀ i j:Fin w,i≠j →
  Disjoint (exp '' Icc (τ i - σ) (τ i+σ)) (exp '' Icc (τ j - σ) (τ j+σ))
 hφ_contOn:∀ j,ContinuousOn (fun u=>_b 0 (lift L₀ u).2) (Icc (τ j - σ) (τ j+σ))
 hφ_mono:∀ j,
  StrictMonoOn (fun u=>_b 0 (lift L₀ u).2) (Icc (τ j - σ) (τ j+σ)) ∨
  StrictAntiOn (fun u=>_b 0 (lift L₀ u).2) (Icc (τ j - σ) (τ j+σ))
 m_out:ℝ
 hm_out_pos:0 < m_out
 hm_out_le:∀ z:Circle,z∉(⋃ j:Fin w,exp '' Ioo (τ j - σ) (τ j+σ)) →
  m_out≤‖phase (L₀ z).val.2-1‖
 η:ℝ
 hη_pos:0<η
 hη_lt:η<π / 4
 hη_out:2*η < m_out
 hη_end:∀ j,2*η < |_b 0 (lift L₀ (τ j - σ)).2| ∧
  2*η < |_b 0 (lift L₀ (τ j+σ)).2|
structure _co (K:Knot) (w:ℕ) where
 hw:2≤w
 L₀:Knot
 hiso0:IsotopicIn axisComplement K L₀
 hL₀:IsSmoothKnot L₀
 hax₀:∀ z:Circle,L₀ z∈axisComplement
 htrans0:∀ t:ℝ,L₀ (exp t)∈meridianInterior →
  deriv (fun s:ℝ ↦ (lift L₀ s).2.im) t≠0
 τ:Fin w→ℝ
 hτ_strict:StrictMono τ
 hτ_Ioc:∀ j:Fin w,τ j∈Ioc (-π) π
 hτ_mer:∀ j:Fin w,L₀ (exp (τ j))∈meridianInterior
 hmer_iff:∀ z:Circle,L₀ z∈meridianInterior↔∃ j:Fin w,z=exp (τ j)
 c:Fin w→ℂ
 hc_def:∀ j,c j=(lift L₀ (τ j)).1
 p:Fin w→ℂ
 d₀:ℝ
 hd₀_pos:0<d₀
 hd₀_dist:∀ i j,i≠j→10*d₀≤‖c i-c j‖
 hd₀_margin:∀ j,10*d₀≤1-‖c j‖
 hp_ball:∀ j,‖p j-c j‖<d₀
 hp_norm:∀ j,‖p j‖<1
 hp_re:∀ i j,i≠j→(p i).re≠(p j).re
 hp_nonpar:∀ i₁ j₁ i₂ j₂:Fin w,i₁<j₁ → i₂<j₂→(i₁,j₁)≠(i₂,j₂) →
  (p i₁ - p j₁).re*(p i₂ - p j₂).im≠(p i₁ - p j₁).im*(p i₂ - p j₂).re
lemma _L {α:Type*} {s:Finset α} (hs:s.Nonempty) (f:α→ℝ)
  (hpos:∀ x∈s,0<f x):∃ m:ℝ,0 < m∧∀ x∈s,m≤f x:=by
 obtain⟨x₀,i,e⟩:=s.exists_min_image f hs;exact⟨f x₀,hpos x₀ i,e⟩
lemma _cp {K:Knot} {w:ℕ} (hw:2≤w) (L₀:Knot) (hiso0:IsotopicIn axisComplement K L₀) (htrans0:∀ t:ℝ,L₀ (exp t)∈meridianInterior →deriv (fun s:ℝ ↦ (lift L₀ s).2.im) t≠0) (hfin0:(L₀ ⁻¹' meridianInterior).Finite) (hcard0:(L₀ ⁻¹' meridianInterior).ncard=w) :
  Nonempty (_co K w):=by
 have hw_pos:0<w:=by omega
 have hL₀:IsSmoothKnot L₀:=by
  have:=(hiso0.choose_spec.2.2.2 1 (by norm_num)).1
  rwa[hiso0.choose_spec.2.1] at this
 have hax₀:∀ z:Circle,L₀ z∈axisComplement:=by
  have:=(hiso0.choose_spec.2.2.2 1 (by norm_num)).2
  rwa[hiso0.choose_spec.2.1] at this
 have a9:∃ τ:Fin w→ℝ,StrictMono τ ∧(∀ j:Fin w,τ j∈Ioc (-π) π) ∧(∀ j:Fin w,L₀ (exp (τ j))∈meridianInterior) ∧
   (∀ z:Circle,L₀ z∈meridianInterior↔∃ j:Fin w,z=exp (τ j)):=by
  let S₀:Set Circle:=L₀ ⁻¹' meridianInterior;let S₀_fin:Finset Circle:=hfin0.toFinset;have h4:S₀_fin.card=w:=by
   have b8:S₀.ncard=hfin0.toFinset.card:=Set.ncard_eq_toFinset_card S₀ hfin0;dsimp only[S₀_fin];rw[← b8];exact hcard0
  let argSet:Finset ℝ:=S₀_fin.image (fun z:Circle=>Complex.arg (z:ℂ));have h7:InjOn (fun z:Circle=>Complex.arg (z:ℂ)) (S₀_fin:Set Circle):=by
   intro z₁ _ z₂ _ c0;have b4:=congrArg exp c0;rwa[exp_arg z₁,exp_arg z₂] at b4
  have e:argSet.card=w:=by rw[Finset.card_image_of_injOn h7,h4]
  refine⟨argSet.orderEmbOfFin e,(argSet.orderEmbOfFin e).strictMono,?_,?_,?_⟩
  ·intro j
   have v:argSet.orderEmbOfFin e j∈argSet :=Finset.orderEmbOfFin_mem argSet e j;obtain⟨z,_,hz⟩:=mem_image.mp v;rw[← hz];exact⟨neg_pi_lt_arg _,arg_le_pi _⟩
  ·intro j
   have v:argSet.orderEmbOfFin e j∈argSet :=Finset.orderEmbOfFin_mem argSet e j;obtain⟨z,hz,h0⟩:=mem_image.mp v;rw[← h0,exp_arg];exact hfin0.mem_toFinset.mp hz
  ·intro z
   constructor
   ·intro hz
    have b1:z∈S₀_fin:=hfin0.mem_toFinset.mpr hz;have h6:Complex.arg (z:ℂ)∈argSet:=mem_image.mpr ⟨z,b1,rfl⟩;have hr:Complex.arg (z:ℂ)∈Set.range (argSet.orderEmbOfFin e):=by rw[Finset.range_orderEmbOfFin];exact h6
    obtain⟨j,hj⟩:=hr;exact⟨j,by rw[hj,exp_arg]⟩
   ·rintro⟨j,rfl⟩
    have v:argSet.orderEmbOfFin e j∈argSet :=Finset.orderEmbOfFin_mem argSet e j;obtain⟨z',b1,h0⟩:=mem_image.mp v;rw[← h0,exp_arg];exact hfin0.mem_toFinset.mp b1
 obtain⟨τ,hτ_strict,hτ_Ioc,hτ_mer,hmer_iff⟩:=a9;let c:Fin w→ℂ:=fun j=>(lift L₀ (τ j)).1;have a4:Function.Injective c:=by
  intro i j a7;by_contra b9
  have l:(lift L₀ (τ i)).2.im=0∧0<(lift L₀ (τ i)).2.re:=hτ_mer i;have k:(lift L₀ (τ j)).2.im=0∧0<(lift L₀ (τ j)).2.re:=hτ_mer j;have u:‖(lift L₀ (τ i)).2‖^2=1-‖c i‖^2:=by have:=(L₀ (exp (τ i))).property;dsimp[c,lift] at *;linarith
  have a1:‖(lift L₀ (τ j)).2‖^2=1-‖c j‖^2:=by have:=(L₀ (exp (τ j))).property;dsimp[c,lift] at *;linarith
  have b0:‖(lift L₀ (τ i)).2‖=(lift L₀ (τ i)).2.re:=by
   have b7:‖(lift L₀ (τ i)).2‖^2=(lift L₀ (τ i)).2.re^2:=by rw[sq_norm,normSq_apply,l.1];ring
   nlinarith[norm_nonneg (lift L₀ (τ i)).2,l.2]
  have b2:‖(lift L₀ (τ j)).2‖=(lift L₀ (τ j)).2.re:=by
   have b7:‖(lift L₀ (τ j)).2‖^2=(lift L₀ (τ j)).2.re^2:=by rw[sq_norm,normSq_apply,k.1];ring
   nlinarith[norm_nonneg (lift L₀ (τ j)).2,k.2]
  have b6:(lift L₀ (τ i)).2=(lift L₀ (τ j)).2:=by
   apply Complex.ext
   ·rw[a7] at u
    nlinarith[l.2,k.2,b0,b2,u,a1]
   ·rw[l.1,k.1]
  have b3:L₀ (exp (τ i))=L₀ (exp (τ j)) :=Subtype.ext (Prod.ext a7 b6);have a0:=hL₀.1 b3;have a8:τ i=τ j:=by
   have h1:=Circle.arg_exp (hτ_Ioc i).1 (hτ_Ioc i).2;have h2:=Circle.arg_exp (hτ_Ioc j).1 (hτ_Ioc j).2;rw[← h1,← h2,a0]
  exact b9 (hτ_strict.injective a8)
 have a5:∀ j,‖c j‖<1:=fun j=>by
  have b5:0<‖(lift L₀ (τ j)).2‖:=norm_pos_iff.mpr (hax₀ (exp (τ j)));have c1:=(L₀ (exp (τ j))).property;dsimp[c,lift] at *
  nlinarith[norm_nonneg (L₀ (exp (τ j))).val.1,sq_pos_of_pos b5]
 have a6:∃ d₀:ℝ,0<d₀∧(∀ i j,i≠j→10*d₀≤‖c i-c j‖) ∧
   (∀ j,10*d₀≤1-‖c j‖):=by
  let h5:Finset (Fin w × Fin w):=Finset.univ.filter (fun q:Fin w × Fin w=>q.1≠q.2);have a2:h5.Nonempty:=by
   refine⟨(⟨0,by omega⟩,⟨1,by omega⟩),mem_filter.mpr ⟨mem_univ _,?_⟩⟩
   intro h;simp[Fin.ext_iff] at h
  obtain⟨minDist,a3,r⟩:=_L a2
   (fun q=>‖c q.1-c q.2‖) fun q hq =>
    norm_pos_iff.mpr (sub_ne_zero.mpr fun h=>(mem_filter.mp hq).2 (a4 h))
  have h8:(Finset.univ:Finset (Fin w)).Nonempty:=⟨⟨0,hw_pos⟩,mem_univ _⟩;obtain⟨minMargin,h9,o⟩:=_L h8 (fun j=>1-‖c j‖) fun j _=>by linarith[a5 j]
  refine⟨min (minDist/10) (minMargin/10),lt_min (by positivity) (by positivity),?_,?_⟩
  ·intro i j a7
   have h1:min (minDist/10) (minMargin/10) ≤ minDist/10:=min_le_left _ _;have h2:minDist≤‖c i-c j‖ :=r (i,j) (mem_filter.mpr ⟨mem_univ _,a7⟩);linarith
  ·intro j
   have h1:min (minDist/10) (minMargin/10) ≤ minMargin/10:=min_le_right _ _;have h2:minMargin≤1-‖c j‖:=o j (mem_univ j);linarith
 obtain⟨d₀,hd₀_pos,hd₀_dist,hd₀_margin⟩:=a6;obtain⟨p,hp_ball,hp_re,hp_nonpar⟩:=_bm c hd₀_pos;have hp_norm:∀ j,‖p j‖<1:=fun j=>by
  have h2:=hd₀_margin j;have h3:‖p j‖≤‖p j-c j‖+‖c j‖:=by
   calc ‖p j‖=‖(p j-c j)+c j‖:=by ring_nf
    _ ≤ ‖p j-c j‖+‖c j‖:=norm_add_le _ _
  linarith[hp_ball j]
 exact⟨{
  hw:=hw
  L₀:=L₀
  hiso0:=hiso0
  hL₀:=hL₀
  hax₀:=hax₀
  htrans0:=htrans0
  τ:=τ
  hτ_strict:=hτ_strict
  hτ_Ioc:=hτ_Ioc
  hτ_mer:=hτ_mer
  hmer_iff:=hmer_iff
  c:=c
  hc_def:=fun _=>rfl
  p:=p
  d₀:=d₀
  hd₀_pos:=hd₀_pos
  hd₀_dist:=hd₀_dist
  hd₀_margin:=hd₀_margin
  hp_ball:=hp_ball
  hp_norm:=hp_norm
  hp_re:=hp_re
  hp_nonpar:=hp_nonpar
 }⟩
lemma _be {K:Knot} {w:ℕ} (B:_co K w) :
  Nonempty (_bb K w):=by
 rcases B with ⟨hw,L₀,hiso0,hL₀,hax₀,htrans0,τ,hτ_strict,hτ_Ioc,hτ_mer,hmer_iff,c,hc_def,p,d₀,hd₀_pos,hd₀_dist,hd₀_margin,hp_ball,hp_norm,hp_re,hp_nonpar⟩
 have hw_pos:0<w:=by omega
 let φ:ℝ→ℝ:=fun t=>_b 0 (lift L₀ t).2;have k:∀ j:Fin w,deriv φ (τ j)≠0:=fun j=>by
  have hd:=_at (hL₀.2.1.differentiable (by decide) (τ j)) (hτ_mer j).1 (hτ_mer j).2;rw[hd.deriv];exact div_ne_zero (htrans0 (τ j) (hτ_mer j)) (hτ_mer j).2.ne'
 have hφ_zero:∀ j:Fin w,φ (τ j)=0:=fun j=>by
  simp[φ,lift,_b6,(hτ_mer j).1]
 have b7:∀ j:Fin w,∃ σj:ℝ,0<σj∧σj<π / 4 ∧
   (∀ t∈Icc (τ j - σj) (τ j+σj),0<(lift L₀ t).2.re ∧‖(lift L₀ t).1-c j‖<d₀ ∧deriv φ t≠0 ∧(0<deriv φ (τ j)→0<deriv φ t) ∧
    (deriv φ (τ j)<0 → deriv φ t<0)):=by
  intro j;have h9:0<(lift L₀ (τ j)).2.re:=(hτ_mer j).2;have a6:{t:ℝ | 0<(lift L₀ t).2.re}∈𝓝 (τ j) :=
   (isOpen_lt continuous_const (Complex.continuous_re.comp
    (continuous_snd.comp hL₀.2.1.continuous))).mem_nhds h9
  have h8:{t:ℝ | ‖(lift L₀ t).1-c j‖<d₀}∈𝓝 (τ j):=by
   have d9:Continuous (fun t=>‖(lift L₀ t).1-c j‖) :=((continuous_fst.comp hL₀.2.1.continuous).sub continuous_const).norm;exact (isOpen_lt d9 continuous_const).mem_nhds (by simp[hc_def,hd₀_pos])
  have c7:ContDiffAt ℝ ∞ φ (τ j):=by
   have s:0<((lift L₀ (τ j)).2*Complex.exp (-(I*((0:ℝ):ℂ)))).re:=(by simpa using h9);exact ContDiffAt.comp (g:=_b 0) (f:=fun t=>(lift L₀ t).2) (τ j)
    (_x (φ₀:=0) s) (contDiff_snd.comp hL₀.2.1).contDiffAt
  have e:ContinuousAt (deriv φ) (τ j):=by
   have hf:ContDiffAt ℝ 0 (fderiv ℝ φ) (τ j) :=
    c7.fderiv_right (m:=0) (by decide)
   exact hf.continuousAt.clm_apply continuousAt_const
  have v:{t:ℝ | deriv φ t≠0 ∧
    (0<deriv φ (τ j)→0<deriv φ t)∧(deriv φ (τ j)<0 → deriv φ t<0)}∈𝓝 (τ j):=by
   rcases lt_or_gt_of_ne (k j) with hneg | hpos
   ·filter_upwards [e.preimage_mem_nhds (Iio_mem_nhds hneg)] with t l
    exact⟨l.ne,fun h=>absurd h (not_lt.mpr hneg.le),fun _=>l⟩
   ·filter_upwards [e.preimage_mem_nhds (Ioi_mem_nhds hpos)] with t l
    exact⟨l.ne',fun _=>l,fun h=>absurd h (not_lt.mpr hpos.le)⟩
  have d5:{t:ℝ | 0<(lift L₀ t).2.re∧‖(lift L₀ t).1-c j‖<d₀ ∧
    deriv φ t≠0∧(0<deriv φ (τ j)→0<deriv φ t) ∧
    (deriv φ (τ j)<0 → deriv φ t<0)}∈𝓝 (τ j):=by
   filter_upwards [a6,h8,v] with t h1 h2 h3
   exact⟨h1,h2,h3⟩
  obtain⟨δ,d8,d0⟩:=Metric.mem_nhds_iff.mp d5;refine⟨min (δ / 2) (π / 8),lt_min (by positivity) (by positivity),lt_of_le_of_lt (min_le_right _ _) (by linarith[pi_pos]),?_⟩
  intro t l;apply d0
  rw[Metric.mem_ball,dist_eq];have b8:min (δ / 2) (π / 8)≤δ / 2:=min_le_left _ _;rw[abs_lt];constructor <;> linarith[l.1,l.2]
 choose σj hσj_pos hσj_lt hσj_prop using b7;let adjGaps:Finset ℝ :=
  (Finset.univ.filter (fun j:Fin w=>j.val+1<w)).image (fun j =>
   if h:j.val+1<w then τ ⟨j.val+1,h⟩ - τ j else 1) ∪
  {τ ⟨0,hw_pos⟩+2*π - τ ⟨w-1,by omega⟩}
 have b0:adjGaps.Nonempty:=⟨_,mem_union_right _ (mem_singleton_self _)⟩;have a4:∀ x∈adjGaps,0<x:=by
  intro x hx;rcases mem_union.mp hx with h1 | h2
  ·obtain⟨j,hj,rfl⟩:=mem_image.mp h1
   have c4:j.val+1<w:=(mem_filter.mp hj).2;rw[dif_pos c4];have:j<⟨j.val+1,c4⟩:=by simp[Fin.lt_def]
   linarith[hτ_strict this]
  ·rw[mem_singleton.mp h2]
   have h0:=(hτ_Ioc ⟨0,hw_pos⟩).1;have e2:=(hτ_Ioc ⟨w-1,by omega⟩).2;linarith
 obtain⟨minGap,c2,o⟩:=_L b0 id a4;have a1:(Finset.univ:Finset (Fin w)).Nonempty:=⟨⟨0,hw_pos⟩,mem_univ _⟩;obtain⟨minσj,h6,a0⟩:=_L a1 σj fun j _=>hσj_pos j;let σ:ℝ:=min minσj (min (minGap/4) (π / 8));have hσ_pos:0<σ:=lt_min h6 (lt_min (by positivity) (by positivity));have b1:∀ j,σ≤σj j:=fun j =>
  le_trans (min_le_left _ _) (a0 j (mem_univ j))
 have d7:4*σ ≤ minGap:=by
  have b8:σ ≤ minGap/4:=le_trans (min_le_right _ _) (min_le_left _ _);linarith
 have hσ_pi:σ<π / 4 :=lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _)) (by linarith[pi_pos]);have hτ_sep:∀ j:Fin w,∀ h:j.val+1<w,τ j+σ<τ ⟨j.val+1,h⟩ - σ:=by
  intro j h;have a8:τ ⟨j.val+1,h⟩ - τ j∈adjGaps:=by
   refine mem_union_left _ (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩,?_⟩)
   rw[dif_pos h]
  have b8:minGap≤τ ⟨j.val+1,h⟩ - τ j:=o _ a8;linarith
 have hτ_wrap:τ ⟨w-1,by omega⟩+σ<τ ⟨0,hw_pos⟩+2*π - σ:=by
  have a8:τ ⟨0,hw_pos⟩+2*π - τ ⟨w-1,by omega⟩∈adjGaps :=mem_union_right _ (mem_singleton_self _);have b8:minGap≤τ ⟨0,hw_pos⟩+2*π - τ ⟨w-1,by omega⟩:=o _ a8;linarith
 have hprop_σ:∀ j,∀ t∈Icc (τ j - σ) (τ j+σ),0<(lift L₀ t).2.re∧‖(lift L₀ t).1-c j‖<d₀∧deriv φ t≠0 ∧
   (0<deriv φ (τ j)→0<deriv φ t)∧(deriv φ (τ j)<0 → deriv φ t<0) :=
  fun j t l=>hσj_prop j t ⟨by linarith[l.1,b1 j],by linarith[l.2,b1 j]⟩
 have harcs_disj:∀ i j:Fin w,i≠j →
   Disjoint (exp '' Icc (τ i - σ) (τ i+σ)) (exp '' Icc (τ j - σ) (τ j+σ)):=by
  intro i j e1;rw[disjoint_left];rintro z ⟨ti,hti,rfl⟩ ⟨tj,htj,d1⟩
  have e4:0<2*π:=by positivity
  have b6:τ ⟨0,hw_pos⟩ - σ≤ti:=by
   have:τ ⟨0,hw_pos⟩≤τ i:=hτ_strict.monotone (Nat.zero_le _)
   linarith[hti.1]
  have b3:ti≤τ ⟨w-1,by omega⟩+σ:=by
   have:τ i≤τ ⟨w-1,by omega⟩:=hτ_strict.monotone (by simp[Fin.le_def];omega)
   linarith[hti.2]
  have c1:τ ⟨0,hw_pos⟩ - σ≤tj:=by
   have:τ ⟨0,hw_pos⟩≤τ j:=hτ_strict.monotone (Nat.zero_le _)
   linarith[htj.1]
  have c0:tj≤τ ⟨w-1,by omega⟩+σ:=by
   have:τ j≤τ ⟨w-1,by omega⟩:=hτ_strict.monotone (by simp[Fin.le_def];omega)
   linarith[htj.2]
  have c3:(τ ⟨w-1,by omega⟩+σ)-(τ ⟨0,hw_pos⟩ - σ)<2*π:=by linarith
  have c6:ti=tj :=exp_injOn_Icc c3 ⟨b6,b3⟩ ⟨c1,c0⟩ d1.symm;subst c6;rcases lt_or_gt_of_ne e1 with c4 | hgt
  ·have c9:τ i+σ<τ j - σ:=by
    have h1:i.val+1<w:=(by omega);have h2:=hτ_sep i h1;have h3:τ ⟨i.val+1,h1⟩≤τ j:=hτ_strict.monotone (by simp[Fin.le_def];omega)
    linarith
   linarith[hti.2,htj.1]
  ·have c9:τ j+σ<τ i - σ:=by
    have h1:j.val+1<w:=(by omega);have h2:=hτ_sep j h1;have h3:τ ⟨j.val+1,h1⟩≤τ i:=hτ_strict.monotone (by simp[Fin.le_def];omega)
    linarith
   linarith[htj.2,hti.1]
 have hφ_contOn:∀ j,ContinuousOn φ (Icc (τ j - σ) (τ j+σ)):=fun j t l=>by
  have c8:=(hprop_σ j t l).1;have s:0<((lift L₀ t).2*Complex.exp (-(I*((0:ℝ):ℂ)))).re:=by simpa using c8
  have hc:ContinuousAt φ t :=
   ContinuousAt.comp (g:=_b 0) (f:=fun u=>(lift L₀ u).2)
    (_x (φ₀:=0) s).continuousAt
    (continuous_snd.comp hL₀.2.1.continuous).continuousAt
  exact hc.continuousWithinAt
 have c5:∀ j,DifferentiableOn ℝ φ (Ioo (τ j - σ) (τ j+σ)):=fun j t l=>by
  have c8:=(hprop_σ j t ⟨l.1.le,l.2.le⟩).1;have s:0<((lift L₀ t).2*Complex.exp (-(I*((0:ℝ):ℂ)))).re:=by simpa using c8
  exact (ContDiffAt.comp (g:=_b 0) (f:=fun u=>(lift L₀ u).2) t
   (_x (φ₀:=0) s) (contDiff_snd.comp hL₀.2.1).contDiffAt).differentiableAt
   (by decide) |>.differentiableWithinAt
 have hφ_mono:∀ j,StrictMonoOn φ (Icc (τ j - σ) (τ j+σ))∨StrictAntiOn φ (Icc (τ j - σ) (τ j+σ)):=by
  intro j;rcases lt_or_gt_of_ne (k j) with hneg | hpos
  ·right
   exact strictAntiOn_of_deriv_neg (convex_Icc _ _) (hφ_contOn j) fun t l=>by
    rw[interior_Icc] at l;exact (hprop_σ j t ⟨l.1.le,l.2.le⟩).2.2.2.2 hneg
  ·left
   exact strictMonoOn_of_deriv_pos (convex_Icc _ _) (hφ_contOn j) fun t l=>by
    rw[interior_Icc] at l;exact (hprop_σ j t ⟨l.1.le,l.2.le⟩).2.2.2.1 hpos
 let K_out:Set Circle:=(⋃ j:Fin w,exp '' Ioo (τ j - σ) (τ j+σ))ᶜ;have r:IsClosed K_out :=(isOpen_iUnion fun j=>_c8 hσ_pos (by linarith)).isClosed_compl;have q:IsCompact K_out:=r.isCompact;have b5:∃ m_out:ℝ,0 < m_out∧∀ z∈K_out,m_out≤‖phase (L₀ z).val.2-1‖:=by
  by_cases a9 : K_out.Nonempty
  ·have a5:Continuous (fun z:Circle=>‖phase (L₀ z).val.2-1‖):=by
    have b4:=_e3 hL₀;have a3:Continuous (fun z:Circle=>(L₀ z).val.2) :=continuous_snd.comp (continuous_subtype_val.comp b4);have e0:Continuous (fun z:Circle=>phase (L₀ z).val.2):=by
     have d1:(fun z:Circle=>phase (L₀ z).val.2) =
       fun z=>(L₀ z).val.2/((‖(L₀ z).val.2‖:ℝ):ℂ):=by
      funext z
      have e3:(L₀ z).val.2≠0:=hax₀ z;simp[phase,e3]
     rw[d1];exact a3.div (Complex.continuous_ofReal.comp a3.norm) (fun z=>ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hax₀ z)))
    exact (e0.sub continuous_const).norm
   obtain⟨z_min,h4,a2⟩:=q.exists_isMinOn a9 a5.continuousOn;refine⟨‖phase (L₀ z_min).val.2-1‖,?_,fun z hz=>a2 hz⟩
   refine norm_pos_iff.mpr (sub_ne_zero.mpr ?_)
   intro d3;have d4:L₀ z_min∈meridianInterior:=(_bp (hax₀ z_min)).mp d3;obtain⟨j,rfl⟩:=(hmer_iff z_min).mp d4;apply h4
   exact mem_iUnion.mpr ⟨j,⟨τ j,⟨by linarith,by linarith⟩,rfl⟩⟩
  ·rw[Set.not_nonempty_iff_eq_empty] at a9
   exact⟨1,zero_lt_one,fun z hz=>by rw[a9] at hz;exact hz.elim⟩
 obtain⟨m_out,hm_out_pos,hm_out_le⟩:=b5;let h5:Finset ℝ :=Finset.univ.image (fun j:Fin w=>min |φ (τ j - σ)| |φ (τ j+σ)|);have b2:h5.Nonempty:=⟨_,mem_image.mpr ⟨⟨0,hw_pos⟩,mem_univ _,rfl⟩⟩;have a7:∀ x∈h5,0<x:=by
  intro x hx;obtain⟨j,-,rfl⟩:=mem_image.mp hx;have d2:φ (τ j - σ)≠0:=by
   rw[← hφ_zero j];rcases hφ_mono j with hm | ha
   ·exact (hm ⟨le_rfl,by linarith⟩ ⟨by linarith,by linarith⟩ (by linarith)).ne
   ·exact (ha ⟨le_rfl,by linarith⟩ ⟨by linarith,by linarith⟩ (by linarith)).ne'
  have d6:φ (τ j+σ)≠0:=by
   rw[← hφ_zero j];rcases hφ_mono j with hm | ha
   ·exact (hm ⟨by linarith,by linarith⟩ ⟨by linarith,le_rfl⟩ (by linarith)).ne'
   ·exact (ha ⟨by linarith,by linarith⟩ ⟨by linarith,le_rfl⟩ (by linarith)).ne
  exact lt_min (abs_pos.mpr d2) (abs_pos.mpr d6)
 obtain⟨minEnd,b9,h7⟩:=_L b2 id a7;let η:ℝ:=min (minEnd/4) (min (m_out/4) (π / 8));have hη_pos:0<η:=lt_min (by positivity) (lt_min (by positivity) (by positivity));have hη_lt:η<π / 4 :=lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _)) (by linarith[pi_pos]);have hη_out:2*η < m_out:=by
  have b8:η ≤ m_out/4:=le_trans (min_le_right _ _) (min_le_left _ _);linarith
 have hη_end:∀ j,2*η < |φ (τ j - σ)|∧2*η < |φ (τ j+σ)|:=fun j=>by
  have h1:η ≤ minEnd/4:=min_le_left _ _;have h2:minEnd ≤ min |φ (τ j - σ)| |φ (τ j+σ)| :=h7 _ (mem_image.mpr ⟨j,mem_univ _,rfl⟩);exact⟨by linarith[min_le_left |φ (τ j - σ)| |φ (τ j+σ)|],
   by linarith[min_le_right |φ (τ j - σ)| |φ (τ j+σ)|]⟩
 exact⟨{
  hw:=hw
  L₀:=L₀
  hiso0:=hiso0
  hL₀:=hL₀
  hax₀:=hax₀
  τ:=τ
  c:=c
  p:=p
  d₀:=d₀
  hd₀_pos:=hd₀_pos
  hd₀_dist:=hd₀_dist
  hd₀_margin:=hd₀_margin
  hp_ball:=hp_ball
  hp_norm:=hp_norm
  hp_re:=hp_re
  hp_nonpar:=hp_nonpar
  σ:=σ
  hσ_pos:=hσ_pos
  hσ_pi:=hσ_pi
  hτ_sep:=hτ_sep
  hτ_wrap:=hτ_wrap
  hφ_zero:=hφ_zero
  hprop_σ:=fun j t l =>
   ⟨(hprop_σ j t l).1,(hprop_σ j t l).2.1,(hprop_σ j t l).2.2.1⟩
  harcs_disj:=harcs_disj
  hφ_contOn:=hφ_contOn
  hφ_mono:=hφ_mono
  m_out:=m_out
  hm_out_pos:=hm_out_pos
  hm_out_le:=hm_out_le
  η:=η
  hη_pos:=hη_pos
  hη_lt:=hη_lt
  hη_out:=hη_out
  hη_end:=hη_end
 }⟩
lemma _bz {K:Knot} {w:ℕ} (D:_bb K w) :
  ∃ L₁:Knot,IsotopicIn axisComplement D.L₀ L₁ ∧(∀ z:Circle,L₁ z∈axisComplement) ∧(∀ z:Circle,Complex.arg (L₁ z).val.2=Complex.arg (D.L₀ z).val.2) ∧(∀ t:ℝ,0<(lift D.L₀ t).2.re→0<(lift L₁ t).2.re) ∧
   (∀ j:Fin w,∀ t∈Icc (D.τ j-D.σ) (D.τ j+D.σ),
    |_b 0 (lift D.L₀ t).2|≤D.η→(lift L₁ t).1=D.p j):=by
 classical
 rcases D with ⟨hw,L₀,hiso0,hL₀,hax₀,τ,c,p,d₀,hd₀_pos,hd₀_dist,hd₀_margin,hp_ball,hp_norm,hp_re,hp_nonpar,σ,hσ_pos,hσ_pi,hτ_sep,hτ_wrap,hφ_zero,hprop_σ,harcs_disj,hφ_contOn,hφ_mono,m_out,hm_out_pos,hm_out_le,η,hη_pos,hη_lt,hη_out,hη_end⟩
 have hw_pos:0<w:=by omega
 let φ:ℝ→ℝ:=fun u=>_b 0 (lift L₀ u).2;let K_out:Set Circle:=(⋃ j:Fin w,exp '' Ioo (τ j - σ) (τ j+σ))ᶜ;have l:∀(j:Fin w) (z:Circle) (s:ℝ),z∈exp '' Icc (τ j - σ) (τ j+σ) →
   let t:=smoothTransition s*_X η (Complex.arg (L₀ z).val.2);let w₁:=((1-t:ℝ):ℂ)*(L₀ z).val.1+((t:ℝ):ℂ)*p j;‖w₁ - c j‖<d₀∧‖w₁‖<1:=by
  intro j z s hz;obtain⟨u,hu,rfl⟩:=hz;have f6:‖(lift L₀ u).1-c j‖<d₀:=(hprop_σ j u hu).2.1;have i9:0 ≤ smoothTransition s*_X η (Complex.arg (L₀ (exp u)).val.2) :=mul_nonneg (smoothTransition.nonneg s) (_cw η _).1;have j4:smoothTransition s*_X η (Complex.arg (L₀ (exp u)).val.2)≤1:=by
   have h1:=_z s;have h2:=_cw η (Complex.arg (L₀ (exp u)).val.2);nlinarith[h1.1,h1.2,h2.1,h2.2]
  set t:=smoothTransition s*_X η (Complex.arg (L₀ (exp u)).val.2);set w₁:=((1-t:ℝ):ℂ)*(L₀ (exp u)).val.1+((t:ℝ):ℂ)*p j;have j5:w₁ - c j=((1-t:ℝ):ℂ)*((lift L₀ u).1-c j)+((t:ℝ):ℂ)*(p j-c j):=by dsimp[w₁,lift];push_cast;ring
  have l1:‖w₁ - c j‖<d₀:=by
   rw[j5];have f0:=norm_add_le (((1-t:ℝ):ℂ)*((lift L₀ u).1-c j)) (((t:ℝ):ℂ)*(p j-c j));simp only[norm_mul,norm_real,norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr j4),abs_of_nonneg i9] at f0
   by_cases g3 : t=0
   ·have h0:(1-t)*‖(lift L₀ u).1-c j‖+t*‖p j-c j‖=‖(lift L₀ u).1-c j‖:=by
     rw[g3];ring
    linarith
   ·have k7:0<t:=lt_of_le_of_ne i9 (Ne.symm g3)
    have k8:0≤1-t:=sub_nonneg.mpr j4;have a8:(1-t)*‖(lift L₀ u).1-c j‖≤(1-t)*d₀ :=mul_le_mul_of_nonneg_left f6.le k8;have l8:t*‖p j-c j‖<t*d₀:=mul_lt_mul_of_pos_left (hp_ball j) k7;linarith
  have a8:‖w₁‖<1:=by
   have f0:‖w₁‖≤‖w₁ - c j‖+‖c j‖:=by
    calc ‖w₁‖=‖(w₁ - c j)+c j‖:=by ring_nf
     _ ≤ ‖w₁ - c j‖+‖c j‖:=norm_add_le _ _
   linarith[hd₀_margin j]
  exact⟨l1,a8⟩
 let e:ℝ → Fin w→ℂ × ℂ→ℂ × ℂ:=fun s j z =>
  let t:=smoothTransition s*_X η (Complex.arg z.2);let w₁:=((1-t:ℝ):ℂ)*z.1+((t:ℝ):ℂ)*p j;(w₁,((sqrt (1-‖w₁‖^2)/‖z.2‖:ℝ):ℂ)*z.2)
 let H:ℝ → Knot:=fun s z =>
  if h:∃ j:Fin w,z∈exp '' Icc (τ j - σ) (τ j+σ) then
   let j:=Classical.choose h;have hj:z∈exp '' Icc (τ j - σ) (τ j+σ):=Classical.choose_spec h;⟨e s j (L₀ z).val,by
    have a8:=(l j z s hj).2;have b8:(L₀ z).val.2≠0:=hax₀ z;have a0:0<‖(L₀ z).val.2‖:=norm_pos_iff.mpr b8;have h1:0≤1-‖(e s j (L₀ z).val).1‖^2:=(by nlinarith[norm_nonneg (e s j (L₀ z).val).1]);simp only[e,norm_mul,norm_real,norm_eq_abs,abs_of_nonneg (div_nonneg (sqrt_nonneg _) a0.le)]
    rw[div_mul_cancel₀ _ a0.ne',sq_sqrt h1];ring⟩
  else L₀ z
 have v:∀(s:ℝ) (j:Fin w) (z:Circle),
   z∈exp '' Icc (τ j - σ) (τ j+σ)→(H s z).val=e s j (L₀ z).val:=by
  intro s j z hz;have h5:∃ k:Fin w,z∈exp '' Icc (τ k - σ) (τ k+σ):=⟨j,hz⟩;have j0:Classical.choose h5=j:=by
   by_contra c8
   exact disjoint_left.mp (harcs_disj _ _ c8) (Classical.choose_spec h5) hz
  dsimp only[H];rw[dif_pos h5];dsimp only[];rw[j0]
 have o:∀(s:ℝ) (z:Circle),
   (¬ ∃ j:Fin w,z∈exp '' Icc (τ j - σ) (τ j+σ)) → H s z=L₀ z:=by
  intro s z i8;dsimp only[H];rw[dif_neg i8]
 have i:∀(s:ℝ) (j:Fin w) (z:Circle),
   3/2*η≤|Complex.arg (L₀ z).val.2| → e s j (L₀ z).val=(L₀ z).val:=by
  intro s j z j8;have j6:_X η (Complex.arg (L₀ z).val.2)=0:=_dt hη_pos j8;have b8:(L₀ z).val.2≠0:=hax₀ z;have a0:0<‖(L₀ z).val.2‖:=norm_pos_iff.mpr b8;have i6:=(L₀ z).property;have d3:sqrt (1-‖(L₀ z).val.1‖^2)=‖(L₀ z).val.2‖:=by rw[show 1-‖(L₀ z).val.1‖^2=‖(L₀ z).val.2‖^2 by linarith,sqrt_sq a0.le]
  ext
  ·simp[e,j6]
  ·simp[e,j6,d3,div_self a0.ne']
 have h8:∀ s z,H s z∈axisComplement:=by
  intro s z;by_cases h5 : ∃ j:Fin w,z∈exp '' Icc (τ j - σ) (τ j+σ)
  ·obtain⟨j,hj⟩:=h5
   show (H s z).val.2≠0
   rw[v s j z hj];have a8:=(l j z s hj).2;have b8:(L₀ z).val.2≠0:=hax₀ z;have a0:0<‖(L₀ z).val.2‖:=norm_pos_iff.mpr b8;have d5:0<1-‖(e s j (L₀ z).val).1‖^2:=(by nlinarith[norm_nonneg (e s j (L₀ z).val).1]);simp only[e,ne_eq,mul_eq_zero,Complex.ofReal_eq_zero,b8,or_false]
   exact div_ne_zero (sqrt_pos.mpr d5).ne' a0.ne'
  ·rw[o s z h5];exact hax₀ z
 have b6:∀ s z,phase (H s z).val.2=phase (L₀ z).val.2:=by
  intro s z;by_cases h5 : ∃ j:Fin w,z∈exp '' Icc (τ j - σ) (τ j+σ)
  ·obtain⟨j,hj⟩:=h5
   have b4:(H s z).val.2≠0:=h8 s z;have b1:(L₀ z).val.2≠0:=hax₀ z;rw[phase,if_neg b4,phase,if_neg b1,v s j z hj];have a8:=(l j z s hj).2;have a0:0<‖(L₀ z).val.2‖:=norm_pos_iff.mpr b1;have d5:0<1-‖(e s j (L₀ z).val).1‖^2:=(by nlinarith[norm_nonneg (e s j (L₀ z).val).1]);have e7:0 < sqrt (1-‖(e s j (L₀ z).val).1‖^2):=sqrt_pos.mpr d5;set cf:ℝ:=sqrt (1-‖(e s j (L₀ z).val).1‖^2)/‖(L₀ z).val.2‖;have j1:0<cf:=div_pos e7 a0;change ((cf:ℂ)*(L₀ z).val.2)/((‖(cf:ℂ)*(L₀ z).val.2‖:ℝ):ℂ) =(L₀ z).val.2/((‖(L₀ z).val.2‖:ℝ):ℂ);rw[norm_mul,norm_real,norm_eq_abs,abs_of_pos j1,ofReal_mul];exact mul_div_mul_left _ _ (ofReal_ne_zero.mpr j1.ne')
  ·rw[o s z h5]
 have a6:∀ s z,Complex.arg (H s z).val.2=Complex.arg (L₀ z).val.2:=by
  intro s z;have h1:=b6 s z;have b4:(H s z).val.2≠0:=h8 s z;have b1:(L₀ z).val.2≠0:=hax₀ z;have g4:∀ w:ℂ,w≠0 → phase w=Complex.exp ((Complex.arg w:ℂ)*I):=by
   intro w hw;have i7:=norm_mul_exp_arg_mul_I w;have hn:(‖w‖:ℂ)≠0:=ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw);rw[phase,if_neg hw,div_eq_iff hn,mul_comm];exact i7.symm
  rw[g4 _ b4,g4 _ b1,exp_eq_exp_iff_exists_int] at h1;obtain⟨k,hk⟩:=h1;have i2:Complex.arg (H s z).val.2=Complex.arg (L₀ z).val.2+k*(2*π):=by
   have hc:(Complex.arg (H s z).val.2:ℂ)*I =
     ((Complex.arg (L₀ z).val.2+k*(2*π):ℝ):ℂ)*I:=by
    push_cast;linear_combination hk
   exact ofReal_injective (mul_right_cancel₀ I_ne_zero hc)
  have k4:=neg_pi_lt_arg (H s z).val.2;have k2:=arg_le_pi (H s z).val.2;have k5:=neg_pi_lt_arg (L₀ z).val.2;have k3:=arg_le_pi (L₀ z).val.2;have k6:k=0:=by
   have h1':(k:ℝ)*(2*π)<2*π:=(by linarith);have h2':-(2*π)<(k:ℝ)*(2*π):=(by linarith);have k9:(k:ℝ)<1:=(by nlinarith[pi_pos]);have l3:(-1:ℝ)<(k:ℝ):=(by nlinarith[pi_pos]);have l7:k<1:=(by exact_mod_cast k9);have l6:-1<k:=(by exact_mod_cast l3);omega
  simp[i2,k6]
 have a2:ContDiff ℝ ∞ (fun q:ℝ × ℝ=>lift (H q.1) q.2):=by
  rw[contDiff_iff_contDiffAt];rintro⟨s,t⟩
  by_cases h5 : ∃ j:Fin w,exp t∈exp '' Ioo (τ j - σ) (τ j+σ)
  ·obtain⟨j,hj⟩:=h5
   have e2:exp t∈exp '' Icc (τ j - σ) (τ j+σ):=by obtain⟨u,hu,h6⟩:=hj;exact⟨u,⟨hu.1.le,hu.2.le⟩,h6⟩
   have h7:0<(lift L₀ t).2.re:=by
    obtain⟨u,hu,h6⟩:=e2;have h3:lift L₀ t=lift L₀ u:=(by simp[lift,h6]);rw[h3];exact (hprop_σ j u hu).1
   have d6:IsOpen {q:ℝ × ℝ | exp q.2∈exp '' Ioo (τ j - σ) (τ j+σ)} :=(_c8 hσ_pos (by linarith)).preimage (exp.continuous.comp continuous_snd);have c5:ContDiffAt ℝ ∞ (fun q:ℝ × ℝ =>
     let j3:=smoothTransition q.1*_X η (_b 0 (lift L₀ q.2).2);let w₁:=((1-j3:ℝ):ℂ)*(lift L₀ q.2).1+((j3:ℝ):ℂ)*p j;(w₁,((sqrt (1-‖w₁‖^2)/‖(lift L₀ q.2).2‖:ℝ):ℂ)*(lift L₀ q.2).2)) (s,t):=by
    have l4:ContDiff ℝ ∞ (fun q:ℝ × ℝ=>(lift L₀ q.2).1) :=contDiff_fst.comp (hL₀.2.1.comp contDiff_snd);have i1:ContDiff ℝ ∞ (fun q:ℝ × ℝ=>(lift L₀ q.2).2) :=contDiff_snd.comp (hL₀.2.1.comp contDiff_snd);have c6:0<((lift L₀ t).2*Complex.exp (-(I*((0:ℝ):ℂ)))).re:=(by simpa using h7);have j7:ContDiffAt ℝ ∞ (fun q:ℝ × ℝ=>_b 0 (lift L₀ q.2).2) (s,t) :=
     ContDiffAt.comp (g:=_b 0) (f:=fun q:ℝ × ℝ=>(lift L₀ q.2).2) (s,t)
      (_x (φ₀:=0) c6) i1.contDiffAt
    have g2:ContDiffAt ℝ ∞ (fun q:ℝ × ℝ =>
      smoothTransition q.1*_X η (_b 0 (lift L₀ q.2).2)) (s,t) :=
     (smoothTransition.contDiff.comp contDiff_fst).contDiffAt.mul
      ((_dq η).contDiffAt.comp (s,t) j7)
    have g8:ContDiffAt ℝ ∞ (fun q:ℝ × ℝ =>
      ((1-smoothTransition q.1*_X η (_b 0 (lift L₀ q.2).2):ℝ):ℂ) *(lift L₀ q.2).1 +
      ((smoothTransition q.1*_X η (_b 0 (lift L₀ q.2).2):ℝ):ℂ)*p j) (s,t) :=
     ((ofRealCLM.contDiff.contDiffAt.comp (s,t) (contDiffAt_const.sub g2)).mul l4.contDiffAt).add
      ((ofRealCLM.contDiff.contDiffAt.comp (s,t) g2).mul contDiffAt_const)
    have g0:ContDiffAt ℝ ∞ (fun q:ℝ × ℝ =>
      ‖((1-smoothTransition q.1*_X η (_b 0 (lift L₀ q.2).2):ℝ):ℂ) *(lift L₀ q.2).1 +
      ((smoothTransition q.1*_X η (_b 0 (lift L₀ q.2).2):ℝ):ℂ)*p j‖^2) (s,t):=by
     have d4:=reCLM.contDiff.contDiffAt.comp (s,t) g8;have j9:=imCLM.contDiff.contDiffAt.comp (s,t) g8;have d3:=(d4.pow 2).add (j9.pow 2);refine d3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q=>?_)
     dsimp only[Function.comp_def,Complex.reCLM_apply,Complex.imCLM_apply];rw[sq_norm,normSq_apply];ring
    have d2:0<1-‖((1-smoothTransition s*_X η (_b 0 (lift L₀ t).2):ℝ):ℂ) *(lift L₀ t).1 +
     ((smoothTransition s*_X η (_b 0 (lift L₀ t).2):ℝ):ℂ)*p j‖^2:=by
     have h9:Complex.arg (L₀ (exp t)).val.2=_b 0 (L₀ (exp t)).val.2 :=
      _l h7
     have a8:=(l j (exp t) s e2).2;rw[h9] at a8;dsimp only[lift];nlinarith[norm_nonneg (((1-smoothTransition s*_X η (_b 0 (L₀ (exp t)).val.2):ℝ):ℂ) *(L₀ (exp t)).val.1 +((smoothTransition s*_X η (_b 0 (L₀ (exp t)).val.2):ℝ):ℂ)*p j)]
    have e7:ContDiffAt ℝ ∞ (fun q:ℝ × ℝ =>
      sqrt (1-‖((1-smoothTransition q.1*_X η (_b 0 (lift L₀ q.2).2):ℝ):ℂ) *(lift L₀ q.2).1 +
      ((smoothTransition q.1*_X η (_b 0 (lift L₀ q.2).2):ℝ):ℂ)*p j‖^2)) (s,t) :=
     (contDiffAt_sqrt d2.ne').comp (s,t) (contDiffAt_const.sub g0)
    have a0:ContDiffAt ℝ ∞ (fun q:ℝ × ℝ=>‖(lift L₀ q.2).2‖) (s,t) :=(_0 (hax₀ (exp t))).comp (s,t) i1.contDiffAt;have f4:=ofRealCLM.contDiff.contDiffAt.comp (s,t) (e7.div a0 (norm_ne_zero_iff.mpr (hax₀ (exp t))));exact g8.prodMk (f4.mul i1.contDiffAt)
   refine c5.congr_of_eventuallyEq ?_
   filter_upwards [d6.mem_nhds hj] with q hq
   have e1:exp q.2∈exp '' Icc (τ j - σ) (τ j+σ):=by obtain⟨u,hu,h6⟩:=hq;exact⟨u,⟨hu.1.le,hu.2.le⟩,h6⟩
   have e5:0<(lift L₀ q.2).2.re:=by
    obtain⟨u,hu,h6⟩:=e1;have h3:lift L₀ q.2=lift L₀ u:=(by simp[lift,h6]);rw[h3];exact (hprop_σ j u hu).1
   show (H q.1 (exp q.2)).val=_
   rw[v q.1 j (exp q.2) e1];dsimp only[e,lift] at e5 ⊢;rw[_l e5]
  ·
   have a1:exp t∈K_out:=by intro a7;exact h5 (mem_iUnion.mp a7)
   have f7:m_out≤‖phase (lift L₀ t).2-1‖:=hm_out_le (exp t) a1;have a4:Continuous (fun q:ℝ × ℝ=>‖phase (lift L₀ q.2).2-1‖):=by
    have a3:Continuous (fun q:ℝ × ℝ=>(lift L₀ q.2).2) :=continuous_snd.comp (hL₀.2.1.continuous.comp continuous_snd);have e0:Continuous (fun q:ℝ × ℝ=>phase (lift L₀ q.2).2):=by
     have h6:(fun q:ℝ × ℝ=>phase (lift L₀ q.2).2) =
       fun q=>(lift L₀ q.2).2/((‖(lift L₀ q.2).2‖:ℝ):ℂ):=by
      funext q
      have c8:(lift L₀ q.2).2≠0:=hax₀ (exp q.2);simp[phase,c8]
     rw[h6];exact a3.div (Complex.continuous_ofReal.comp a3.norm) (fun q=>ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hax₀ (exp q.2))))
    exact (e0.sub continuous_const).norm
   have a5:IsOpen {q:ℝ × ℝ | 3/2*η<‖phase (lift L₀ q.2).2-1‖} :=isOpen_lt continuous_const a4;have b3:3/2*η<‖phase (lift L₀ t).2-1‖:=(by linarith);refine (hL₀.2.1.comp contDiff_snd).contDiffAt.congr_of_eventuallyEq ?_
   filter_upwards [a5.mem_nhds b3] with q hq
   have b0:3/2*η≤|Complex.arg (L₀ (exp q.2)).val.2|:=by
    have l0:=_T (hax₀ (exp q.2));dsimp only[lift] at hq;linarith
   by_cases g5 : ∃ j:Fin w,exp q.2∈exp '' Icc (τ j - σ) (τ j+σ)
   ·obtain⟨j,hj⟩:=g5
    show (H q.1 (exp q.2)).val=(L₀ (exp q.2)).val
    rw[v q.1 j (exp q.2) hj,i q.1 j (exp q.2) b0]
   ·show (H q.1 (exp q.2)).val=(L₀ (exp q.2)).val
    rw[o q.1 (exp q.2) g5]
 have a9:∀ s t,0<(lift L₀ t).2.re→0<(lift (H s) t).2.re:=by
  intro s t h7;have e0:=b6 s (exp t);have b4:(H s (exp t)).val.2≠0:=h8 s (exp t);have b1:(L₀ (exp t)).val.2≠0:=hax₀ (exp t);have h1:(lift (H s) t).2.re/‖(lift (H s) t).2‖=(lift L₀ t).2.re/‖(lift L₀ t).2‖:=by
   have hc:=congrArg Complex.re e0;simpa[lift,phase,b4,b1,Complex.div_ofReal_re] using hc
  have l5:0<‖(lift (H s) t).2‖:=norm_pos_iff.mpr b4;have a0:0<‖(lift L₀ t).2‖:=norm_pos_iff.mpr b1;have b5:0<(lift L₀ t).2.re/‖(lift L₀ t).2‖:=div_pos h7 a0;rw[← h1] at b5;exact (div_pos_iff_of_pos_right l5).mp b5
 have f2:IsotopicIn axisComplement L₀ (H 1):=by
  refine⟨H,?_,rfl,a2,?_⟩
  ·funext z
   apply Subtype.ext
   by_cases h5 : ∃ j:Fin w,z∈exp '' Icc (τ j - σ) (τ j+σ)
   ·obtain⟨j,hj⟩:=h5
    rw[v 0 j z hj];have b8:(L₀ z).val.2≠0:=hax₀ z;have a0:0<‖(L₀ z).val.2‖:=norm_pos_iff.mpr b8;have i6:=(L₀ z).property;have d3:sqrt (1-‖(L₀ z).val.1‖^2)=‖(L₀ z).val.2‖:=(by rw[show 1-‖(L₀ z).val.1‖^2=‖(L₀ z).val.2‖^2 by linarith,sqrt_sq a0.le]);ext
    ·simp[e,smoothTransition.zero_of_nonpos le_rfl]
    ·simp[e,smoothTransition.zero_of_nonpos le_rfl,d3,div_self a0.ne']
   ·rw[o 0 z h5]
  ·
   intro s _;have h4:ContDiff ℝ ∞ (lift (H s)) :=a2.comp (contDiff_const.prodMk contDiff_id);refine⟨⟨?_,h4,?_⟩,h8 s⟩
   ·
    intro z₁ z₂ d0;have h9:Complex.arg (L₀ z₁).val.2=Complex.arg (L₀ z₂).val.2:=(by rw[← a6 s z₁,← a6 s z₂,d0]);by_cases h1 : ∃ j₁:Fin w,z₁∈exp '' Icc (τ j₁ - σ) (τ j₁+σ)
    ·obtain⟨j₁,f1⟩:=h1
     by_cases h2 : ∃ j₂:Fin w,z₂∈exp '' Icc (τ j₂ - σ) (τ j₂+σ)
     ·obtain⟨j₂,e4⟩:=h2
      have i4:j₁=j₂:=by
       by_contra c8
       have l9:=(l j₁ z₁ s f1).1;have m0:=(l j₂ z₂ s e4).1;have d7:(H s z₁).val.1=(H s z₂).val.1:=congrArg (fun x=>x.val.1) d0;rw[v s j₁ z₁ f1,v s j₂ z₂ e4] at d7;have f0:‖c j₁ - c j₂‖≤‖(e s j₁ (L₀ z₁).val).1-c j₁‖ +
         ‖(e s j₂ (L₀ z₂).val).1-c j₂‖:=by
        calc ‖c j₁ - c j₂‖
              = ‖(c j₁ - (e s j₁ (L₀ z₁).val).1)+((e s j₂ (L₀ z₂).val).1-c j₂)‖:=by
              rw[d7];ring_nf
         _ ≤ ‖c j₁ - (e s j₁ (L₀ z₁).val).1‖+‖(e s j₂ (L₀ z₂).val).1-c j₂‖ :=norm_add_le _ _
         _ = ‖(e s j₁ (L₀ z₁).val).1-c j₁‖+‖(e s j₂ (L₀ z₂).val).1-c j₂‖:=by rw[norm_sub_rev]
       have m1:=hd₀_dist j₁ j₂ c8;linarith
      subst i4;obtain⟨u₁,i3,rfl⟩:=f1;obtain⟨u₂,i5,rfl⟩:=e4;have d4:0<(lift L₀ u₁).2.re:=(hprop_σ j₁ u₁ i3).1;have k0:0<(lift L₀ u₂).2.re:=(hprop_σ j₁ u₂ i5).1;have e3:φ u₁=φ u₂:=by
       dsimp[φ];rw[← _l d4,← _l k0];exact h9
      have g7:u₁=u₂:=by
       rcases hφ_mono j₁ with hm | ha
       ·exact hm.injOn i3 i5 e3
       ·exact ha.injOn i3 i5 e3
      rw[g7]
     ·
      have f8:z₂∈K_out:=by
       intro a7;obtain⟨j,hj⟩:=mem_iUnion.mp a7;obtain⟨u,hu,h6⟩:=hj;exact h2 ⟨j,u,⟨hu.1.le,hu.2.le⟩,h6⟩
      have e6:3/2*η≤|Complex.arg (L₀ z₂).val.2|:=by
       have h1':=hm_out_le z₂ f8;have h2':=_T (hax₀ z₂);linarith
      have d8:3/2*η≤|Complex.arg (L₀ z₁).val.2|:=(by rwa[h9]);have hEq':L₀ z₁=L₀ z₂:=by
       apply Subtype.ext
       have b9:=congrArg Subtype.val d0;rw[v s j₁ z₁ f1,i s j₁ z₁ d8,o s z₂ h2] at b9;exact b9
      exact hL₀.1 hEq'
    ·by_cases h2 : ∃ j₂:Fin w,z₂∈exp '' Icc (τ j₂ - σ) (τ j₂+σ)
     ·obtain⟨j₂,e4⟩:=h2
      have f5:z₁∈K_out:=by
       intro a7;obtain⟨j,hj⟩:=mem_iUnion.mp a7;obtain⟨u,hu,h6⟩:=hj;exact h1 ⟨j,u,⟨hu.1.le,hu.2.le⟩,h6⟩
      have d8:3/2*η≤|Complex.arg (L₀ z₁).val.2|:=by
       have h1':=hm_out_le z₁ f5;have h2':=_T (hax₀ z₁);linarith
      have e6:3/2*η≤|Complex.arg (L₀ z₂).val.2|:=(by rwa[← h9]);have hEq':L₀ z₁=L₀ z₂:=by
       apply Subtype.ext
       have b9:=congrArg Subtype.val d0;rw[o s z₁ h1,v s j₂ z₂ e4,i s j₂ z₂ e6] at b9;exact b9
      exact hL₀.1 hEq'
     ·rw[o s z₁ h1,o s z₂ h2] at d0
      exact hL₀.1 d0
   ·
    intro t c3;by_cases h5 : ∃ j:Fin w,exp t∈exp '' Ioo (τ j - σ) (τ j+σ)
    ·obtain⟨j,u,hu,h6⟩:=h5
     have h7:0<(lift L₀ t).2.re:=by
      have h3:lift L₀ t=lift L₀ u:=(by simp[lift,h6]);rw[h3];exact (hprop_σ j u ⟨hu.1.le,hu.2.le⟩).1
     have c9:0<(lift (H s) t).2.re:=a9 s t h7;have c6:0<((lift (H s) t).2*Complex.exp (-(I*((0:ℝ):ℂ)))).re:=(by simpa using c9);have c2:DifferentiableAt ℝ (fun z:ℂ × ℂ=>_b 0 z.2) (lift (H s) t) :=
      (ContDiffAt.comp (g:=_b 0) (f:=Prod.snd) (lift (H s) t)
       (_x (φ₀:=0) c6) contDiffAt_snd).differentiableAt (by decide)
     have e8:DifferentiableAt ℝ (lift (H s)) t:=h4.differentiable (by decide) t;have c0:HasDerivAt (fun r=>_b 0 (lift (H s) r).2) 0 t:=by
      have h1:HasDerivAt (lift (H s)) 0 t:=by rw[← c3];exact e8.hasDerivAt
      simpa[Function.comp_def] using c2.hasFDerivAt.comp_hasDerivAt t h1
     have c7:{r:ℝ | 0<(lift L₀ r).2.re}∈𝓝 t :=
      (isOpen_lt continuous_const (Complex.continuous_re.comp
       (continuous_snd.comp hL₀.2.1.continuous))).mem_nhds h7
     have c1:{r:ℝ | 0<(lift (H s) r).2.re}∈𝓝 t :=
      (isOpen_lt continuous_const (Complex.continuous_re.comp
       (continuous_snd.comp h4.continuous))).mem_nhds c9
     have b7:(fun r=>_b 0 (lift (H s) r).2) =ᶠ[𝓝 t] φ:=by
      filter_upwards [c7,c1] with r hr1 hr2
      dsimp[φ];rw[← _l hr2,← _l hr1];exact a6 s (exp r)
     have b2:deriv φ t=0:=(c0.congr_of_eventuallyEq b7.symm).deriv;have d1:∀ r,φ (r+(t-u))=φ r:=by
      intro r;have g1:exp (r+(t-u))=exp r:=(by rw[Circle.exp_add,Circle.exp_sub,h6,div_self',mul_one]);simp[φ,lift,g1]
     have c4:deriv φ t=deriv φ u:=by
      have h1:HasDerivAt (fun r=>φ (r+(t-u))) (deriv φ t) u:=by
       have e9:DifferentiableAt ℝ φ t:=by
        have f3:0<((lift L₀ t).2*Complex.exp (-(I*((0:ℝ):ℂ)))).re:=(by simpa using h7);exact (ContDiffAt.comp (g:=_b 0) (f:=fun u=>(lift L₀ u).2) t
         (_x (φ₀:=0) f3)
         (contDiff_snd.comp hL₀.2.1).contDiffAt).differentiableAt (by decide)
       have i0:HasDerivAt φ (deriv φ t) (u+(t-u)):=(by simpa[add_sub_cancel] using e9.hasDerivAt);have g9:=i0.comp u ((hasDerivAt_id u).add_const (t-u));simpa[Function.comp_def] using g9
      have h2:(fun r=>φ (r+(t-u)))=φ:=funext d1;rw[h2] at h1;exact h1.deriv.symm
     rw[c4] at b2;exact (hprop_σ j u ⟨hu.1.le,hu.2.le⟩).2.2 b2
    ·
     have a1:exp t∈K_out:=by intro a7;exact h5 (mem_iUnion.mp a7)
     have f7:m_out≤‖phase (lift L₀ t).2-1‖:=hm_out_le (exp t) a1;have a4:Continuous (fun r:ℝ=>‖phase (lift L₀ r).2-1‖):=by
      have a3:Continuous (fun r:ℝ=>(lift L₀ r).2) :=continuous_snd.comp hL₀.2.1.continuous;have e0:Continuous (fun r:ℝ=>phase (lift L₀ r).2):=by
       have h6:(fun r:ℝ=>phase (lift L₀ r).2) =
         fun r=>(lift L₀ r).2/((‖(lift L₀ r).2‖:ℝ):ℂ):=by
        funext r
        have c8:(lift L₀ r).2≠0:=hax₀ (exp r);simp[phase,c8]
       rw[h6];exact a3.div (Complex.continuous_ofReal.comp a3.norm) (fun r=>ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hax₀ (exp r))))
      exact (e0.sub continuous_const).norm
     have a5:IsOpen {r:ℝ | 3/2*η<‖phase (lift L₀ r).2-1‖} :=isOpen_lt continuous_const a4;have b3:3/2*η<‖phase (lift L₀ t).2-1‖:=(by linarith);have b7:lift (H s) =ᶠ[𝓝 t] lift L₀:=by
      filter_upwards [a5.mem_nhds b3] with r hr
      have b0:3/2*η≤|Complex.arg (L₀ (exp r)).val.2|:=by
       have l0:=_T (hax₀ (exp r));dsimp only[lift] at hr;linarith
      by_cases g6 : ∃ j:Fin w,exp r∈exp '' Icc (τ j - σ) (τ j+σ)
      ·obtain⟨j,hj⟩:=g6
       show (H s (exp r)).val=(L₀ (exp r)).val
       rw[v s j (exp r) hj,i s j (exp r) b0]
      ·show (H s (exp r)).val=(L₀ (exp r)).val
       rw[o s (exp r) g6]
     have j2:deriv (lift (H s)) t=deriv (lift L₀) t:=b7.deriv_eq;rw[j2] at c3;exact hL₀.2.2 t c3
 refine⟨H 1,f2,h8 1,a6 1,a9 1,?_⟩
 intro j t ht harg_φ;have l2:0<(lift L₀ t).2.re:=(hprop_σ j t ht).1;have d9:|Complex.arg (L₀ (exp t)).val.2|≤η:=by
  show |Complex.arg (lift L₀ t).2|≤η
  rw[_l l2];exact harg_φ
 have f9:_X η (Complex.arg (L₀ (exp t)).val.2)=1 :=
  _e7 hη_pos d9
 have k1:smoothTransition 1=1:=smoothTransition.one_of_one_le le_rfl;show (H 1 (exp t)).val.1=p j
 rw[v 1 j (exp t) ⟨t,ht,rfl⟩];simp[e,f9,k1]
lemma _c2 {K:Knot} {w:ℕ} (D:_bb K w) :
  Nonempty (_ad K w):=by
 obtain⟨L₁,h8,a5,a1,h4,a2⟩:=_bz D;rcases D with ⟨hw,L₀,hiso0,hL₀,hax₀,τ,c,p,d₀,hd₀_pos,hd₀_dist,hd₀_margin,hp_ball,hp_norm,hp_re,hp_nonpar,σ,hσ_pos,hσ_pi,hτ_sep,hτ_wrap,hφ_zero,hprop_σ,harcs_disj,hφ_contOn,hφ_mono,m_out,hm_out_pos,hm_out_le,η,hη_pos,hη_lt,hη_out,hη_end⟩
 have hw_pos:0<w:=by omega
 let φ:ℝ→ℝ:=fun u=>_b 0 (lift L₀ u).2;have h5:∀ j:Fin w,φ (τ j)=0:=hφ_zero;let K_out:Set Circle:=(⋃ j:Fin w,exp '' Ioo (τ j - σ) (τ j+σ))ᶜ;have b6:∀ j:Fin w,∃ a b:ℝ,τ j - σ<a∧a<τ j∧τ j<b∧b<τ j+σ ∧((φ a=-η∧φ b=η)∨(φ a=η∧φ b=-η)) ∧(∀ t∈Icc a b,|φ t|≤η) ∧(∀ t∈Ioo a b,|φ t| < η) ∧
   (∀ t∈Icc (τ j - σ) (τ j+σ),t∉Icc a b→η < |φ t|):=by
  intro j;rcases hφ_mono j with hm | ha
  ·
   have b0:φ (τ j - σ) < -η:=by
    have a9:φ (τ j - σ)<0:=by rw[← h5 j];exact hm ⟨le_rfl,by linarith⟩ ⟨by linarith,by linarith⟩ (by linarith)
    have h6:=(hη_end j).1;rw[abs_of_neg a9] at h6;linarith
   have b2:η<φ (τ j+σ):=by
    have a7:0<φ (τ j+σ):=by rw[← h5 j];exact hm ⟨by linarith,by linarith⟩ ⟨by linarith,le_rfl⟩ (by linarith)
    have h6:=(hη_end j).2;rw[abs_of_pos a7] at h6;linarith
   have h9:ContinuousOn φ (Icc (τ j - σ) (τ j)) :=(hφ_contOn j).mono (Icc_subset_Icc le_rfl (by linarith));have h7:ContinuousOn φ (Icc (τ j) (τ j+σ)) :=(hφ_contOn j).mono (Icc_subset_Icc (by linarith) le_rfl);obtain⟨a,s,k⟩:=intermediate_value_Icc (by linarith) h9 (show -η∈Icc (φ (τ j - σ)) (φ (τ j)) by rw[h5 j];exact⟨b0.le,by linarith⟩)
   obtain⟨b,r,l⟩:=intermediate_value_Icc (by linarith) h7 (show η∈Icc (φ (τ j)) (φ (τ j+σ)) by rw[h5 j];exact⟨by linarith,b2.le⟩)
   have i:τ j - σ<a:=lt_of_le_of_ne s.1 (by intro h;rw[← h] at k;linarith)
   have h0:a<τ j:=lt_of_le_of_ne s.2 (by intro h;rw[h,h5 j] at k;linarith)
   have v:τ j<b:=lt_of_le_of_ne r.1 (by intro h;rw[← h,h5 j] at l;linarith)
   have e:b<τ j+σ:=lt_of_le_of_ne r.2 (by intro h;rw[h] at l;linarith)
   refine⟨a,b,i,h0,v,e,Or.inl ⟨k,l⟩,?_,?_,?_⟩
   ·intro t ht
    have h1:-η≤φ t:=by rw[← k];exact hm.monotoneOn ⟨i.le,by linarith⟩ ⟨by linarith[ht.1],by linarith[ht.2]⟩ ht.1
    have h2:φ t≤η:=by rw[← l];exact hm.monotoneOn ⟨by linarith[ht.1],by linarith[ht.2]⟩ ⟨by linarith,e.le⟩ ht.2
    exact abs_le.mpr ⟨h1,h2⟩
   ·intro t ht
    have h1:-η<φ t:=by rw[← k];exact hm ⟨i.le,by linarith⟩ ⟨by linarith[ht.1],by linarith[ht.2]⟩ ht.1
    have h2:φ t<η:=by rw[← l];exact hm ⟨by linarith[ht.1],by linarith[ht.2]⟩ ⟨by linarith,e.le⟩ ht.2
    exact abs_lt.mpr ⟨h1,h2⟩
   ·intro t ht hnot
    have a0:t<a∨b<t:=by
     by_contra h
     push Not at h
     exact hnot ⟨h.1,h.2⟩
    rcases a0 with hlt | hgt
    ·have h1:φ t < -η:=by
      rw[← k];exact hm ht ⟨i.le,by linarith⟩ hlt
     rw[abs_of_neg (by linarith)];linarith
    ·have h2:η<φ t:=by
      rw[← l];exact hm ⟨by linarith,e.le⟩ ht hgt
     rw[abs_of_pos (by linarith)];linarith
  ·
   have b3:η<φ (τ j - σ):=by
    have a7:0<φ (τ j - σ):=by rw[← h5 j];exact ha ⟨le_rfl,by linarith⟩ ⟨by linarith,by linarith⟩ (by linarith)
    have h6:=(hη_end j).1;rw[abs_of_pos a7] at h6;linarith
   have b7:φ (τ j+σ) < -η:=by
    have a9:φ (τ j+σ)<0:=by rw[← h5 j];exact ha ⟨by linarith,by linarith⟩ ⟨by linarith,le_rfl⟩ (by linarith)
    have h6:=(hη_end j).2;rw[abs_of_neg a9] at h6;linarith
   have h9:ContinuousOn φ (Icc (τ j - σ) (τ j)) :=(hφ_contOn j).mono (Icc_subset_Icc le_rfl (by linarith));have h7:ContinuousOn φ (Icc (τ j) (τ j+σ)) :=(hφ_contOn j).mono (Icc_subset_Icc (by linarith) le_rfl);obtain⟨a,s,k⟩:=intermediate_value_Icc' (by linarith) h9 (show η∈Icc (φ (τ j)) (φ (τ j - σ)) by rw[h5 j];exact⟨by linarith,b3.le⟩)
   obtain⟨b,r,l⟩:=intermediate_value_Icc' (by linarith) h7 (show -η∈Icc (φ (τ j+σ)) (φ (τ j)) by rw[h5 j];exact⟨b7.le,by linarith⟩)
   have i:τ j - σ<a:=lt_of_le_of_ne s.1 (by intro h;rw[← h] at k;linarith)
   have h0:a<τ j:=lt_of_le_of_ne s.2 (by intro h;rw[h,h5 j] at k;linarith)
   have v:τ j<b:=lt_of_le_of_ne r.1 (by intro h;rw[← h,h5 j] at l;linarith)
   have e:b<τ j+σ:=lt_of_le_of_ne r.2 (by intro h;rw[h] at l;linarith)
   refine⟨a,b,i,h0,v,e,Or.inr ⟨k,l⟩,?_,?_,?_⟩
   ·intro t ht
    have h1:φ t≤η:=by rw[← k];exact ha.antitoneOn ⟨i.le,by linarith⟩ ⟨by linarith[ht.1],by linarith[ht.2]⟩ ht.1
    have h2:-η≤φ t:=by rw[← l];exact ha.antitoneOn ⟨by linarith[ht.1],by linarith[ht.2]⟩ ⟨by linarith,e.le⟩ ht.2
    exact abs_le.mpr ⟨h2,h1⟩
   ·intro t ht
    have h1:φ t<η:=by rw[← k];exact ha ⟨i.le,by linarith⟩ ⟨by linarith[ht.1],by linarith[ht.2]⟩ ht.1
    have h2:-η<φ t:=by rw[← l];exact ha ⟨by linarith[ht.1],by linarith[ht.2]⟩ ⟨by linarith,e.le⟩ ht.2
    exact abs_lt.mpr ⟨h2,h1⟩
   ·intro t ht hnot
    have a0:t<a∨b<t:=by
     by_contra h
     push Not at h
     exact hnot ⟨h.1,h.2⟩
    rcases a0 with hlt | hgt
    ·have h1:η<φ t:=by
      rw[← k];exact ha ht ⟨i.le,by linarith⟩ hlt
     rw[abs_of_pos (by linarith)];linarith
    ·have h2:φ t < -η:=by
      rw[← l];exact ha ⟨by linarith,e.le⟩ ht hgt
     rw[abs_of_neg (by linarith)];linarith
 choose a b i h0 v e hab_end hab_le hab_lt hab_out using b6;have b4:IsSmoothKnot L₁:=by
  have:=(h8.choose_spec.2.2.2 1 (by norm_num)).1
  rwa[h8.choose_spec.2.1] at this
 have o:∀ t,0<(lift L₀ t).2.re→_b 0 (lift L₁ t).2=φ t:=fun t a4=>by
  have c2:0<(lift L₁ t).2.re:=h4 t a4;dsimp[φ];rw[← _l c2,← _l a4];exact a1 (exp t)
 refine⟨{
  L:=L₁
  isotopic:=_av hiso0 h8
  smooth:=b4
  inAxis:=a5
  η:=η
  hη_pos:=hη_pos
  hη_lt:=hη_lt
  p:=p
  hp_norm:=hp_norm
  hp_re:=hp_re
  hp_nonpar:=hp_nonpar
  a:=a
  b:=b
  hab:=fun j=>lt_trans (h0 j) (v j)
  hordered:=fun j h=>by
   have h1:=e j;have h2:=i ⟨j.val+1,h⟩;have h3:=hτ_sep j h;linarith
  hwrap:=fun _=>by
   have h1:=e ⟨w-1,by omega⟩;have h2:=i ⟨0,hw_pos⟩;have h3:=hτ_wrap;linarith
  hstrand_const:=fun j t ht=>by
   have q:t∈Icc (τ j - σ) (τ j+σ) :=⟨by linarith[ht.1,i j],by linarith[ht.2,e j]⟩;exact a2 j t q (hab_le j t ht)
  hstrand_re:=fun j t ht=>by
   have q:t∈Icc (τ j - σ) (τ j+σ) :=⟨by linarith[ht.1,i j],by linarith[ht.2,e j]⟩;exact h4 t (hprop_σ j t q).1
  hstrand_deriv:=fun j t ht=>by
   have q:t∈Icc (τ j - σ) (τ j+σ) :=⟨by linarith[ht.1,i j],by linarith[ht.2,e j]⟩;have a4:0<(lift L₀ t).2.re:=(hprop_σ j t q).1;have b5:(fun u=>_b 0 (lift L₁ u).2) =ᶠ[𝓝 t] φ:=by
    have c0:{u:ℝ | 0<(lift L₀ u).2.re}∈𝓝 t :=
     (isOpen_lt continuous_const (Complex.continuous_re.comp
      (continuous_snd.comp hL₀.2.1.continuous))).mem_nhds a4
    filter_upwards [c0] with u hu
    exact o u hu
   rw[b5.deriv_eq];exact (hprop_σ j t q).2.2
  hstrand_end:=fun j=>by
   have b8:0<(lift L₀ (a j)).2.re :=(hprop_σ j (a j) ⟨(i j).le,by linarith[h0 j]⟩).1;have b9:0<(lift L₀ (b j)).2.re :=(hprop_σ j (b j) ⟨by linarith[v j],(e j).le⟩).1;rw[o (a j) b8,o (b j) b9];exact hab_end j
  hstrand_range:=fun j t ht=>by
   have q:t∈Icc (τ j - σ) (τ j+σ) :=⟨by linarith[ht.1,i j],by linarith[ht.2,e j]⟩;rw[o t (hprop_σ j t q).1];exact hab_lt j t ht
  hout_arg:=fun z hz=>by
   rw[a1 z];by_cases c1 : ∃ j:Fin w,z∈exp '' Ioo (τ j - σ) (τ j+σ)
   ·obtain⟨j,u,hu,rfl⟩:=c1
    have a6:u∈Icc (τ j - σ) (τ j+σ):=⟨hu.1.le,hu.2.le⟩;have b1:u∉Icc (a j) (b j):=by
     intro a8;exact hz (mem_iUnion.mpr ⟨j,⟨u,a8,rfl⟩⟩)
    have a4:0<(lift L₀ u).2.re:=(hprop_σ j u a6).1;show η < |Complex.arg (lift L₀ u).2|
    rw[_l a4];exact hab_out j u a6 b1
   ·have a3:z∈K_out:=by
     intro a8;exact c1 (mem_iUnion.mp a8)
    have h1:=hm_out_le z a3;have h2:=_T (hax₀ z);linarith
 }⟩
lemma _cj {K:Knot} (_hK:IsSmoothKnot K) (_hax:∀ z:Circle,K z∈axisComplement) (hw:2≤wrappingNumber K) :
  Nonempty (_ad K (wrappingNumber K)):=by
 obtain⟨l,k,e,j,i⟩:=_bv hw;obtain⟨B⟩:=_cp hw l k e j i;obtain⟨D⟩:=_be B;exact _c2 D
noncomputable def _d (z:ℂ):ℝ :=π - 2*arctan (z.im/(‖z‖ - z.re))
lemma _b1 {z:ℂ} (hz:z≠0) (hnot:¬(z.im=0∧0<z.re)) :
  0<‖z‖ - z.re:=by
 have i:z.re≤‖z‖:=re_le_norm z;refine lt_of_le_of_ne (sub_nonneg.mpr i) ?_
 intro h0;have l:‖z‖=z.re:=by linarith
 have j:0<‖z‖:=norm_pos_iff.mpr hz;have k:z.re^2+z.im^2=‖z‖^2:=by rw[sq_norm,normSq_apply];ring
 have e:z.im=0:=by nlinarith
 exact hnot ⟨e,by linarith⟩
lemma _a7 (z:ℂ):_d z∈Ioo 0 (2*π):=by
 unfold _d;have h1:=neg_pi_div_two_lt_arctan (z.im/(‖z‖ - z.re));have h2:=arctan_lt_pi_div_two (z.im/(‖z‖ - z.re));exact⟨by linarith,by linarith⟩
lemma _a8 {z:ℂ} (hz:z≠0) (hnot:¬(z.im=0∧0<z.re)) :
  ContDiffAt ℝ ∞ _d z:=by
 unfold _d;have e:0<‖z‖ - z.re:=_b1 hz hnot;have j:ContDiffAt ℝ ∞ (fun w:ℂ=>w.im) z:=imCLM.contDiff.contDiffAt;have i:ContDiffAt ℝ ∞ (fun w:ℂ=>‖w‖ - w.re) z :=(_0 hz).sub reCLM.contDiff.contDiffAt;have k:ContDiffAt ℝ ∞ (fun w:ℂ=>w.im/(‖w‖ - w.re)) z:=j.div i e.ne';exact contDiffAt_const.sub (contDiffAt_const.mul (contDiff_arctan.contDiffAt.comp z k))
lemma _Z {z:ℂ} (hz:z≠0) (hnot:¬(z.im=0∧0<z.re)) :
  Complex.exp (I*(_d z:ℂ))=phase z:=by
 have e:0<‖z‖ - z.re:=_b1 hz hnot;have q:0<‖z‖:=norm_pos_iff.mpr hz;set d:ℝ:=‖z‖ - z.re;set u:ℝ:=z.im/d;set α:ℝ:=arctan u;have h2:z.re^2+z.im^2=‖z‖^2:=by rw[sq_norm,normSq_apply];ring
 have v:z.im^2=(‖z‖+z.re)*d:=by dsimp[d];nlinarith
 have s:1+u^2=2*‖z‖ / d:=by
  dsimp[u];field_simp[e.ne']
  dsimp[d];nlinarith
 have h0:u^2-1=2*z.re/d:=by
  dsimp[u];field_simp[e.ne']
  dsimp[d];nlinarith
 have o:cos α=1/sqrt (1+u^2):=cos_arctan u;have r:sin α=u/sqrt (1+u^2):=sin_arctan u;have i:0<1+u^2:=by positivity
 have k:cos (_d z)=z.re/‖z‖:=by
  have w:_d z=π - 2*α:=rfl;rw[w,Real.cos_pi_sub,Real.cos_two_mul',o,r];have l:-((1/sqrt (1+u^2))^2-(u/sqrt (1+u^2))^2) =
    (u^2-1)/(sqrt (1+u^2)^2):=by ring
  rw[l,sq_sqrt i.le,h0,s];field_simp[e.ne',q.ne']
 have j:sin (_d z)=z.im/‖z‖:=by
  have w:_d z=π - 2*α:=rfl;rw[w,Real.sin_pi_sub,sin_two_mul,r,o];have l:2*(u/sqrt (1+u^2))*(1/sqrt (1+u^2)) =
    (2*u)/(sqrt (1+u^2)^2):=by ring
  rw[l,sq_sqrt i.le,s];dsimp[u];field_simp[e.ne',q.ne']
 rw[mul_comm I,phase,if_neg hz];apply Complex.ext
 ·rw[exp_ofReal_mul_I_re,Complex.div_ofReal_re,k]
 ·rw[exp_ofReal_mul_I_im,Complex.div_ofReal_im,j]
lemma _D {z:ℂ} (hz:z≠0) (hpos:0<Complex.arg z) :
  _d z=Complex.arg z:=by
 have j:¬(z.im=0∧0<z.re):=by
  rintro⟨u,q⟩
  have h0:Complex.arg z=0:=arg_eq_zero_iff.mpr ⟨q.le,u⟩;linarith
 have w:=_Z hz j;have h2:Complex.exp (I*(Complex.arg z:ℂ))=phase z:=by
  rw[mul_comm,phase,if_neg hz,eq_div_iff (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)),mul_comm];exact norm_mul_exp_arg_mul_I z
 rw[← h2,exp_eq_exp_iff_exists_int] at w;obtain⟨k,hk⟩:=w;have i:_d z=Complex.arg z+k*(2*π):=by
  have hc:(_d z:ℂ)*I=((Complex.arg z+k*(2*π):ℝ):ℂ)*I:=by push_cast;linear_combination hk
  exact ofReal_injective (mul_right_cancel₀ I_ne_zero hc)
 have e:=_a7 z;have l:=arg_le_pi z;have o:k=0:=by
  have h1':(k:ℝ)*(2*π)<2*π:=by linarith[e.1,e.2]
  have h2':-(2*π)<(k:ℝ)*(2*π):=by linarith[e.1,e.2]
  have r:(k:ℝ)<1:=by nlinarith[pi_pos]
  have s:(-1:ℝ)<(k:ℝ):=by nlinarith[pi_pos]
  have h3:k<1:=by exact_mod_cast r
  have v:-1<k:=by exact_mod_cast s
  omega
 simp[i,o]
lemma _y {z:ℂ} (hz:z≠0) (hneg:Complex.arg z<0) :
  _d z=Complex.arg z+2*π:=by
 have j:¬(z.im=0∧0<z.re):=by
  rintro⟨u,r⟩
  have h0:Complex.arg z=0:=arg_eq_zero_iff.mpr ⟨r.le,u⟩;linarith
 have w:=_Z hz j;have h2:Complex.exp (I*(Complex.arg z:ℂ))=phase z:=by
  rw[mul_comm,phase,if_neg hz,eq_div_iff (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)),mul_comm];exact norm_mul_exp_arg_mul_I z
 rw[← h2,exp_eq_exp_iff_exists_int] at w;obtain⟨k,hk⟩:=w;have i:_d z=Complex.arg z+k*(2*π):=by
  have hc:(_d z:ℂ)*I=((Complex.arg z+k*(2*π):ℝ):ℂ)*I:=by push_cast;linear_combination hk
  exact ofReal_injective (mul_right_cancel₀ I_ne_zero hc)
 have e:=_a7 z;have l:=neg_pi_lt_arg z;have s:k=1:=by
  have h1':(k:ℝ)*(2*π)<2*(2*π):=by linarith[e.1,e.2]
  have h2':0<(k:ℝ)*(2*π):=by linarith[e.1,e.2]
  have q:(k:ℝ)<2:=by nlinarith[pi_pos]
  have o:(0:ℝ)<(k:ℝ):=by nlinarith[pi_pos]
  have h3:k<2:=by exact_mod_cast q
  have v:0<k:=by exact_mod_cast o
  omega
 simp[i,s]
lemma _3 {z:ℂ} {η:ℝ} (hz:z≠0) (hη:0<η)
  (harg:η≤|Complex.arg z|):_d z∈Icc η (2*π - η):=by
 rcases lt_or_gt_of_ne (show Complex.arg z≠0 by
   intro k;rw[k,abs_zero] at harg;linarith) with i | e
 ·rw[_y hz i]
  rw[abs_of_neg i] at harg;have l:=neg_pi_lt_arg z;have j:=arg_le_pi z;exact⟨by linarith[pi_pos],by linarith⟩
 ·rw[_D hz e]
  rw[abs_of_pos e] at harg;have j:=arg_le_pi z;exact⟨harg,by linarith[pi_pos]⟩
lemma _br {r θ:ℝ} (hr:0<r) (hθ:θ∈Ioo 0 (2*π)) :
  _d ((r:ℂ)*Complex.exp (I*(θ:ℂ)))=θ:=by
 set z:ℂ:=(r:ℂ)*Complex.exp (I*(θ:ℂ));have hz:z≠0:=mul_ne_zero (ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _);have o:‖z‖=r:=by rw[norm_mul,norm_real,norm_eq_abs,abs_of_pos hr,mul_comm I,norm_exp_ofReal_mul_I,mul_one]
 have u:phase z=Complex.exp (I*(θ:ℂ)):=by
  rw[phase,if_neg hz,o];dsimp[z];exact mul_div_cancel_left₀ _ (ofReal_ne_zero.mpr hr.ne')
 have v:¬(z.im=0∧0<z.re):=by
  rintro⟨h0,h1⟩
  have e:phase z=1:=(_bp hz).mpr ⟨h0,h1⟩;rw[u,Complex.exp_eq_one_iff] at e;obtain⟨k,hk⟩:=e;have h5:θ=k*(2*π):=by
   have hc:(θ:ℂ)*I=((k*(2*π):ℝ):ℂ)*I:=by push_cast;linear_combination hk
   exact ofReal_injective (mul_right_cancel₀ I_ne_zero hc)
  have j:(0:ℝ)<(k:ℝ):=by nlinarith[hθ.1,pi_pos]
  have l:(k:ℝ)<1:=by nlinarith[hθ.2,pi_pos]
  have h4:0<k:=by exact_mod_cast j
  have w:k<1:=by exact_mod_cast l
  omega
 have i:=_Z hz v;rw[u,exp_eq_exp_iff_exists_int] at i;obtain⟨k,hk⟩:=i;have q:_d z=θ+k*(2*π):=by
  have hc:(_d z:ℂ)*I=((θ+k*(2*π):ℝ):ℂ)*I:=by push_cast;linear_combination hk
  exact ofReal_injective (mul_right_cancel₀ I_ne_zero hc)
 have s:=_a7 z;have j:k=0:=by
  have h1':(k:ℝ)*(2*π)<2*π:=by linarith[s.2,hθ.1]
  have h2':-(2*π)<(k:ℝ)*(2*π):=by linarith[s.1,hθ.2]
  have l:(k:ℝ)<1:=by nlinarith[pi_pos]
  have h2:(-1:ℝ)<(k:ℝ):=by nlinarith[pi_pos]
  have w:k<1:=by exact_mod_cast l
  have h3:-1<k:=by exact_mod_cast h2
  omega
 simp[q,j]
noncomputable def _H (w:ℂ) (θ:ℝ):ℂ × ℂ :=(w,((sqrt (1-‖w‖^2):ℝ):ℂ)*Complex.exp (I*(θ:ℂ)))
lemma _e6 {w:ℂ} (hw:‖w‖<1) (θ:ℝ) :
  ‖(_H w θ).1‖^2+‖(_H w θ).2‖^2=1:=by
 have e:0≤1-‖w‖^2:=by nlinarith[norm_nonneg w]
 simp only[_H,norm_mul,norm_real,norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]
 rw[mul_comm I,norm_exp_ofReal_mul_I,mul_one,sq_sqrt e];ring
lemma _bx {w:ℂ} (hw:‖w‖<1) (θ:ℝ):(_H w θ).2≠0:=by
 have e:0<1-‖w‖^2:=by nlinarith[norm_nonneg w]
 exact mul_ne_zero (ofReal_ne_zero.mpr (sqrt_pos.mpr e).ne') (Complex.exp_ne_zero _)
lemma _dn {z:ThreeSphere} (hz:z.val.2≠0) (hnot:¬(z.val.2.im=0∧0<z.val.2.re)) :
  _H z.val.1 (_d z.val.2)=z.val:=by
 have e:sqrt (1-‖z.val.1‖^2)=‖z.val.2‖:=by
  have hp:=z.property;rw[show 1-‖z.val.1‖^2=‖z.val.2‖^2 by linarith,sqrt_sq (norm_nonneg _)]
 unfold _H;apply Prod.ext
 ·rfl
 ·simp only[e,_Z hz hnot,phase,if_neg hz]
  exact mul_div_cancel₀ _ (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))
lemma _ca {w:ℂ} (hw:‖w‖<1) (θ:ℝ) :
  ContDiffAt ℝ ∞ (fun p:ℂ × ℝ=>_H p.1 p.2) (w,θ):=by
 unfold _H;have o:0<1-‖w‖^2:=by nlinarith[norm_nonneg w]
 have i:ContDiffAt ℝ ∞ (fun p:ℂ × ℝ=>‖p.1‖^2) (w,θ):=by
  have k:ContDiffAt ℝ ∞ (fun p:ℂ × ℝ=>p.1.re) (w,θ) :=reCLM.contDiff.contDiffAt.comp (w,θ) contDiffAt_fst;have l:ContDiffAt ℝ ∞ (fun p:ℂ × ℝ=>p.1.im) (w,θ) :=imCLM.contDiff.contDiffAt.comp (w,θ) contDiffAt_fst;refine ((k.pow 2).add (l.pow 2)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun p=>?_)
  dsimp only;rw[sq_norm,normSq_apply];ring
 have j:ContDiffAt ℝ ∞ (fun p:ℂ × ℝ=>((sqrt (1-‖p.1‖^2):ℝ):ℂ)) (w,θ) :=
  ofRealCLM.contDiff.contDiffAt.comp (w,θ)
   ((contDiffAt_sqrt o.ne').comp (w,θ) (contDiffAt_const.sub i))
 have e:ContDiffAt ℝ ∞ (fun p:ℂ × ℝ=>Complex.exp (I*(p.2:ℂ))) (w,θ) :=
  ((Complex.contDiff_exp (n:=∞) (𝕜:=ℂ)).restrict_scalars ℝ).contDiffAt.comp (w,θ)
   (contDiffAt_const.mul (ofRealCLM.contDiff.contDiffAt.comp (w,θ) contDiffAt_snd))
 exact contDiffAt_fst.prodMk (j.mul e)
noncomputable def _w (u:ℝ):ℝ :=(smoothTransition u+(1-smoothTransition (1-u)))/2
lemma _K:ContDiff ℝ ∞ _w:=by
 unfold _w;exact (smoothTransition.contDiff.add (contDiff_const.sub (smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)))).div_const 2
lemma _G (u:ℝ):_w u∈Icc (0:ℝ) 1:=by
 unfold _w;have e:=_z u;have i:=_z (1-u);exact⟨by linarith[e.1,i.2],by linarith[e.2,i.1]⟩
lemma _2 {u:ℝ} (hu:u≤0):_w u=0:=by
 unfold _w;rw[smoothTransition.zero_of_nonpos hu,smoothTransition.one_of_one_le (by linarith)];ring
lemma _W {u:ℝ} (hu:1≤u):_w u=1:=by
 unfold _w;rw[smoothTransition.one_of_one_le hu,smoothTransition.zero_of_nonpos (by linarith)];ring
lemma _eb (u:ℝ):_w (1-u)+_w u=1:=by
 unfold _w;ring
lemma _ds:∫ u in (0:ℝ)..1,_w u=1/2:=by
 have e:IntervalIntegrable _w MeasureTheory.volume 0 1 :=
  _K.continuous.intervalIntegrable 0 1
 have i:∫ u in (0:ℝ)..1,_w (1-u)=∫ u in (0:ℝ)..1,_w u:=by
  have h:=intervalIntegral.integral_comp_sub_left (f:=_w) (a:=(0:ℝ)) (b:=1) 1;simp only[sub_zero,sub_self] at h
  exact h
 have j:(∫ u in (0:ℝ)..1,_w (1-u))+(∫ u in (0:ℝ)..1,_w u) =
   ∫ u in (0:ℝ)..1,(_w (1-u)+_w u) :=
  (intervalIntegral.integral_add
   ((_K.continuous.comp (continuous_const.sub continuous_id)).intervalIntegrable 0 1)
   e).symm
 have k:∫ u in (0:ℝ)..1,(_w (1-u)+_w u)=1:=by simp only[_eb,intervalIntegral.integral_const,smul_eq_mul];norm_num
 linarith
noncomputable def _k (ρ x:ℝ):ℝ :=∫ s in (-ρ)..x,_w ((s+ρ)/(2*ρ))
lemma _aj (ρ x:ℝ) :
  HasDerivAt (_k ρ) (_w ((x+ρ)/(2*ρ))) x:=by
 have e:Continuous (fun s:ℝ=>_w ((s+ρ)/(2*ρ))) :=
  _K.continuous.comp ((continuous_id.add continuous_const).div_const _)
 exact intervalIntegral.integral_hasDerivAt_right (e.intervalIntegrable (-ρ) x) (e.stronglyMeasurableAtFilter _ _) e.continuousAt
lemma _dy (ρ x:ℝ):deriv (_k ρ) x=_w ((x+ρ)/(2*ρ)) :=(_aj ρ x).deriv
lemma _b0 (ρ:ℝ):ContDiff ℝ ∞ (_k ρ):=by
 have e:Differentiable ℝ (_k ρ):=fun x=>(_aj ρ x).differentiableAt;have i:ContDiff ℝ ∞ (deriv (_k ρ)):=by
  have j:deriv (_k ρ)=fun x=>_w ((x+ρ)/(2*ρ)):=funext (_dy ρ);rw[j];exact _K.comp ((contDiff_id.add contDiff_const).div_const _)
 exact contDiff_infty_iff_deriv.mpr ⟨e,i⟩
lemma _a2 {ρ x:ℝ} (hρ:0<ρ) (hx:x≤-ρ):_k ρ x=0:=by
 unfold _k;have e:∀ s∈uIcc (-ρ) x,_w ((s+ρ)/(2*ρ))=0:=by
  intro s i;rw[Set.uIcc_of_ge hx] at i;apply _2
  exact div_nonpos_of_nonpos_of_nonneg (by linarith[i.2]) (by positivity)
 rw[intervalIntegral.integral_congr e,intervalIntegral.integral_zero]
lemma _am {ρ:ℝ} (hρ:0<ρ):_k ρ ρ=ρ:=by
 unfold _k;have e:∫ s in (-ρ)..ρ,_w ((s+ρ)/(2*ρ)) =
   (2*ρ)*∫ u in (0:ℝ)..1,_w u:=by
  have h:=intervalIntegral.integral_comp_mul_add (f:=_w) (a:=-ρ) (b:=ρ)
   (c:=(2*ρ)⁻¹) (d:=ρ / (2*ρ)) (inv_ne_zero (by positivity))
  have k:(fun x:ℝ=>_w ((2*ρ)⁻¹*x+ρ / (2*ρ))) =
    fun s:ℝ=>_w ((s+ρ)/(2*ρ)):=by
   funext s;congr 1;field_simp[hρ.ne']
  have j:(2*ρ)⁻¹*(-ρ)+ρ / (2*ρ)=0:=by field_simp[hρ.ne'];ring
  have i:(2*ρ)⁻¹*ρ+ρ / (2*ρ)=1:=by field_simp[hρ.ne'];ring
  rw[k,j,i] at h;simpa[smul_eq_mul,inv_inv] using h
 rw[e,_ds];ring
lemma _ae {ρ x:ℝ} (hρ:0<ρ) (hx:ρ≤x):_k ρ x=x:=by
 have e:Continuous (fun s:ℝ=>_w ((s+ρ)/(2*ρ))) :=
  _K.continuous.comp ((continuous_id.add continuous_const).div_const _)
 have i:_k ρ x=_k ρ ρ+∫ s in ρ..x,_w ((s+ρ)/(2*ρ)):=by
  unfold _k;exact (intervalIntegral.integral_add_adjacent_intervals (e.intervalIntegrable (-ρ) ρ) (e.intervalIntegrable ρ x)).symm
 have j:∀ s∈uIcc ρ x,_w ((s+ρ)/(2*ρ))=1:=by
  intro s k;rw[Set.uIcc_of_le hx] at k;apply _W
  rw[le_div_iff₀ (by positivity)];linarith[k.1]
 rw[i,_am hρ,intervalIntegral.integral_congr j,intervalIntegral.integral_const,smul_eq_mul];ring
lemma _a5 {ρ x:ℝ} (hρ:0<ρ) :
  0≤_k ρ x-max 0 x∧_k ρ x-max 0 x≤ρ:=by
 have e:Continuous (fun s:ℝ=>_w ((s+ρ)/(2*ρ))) :=
  _K.continuous.comp ((continuous_id.add continuous_const).div_const _)
 by_cases u : x≤-ρ
 ·rw[_a2 hρ u,max_eq_left (by linarith)];exact⟨by linarith,by linarith⟩
 ·by_cases v : ρ≤x
  ·rw[_ae hρ v,max_eq_right (by linarith)];exact⟨by linarith,by linarith⟩
  ·push Not at u v
   have r:0≤_k ρ x:=by
    unfold _k;exact intervalIntegral.integral_nonneg u.le fun s _=>(_G _).1
   have l:x≤_k ρ x:=by
    have i:_k ρ ρ - _k ρ x≤ρ - x:=by
     have j:_k ρ ρ - _k ρ x=∫ s in x..ρ,_w ((s+ρ)/(2*ρ)):=by
      unfold _k;have o:=intervalIntegral.integral_add_adjacent_intervals
       (μ:=MeasureTheory.volume)
       (e.intervalIntegrable (-ρ) x) (e.intervalIntegrable x ρ)
      linarith
     rw[j];have k:∫ s in x..ρ,_w ((s+ρ)/(2*ρ))≤∫ _ in x..ρ,(1:ℝ) :=
      intervalIntegral.integral_mono_on v.le (e.intervalIntegrable x ρ)
       (continuous_const.intervalIntegrable x ρ) fun s _=>(_G _).2
     simpa using k
    rw[_am hρ] at i;linarith
   have q:_k ρ x≤x+ρ:=by
    unfold _k;have k:∫ s in (-ρ)..x,_w ((s+ρ)/(2*ρ))≤∫ _ in (-ρ)..x,(1:ℝ) :=
     intervalIntegral.integral_mono_on u.le (e.intervalIntegrable (-ρ) x)
      (continuous_const.intervalIntegrable (-ρ) x) fun s _=>(_G _).2
    simp only[intervalIntegral.integral_const,smul_eq_mul] at k
    linarith
   have w:_k ρ x≤ρ:=by
    have j:_k ρ ρ - _k ρ x=∫ s in x..ρ,_w ((s+ρ)/(2*ρ)):=by
     unfold _k;have o:=intervalIntegral.integral_add_adjacent_intervals
      (μ:=MeasureTheory.volume)
      (e.intervalIntegrable (-ρ) x) (e.intervalIntegrable x ρ)
     linarith
    have h0:0≤∫ s in x..ρ,_w ((s+ρ)/(2*ρ)) :=intervalIntegral.integral_nonneg v.le fun s _=>(_G _).1;rw[_am hρ] at j;linarith
   constructor
   ·have:max 0 x≤_k ρ x:=max_le r l
    linarith
   ·rcases le_or_gt 0 x with hx0 | hx0
    ·rw[max_eq_right hx0];linarith
    ·rw[max_eq_left hx0.le];linarith
def _t (u v:ℂ):ℝ:=u.re*v.im-u.im*v.re
lemma _bs (u:ℂ):_t u u=0:=by unfold _t;ring
lemma _C (u v:ℂ):_t u v=-_t v u:=by unfold _t;ring
lemma _d4 (u v w:ℂ):_t (u-v) w=_t u w-_t v w:=by
 unfold _t;simp only[sub_re,sub_im];ring
lemma _bn (c:ℝ) (u v:ℂ):_t ((c:ℂ)*u) v=c*_t u v:=by
 unfold _t;simp only[mul_re,mul_im,ofReal_re,ofReal_im];ring
lemma _dw (w d₁ d₂:ℂ) :
  _t w d₂*d₁.re-_t w d₁*d₂.re=_t d₁ d₂*w.re:=by
 unfold _t;ring
lemma _du (w d₁ d₂:ℂ) :
  _t w d₂*d₁.im-_t w d₁*d₂.im=_t d₁ d₂*w.im:=by
 unfold _t;ring
noncomputable def _J (e₁ e₂:ℂ × ℂ):ℂ :=
 let d₁:=e₁.2-e₁.1;let d₂:=e₂.2-e₂.1;e₁.1+((_t (e₂.1-e₁.1) d₂ / _t d₁ d₂:ℝ):ℂ)*d₁
lemma _I {e₁ e₂:ℂ × ℂ} {x:ℂ} (hdet:_t (e₁.2-e₁.1) (e₂.2-e₂.1)≠0) (h1:_t (x-e₁.1) (e₁.2-e₁.1)=0) (h2:_t (x-e₂.1) (e₂.2-e₂.1)=0) :
  x=_J e₁ e₂:=by
 set e:=e₁.2-e₁.1;set d₂:=e₂.2-e₂.1;set w:=x-e₁.1;have j:_t w d₂=_t (e₂.1-e₁.1) d₂:=by
  have i:w-(e₂.1-e₁.1)=x-e₂.1:=by dsimp[w];ring
  have:=_d4 w (e₂.1-e₁.1) d₂
  rw[i,h2] at this;linarith
 have k:w.re=(_t (e₂.1-e₁.1) d₂ / _t e d₂)*e.re:=by
  have o:=_dw w e d₂;rw[h1,j] at o;field_simp[hdet];linarith
 have q:w.im=(_t (e₂.1-e₁.1) d₂ / _t e d₂)*e.im:=by
  have o:=_du w e d₂;rw[h1,j] at o;field_simp[hdet];linarith
 apply Complex.ext
 ·unfold _J
  simp only[add_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
  have l:x.re=e₁.1.re+w.re:=by dsimp[w];simp
  rw[l,k]
 ·unfold _J
  simp only[add_im,mul_im,ofReal_re,ofReal_im,zero_mul,add_zero]
  have l:x.im=e₁.1.im+w.im:=by dsimp[w];simp
  rw[l,q]
lemma _as (v₀:ℂ) {r:ℝ} (hr:0<r) (anchors pts:Finset ℂ) (segs:Finset (ℂ × ℂ)) (hsegs:∀ e∈segs,e.1≠e.2) :
  ∃ q:ℂ,‖q-v₀‖<r ∧(∀ a∈anchors,∀ b∈anchors,a≠b→_t (q-a) (b-a)≠0) ∧(∀ e∈segs,_t (q-e.1) (e.2-e.1)≠0) ∧(∀ v∈pts,q≠v) ∧(∀ a∈anchors,∀ e∈segs,_t (q-a) (e.2-e.1)≠0) ∧(∀ a∈anchors,∀ v∈pts,v≠a→_t (q-a) (v-a)≠0) ∧
   (∀ a∈anchors,∀ e₁∈segs,∀ e₂∈segs,
    _t (e₁.2-e₁.1) (e₂.2-e₂.1)≠0 →
    _J e₁ e₂≠a→_t (q-a) (_J e₁ e₂ - a)≠0):=by
 classical
 let L₁:Finset (ℂ × ℂ) :=((anchors ×ˢ anchors).filter (fun ab=>ab.1≠ab.2)).image (fun ab=>(ab.1,ab.2-ab.1));let L₂:Finset (ℂ × ℂ):=segs.image (fun e=>(e.1,e.2-e.1));let L₃:Finset (ℂ × ℂ):=pts.image (fun v=>(v,I));let w:Finset (ℂ × ℂ):=(anchors ×ˢ segs).image (fun ae=>(ae.1,ae.2.2-ae.2.1));let L₅:Finset (ℂ × ℂ) :=((anchors ×ˢ pts).filter (fun av=>av.2≠av.1)).image (fun av=>(av.1,av.2-av.1));let L₆:Finset (ℂ × ℂ) :=
  ((anchors ×ˢ (segs ×ˢ segs)).filter (fun t =>
   _t (t.2.1.2-t.2.1.1) (t.2.2.2-t.2.2.1)≠0∧_J t.2.1 t.2.2≠t.1)).image
   (fun t=>(t.1,_J t.2.1 t.2.2-t.1))
 let L:Finset (ℂ × ℂ):=L₁∪L₂∪L₃∪w∪L₅∪L₆;have o:∀ l∈L,l.2≠0:=by
  intro l u;simp only[L,mem_union] at u
  rcases u with (((((h | h) | h) | h) | h) | h)
  ·obtain⟨⟨a,b⟩,hmem,rfl⟩:=mem_image.mp h
   exact sub_ne_zero.mpr (Ne.symm (mem_filter.mp hmem).2)
  ·obtain⟨e,s,rfl⟩:=mem_image.mp h
   exact sub_ne_zero.mpr (Ne.symm (hsegs e s))
  ·obtain⟨v,-,rfl⟩:=mem_image.mp h
   exact I_ne_zero
  ·obtain⟨⟨a,e⟩,hmem,rfl⟩:=mem_image.mp h
   exact sub_ne_zero.mpr (Ne.symm (hsegs e (mem_product.mp hmem).2))
  ·obtain⟨⟨a,v⟩,hmem,rfl⟩:=mem_image.mp h
   exact sub_ne_zero.mpr (mem_filter.mp hmem).2
  ·obtain⟨⟨a,e₁,e₂⟩,hmem,rfl⟩:=mem_image.mp h
   exact sub_ne_zero.mpr (mem_filter.mp hmem).2.2
 obtain⟨q,k,j⟩:=_ai v₀ hr L o;have i:∀ l∈L,_t (q-l.1) l.2≠0:=fun l u h0 =>
  j l u (sub_eq_zero.mp h0)
 refine⟨q,k,?_,?_,?_,?_,?_,?_⟩
 ·intro a ha b hb hab
  apply i (a,b-a)
  simp only[L,L₁,mem_union]
  left;left;left;left;left
  exact mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,hab⟩,rfl⟩
 ·intro e s
  apply i (e.1,e.2-e.1)
  simp only[L,L₂,mem_union]
  left;left;left;left;right
  exact mem_image.mpr ⟨e,s,rfl⟩
 ·intro v hv hqv
  have hc:_t (q-v) I≠0:=by
   apply i (v,I)
   simp only[L,L₃,mem_union]
   left;left;left;right
   exact mem_image.mpr ⟨v,hv,rfl⟩
  apply hc
  rw[hqv,sub_self];simp[_t]
 ·intro a ha e s
  apply i (a,e.2-e.1)
  simp only[L,w,mem_union]
  left;left;right
  exact mem_image.mpr ⟨(a,e),mem_product.mpr ⟨ha,s⟩,rfl⟩
 ·intro a ha v hv hva
  apply i (a,v-a)
  simp only[L,L₅,mem_union]
  left;right
  exact mem_image.mpr ⟨(a,v),mem_filter.mpr ⟨mem_product.mpr ⟨ha,hv⟩,hva⟩,rfl⟩
 ·intro a ha e₁ he₁ e₂ he₂ hdet hne
  apply i (a,_J e₁ e₂ - a)
  simp only[L,L₆,mem_union]
  right
  exact mem_image.mpr ⟨(a,e₁,e₂),mem_filter.mpr ⟨mem_product.mpr ⟨ha,mem_product.mpr ⟨he₁,he₂⟩⟩,hdet,hne⟩,rfl⟩
noncomputable def _r {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (M:ℕ) (t₀ h ρ:ℝ) (V:Fin (M+2) → E) (t:ℝ):E :=
 let u:Fin (M+1) → E:=fun k=>h⁻¹•(V k.succ-V k.castSucc);V 0+(t-t₀)•u 0 +∑ k:Fin M,_k ρ (t-(t₀+((k.val+1:ℕ):ℝ)*h))•(u k.succ-u k.castSucc)
lemma _ba {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (L:E →ₗ[ℝ] F) (M:ℕ) (t₀ h ρ:ℝ) (V:Fin (M+2) → E) (t:ℝ) :
  L (_r M t₀ h ρ V t)=_r M t₀ h ρ (L ∘ V) t:=by
 simp only[_r,map_add,map_smul,map_sum,map_sub,Function.comp_apply]
lemma _df {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (M:ℕ) (t₀ h ρ:ℝ) (V:Fin (M+2) → E) :
  ContDiff ℝ ∞ (_r M t₀ h ρ V):=by
 unfold _r;refine (contDiff_const.add ((contDiff_id.sub contDiff_const).smul contDiff_const)).add ?_
 exact ContDiff.sum fun k _ =>
  ((_b0 ρ).comp (contDiff_id.sub contDiff_const)).smul contDiff_const
lemma _bh {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (M:ℕ) (t₀ h ρ:ℝ) (V:Fin (M+2) → E) (t:ℝ) :
  HasDerivAt (_r M t₀ h ρ V)
   (let u:Fin (M+1) → E:=fun k=>h⁻¹•(V k.succ-V k.castSucc)
    u 0+∑ k:Fin M,
     _w ((t-(t₀+((k.val+1:ℕ):ℝ)*h)+ρ)/(2*ρ)) •
      (u k.succ-u k.castSucc)) t:=by
 set u:Fin (M+1) → E:=fun k=>h⁻¹•(V k.succ-V k.castSucc);have i:HasDerivAt (fun t:ℝ=>V 0+(t-t₀)•u 0) (u 0) t:=by
  have l:HasDerivAt (fun t:ℝ=>(t-t₀)•u 0) ((1:ℝ)•u 0) t :=((hasDerivAt_id t).sub_const t₀).smul_const (u 0);simpa[one_smul] using l.const_add (V 0)
 have j:HasDerivAt (fun t:ℝ =>
   ∑ k:Fin M,_k ρ (t-(t₀+((k.val+1:ℕ):ℝ)*h))•(u k.succ-u k.castSucc))
   (∑ k:Fin M,_w ((t-(t₀+((k.val+1:ℕ):ℝ)*h)+ρ)/(2*ρ)) •
    (u k.succ-u k.castSucc)) t:=by
  refine HasDerivAt.fun_sum fun k _=>?_
  have o:HasDerivAt (fun t:ℝ=>_k ρ (t-(t₀+((k.val+1:ℕ):ℝ)*h)))
    (_w ((t-(t₀+((k.val+1:ℕ):ℝ)*h)+ρ)/(2*ρ))) t:=by
   have e:=(_aj ρ (t-(t₀+((k.val+1:ℕ):ℝ)*h))).comp t ((hasDerivAt_id t).sub_const _);simpa[Function.comp_def,mul_one] using e
  exact o.smul_const (u k.succ-u k.castSucc)
 exact i.add j
lemma _bi {E:Type*} [AddCommGroup E] {M:ℕ} (f:Fin (M+1) → E) (j:Fin (M+1)) :
  f 0+∑ k:Fin M,(if k.val<j.val then f k.succ-f k.castSucc else 0)=f j:=by
 induction M with
 | zero =>
  have u:j=0:=Fin.ext (by omega);subst u;simp
 | succ M ih =>
  refine Fin.lastCases ?_ (fun j'=>?_) j
  ·rw[Fin.sum_univ_castSucc]
   have s:∀ k:Fin M,k.castSucc.val<(Fin.last (M+1)).val:=fun k=>by
    simp[Nat.lt_succ_of_lt k.isLt]
   have o:(Fin.last M).val<(Fin.last (M+1)).val:=(by simp);simp only[if_pos (s _),if_pos o]
   have e:=ih (fun i=>f i.castSucc) (Fin.last M);have hlt':∀ k:Fin M,k.val<(Fin.last M).val:=fun k=>k.isLt;simp only[if_pos (hlt' _)] at e
   have l:∀ k:Fin M,f k.castSucc.succ-f k.castSucc.castSucc =
     f k.succ.castSucc-f k.castSucc.castSucc:=fun _=>rfl
   simp only[l]
   have r:f 0=f (0:Fin (M+1)).castSucc:=rfl;rw[r,← add_assoc,e];simp[Fin.succ_last]
  ·rw[Fin.sum_univ_castSucc]
   have q:¬(Fin.last M).val<j'.castSucc.val:=by simp;omega
   rw[if_neg q,add_zero];have e:=ih (fun i=>f i.castSucc) j';have r:f 0=f (0:Fin (M+1)).castSucc:=rfl;rw[r];convert e using 2
   apply sum_congr rfl
   intro k _;rfl
lemma _c7 {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M:ℕ} {t₀ h:ℝ} (hh:h≠0) (V:Fin (M+2) → E) (j:Fin (M+1)) (t:ℝ) :
  let u:Fin (M+1) → E:=fun k=>h⁻¹•(V k.succ-V k.castSucc);V 0+(t-t₀)•u 0 +
   ∑ k:Fin M,(if k.val<j.val then
    (t-(t₀+((k.val+1:ℕ):ℝ)*h))•(u k.succ-u k.castSucc) else 0) =
  V j.castSucc+(t-(t₀+(j.val:ℝ)*h))•u j:=by
 dsimp only;set u:Fin (M+1) → E:=fun k=>h⁻¹•(V k.succ-V k.castSucc);suffices hall:∀(n:ℕ) (w:n≤M),
   V 0+(t-t₀)•u 0 +
    ∑ k:Fin M,(if k.val<n then
     (t-(t₀+((k.val+1:ℕ):ℝ)*h))•(u k.succ-u k.castSucc) else 0) =
   V ⟨n,by omega⟩+(t-(t₀+(n:ℝ)*h))•u ⟨n,by omega⟩ by
  have:=hall j.val (Nat.lt_succ_iff.mp j.isLt)
  exact this
 intro n;induction n with
 | zero =>
  intro _;simp
 | succ n ih =>
  intro w;have l:∀ k:Fin M,(if k.val<n+1 then (t-(t₀+((k.val+1:ℕ):ℝ)*h))•(u k.succ-u k.castSucc) else 0) =(if k.val<n then (t-(t₀+((k.val+1:ℕ):ℝ)*h))•(u k.succ-u k.castSucc) else 0) +
    (if k=⟨n,by omega⟩ then
     (t-(t₀+((n+1:ℕ):ℝ)*h))•(u ⟨n+1,by omega⟩ - u ⟨n,by omega⟩) else 0):=by
   intro k;by_cases e : k.val<n
   ·have o:k≠⟨n,by omega⟩:=fun h=>by rw[h] at e;exact lt_irrefl _ e
    rw[if_pos (by omega),if_pos e,if_neg o,add_zero]
   ·by_cases r : k.val=n
    ·have s:k=⟨n,by omega⟩:=Fin.ext r
     rw[s,if_pos (by omega),if_neg (by simp),if_pos rfl,zero_add];rfl
    ·have o:k≠⟨n,by omega⟩:=fun h=>r (congrArg Fin.val h)
     rw[if_neg (by omega),if_neg e,if_neg o,add_zero]
  simp only[l,sum_add_distrib,Finset.sum_ite_eq',mem_univ,↓reduceIte]
  rw[← add_assoc,ih (by omega)];have i:V ⟨n,by omega⟩+h•u ⟨n,by omega⟩=V ⟨n+1,by omega⟩:=by
   have v:u ⟨n,by omega⟩=h⁻¹•(V ⟨n+1,by omega⟩ - V ⟨n,by omega⟩):=rfl;rw[v,smul_smul,mul_inv_cancel₀ hh,one_smul];abel
  have q:t-(t₀+(n:ℝ)*h)=h+(t-(t₀+((n+1:ℕ):ℝ)*h)):=by push_cast;ring
  rw[q,add_smul,smul_sub,← add_assoc,i];abel
lemma _U {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M:ℕ} {t₀ h ρ:ℝ} (hh:0<h) (hρ:0<ρ) (_h2ρ:2*ρ≤h) (V:Fin (M+2) → E) (j:Fin (M+1)) {t:ℝ} (hlo:j.val=0∨t₀+(j.val:ℝ)*h+ρ≤t) (hhi:j.val=M∨t≤t₀+((j.val+1:ℕ):ℝ)*h - ρ) :
  let u:Fin (M+1) → E:=fun k=>h⁻¹•(V k.succ-V k.castSucc)
  _r M t₀ h ρ V t=V j.castSucc+(t-(t₀+(j.val:ℝ)*h))•u j ∧
  deriv (_r M t₀ h ρ V) t=u j:=by
 set u:Fin (M+1) → E:=fun k=>h⁻¹•(V k.succ-V k.castSucc);constructor
 ·change V 0+(t-t₀)•u 0 +∑ k:Fin M,_k ρ (t-(t₀+((k.val+1:ℕ):ℝ)*h))•(u k.succ-u k.castSucc)=_
  have i:∀ k:Fin M,
    _k ρ (t-(t₀+((k.val+1:ℕ):ℝ)*h))•(u k.succ-u k.castSucc) =
    if k.val<j.val then (t-(t₀+((k.val+1:ℕ):ℝ)*h))•(u k.succ-u k.castSucc) else 0:=by
   intro k;split_ifs with hlt
   ·have e:j.val≠0:=by omega
    have hlo':t₀+(j.val:ℝ)*h+ρ≤t:=hlo.resolve_left e;have o:((k.val+1:ℕ):ℝ)≤(j.val:ℝ):=(by exact_mod_cast (show k.val+1≤j.val by omega));have s:ρ≤t-(t₀+((k.val+1:ℕ):ℝ)*h):=(by nlinarith);rw[_ae hρ s]
   ·have e:j.val≠M:=by omega
    have hhi':t≤t₀+((j.val+1:ℕ):ℝ)*h - ρ:=hhi.resolve_left e;have o:((j.val+1:ℕ):ℝ)≤((k.val+1:ℕ):ℝ):=(by exact_mod_cast (show j.val+1≤k.val+1 by omega));have l:t-(t₀+((k.val+1:ℕ):ℝ)*h)≤-ρ:=(by nlinarith);rw[_a2 hρ l,zero_smul]
  simp only[i]
  exact _c7 hh.ne' V j t
 ·rw[(_bh M t₀ h ρ V t).deriv]
  change u 0+∑ k:Fin M,
   _w ((t-(t₀+((k.val+1:ℕ):ℝ)*h)+ρ)/(2*ρ))•(u k.succ-u k.castSucc)=u j
  have i:∀ k:Fin M,
    _w ((t-(t₀+((k.val+1:ℕ):ℝ)*h)+ρ)/(2*ρ))•(u k.succ-u k.castSucc) =
    if k.val<j.val then u k.succ-u k.castSucc else 0:=by
   intro k;split_ifs with hlt
   ·have e:j.val≠0:=by omega
    have hlo':t₀+(j.val:ℝ)*h+ρ≤t:=hlo.resolve_left e;have o:((k.val+1:ℕ):ℝ)≤(j.val:ℝ):=(by exact_mod_cast (show k.val+1≤j.val by omega));have r:1≤(t-(t₀+((k.val+1:ℕ):ℝ)*h)+ρ)/(2*ρ):=by rw[le_div_iff₀ (by positivity)];nlinarith
    rw[_W r,one_smul]
   ·have e:j.val≠M:=by omega
    have hhi':t≤t₀+((j.val+1:ℕ):ℝ)*h - ρ:=hhi.resolve_left e;have o:((j.val+1:ℕ):ℝ)≤((k.val+1:ℕ):ℝ):=(by exact_mod_cast (show j.val+1≤k.val+1 by omega));have q:(t-(t₀+((k.val+1:ℕ):ℝ)*h)+ρ)/(2*ρ)≤0 :=div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity);rw[_2 q,zero_smul]
  simp only[i]
  exact _bi u j
lemma _ab {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M:ℕ} {t₀ h ρ:ℝ} (hh:0<h) (hρ:0<ρ) (h2ρ:2*ρ≤h) (V:Fin (M+2) → E) (k₀:Fin M) {t:ℝ} (ht:t∈Icc (t₀+((k₀.val+1:ℕ):ℝ)*h - ρ) (t₀+((k₀.val+1:ℕ):ℝ)*h+ρ)) :
  let u:Fin (M+1) → E:=fun k=>h⁻¹•(V k.succ-V k.castSucc);let lam:=_w ((t-(t₀+((k₀.val+1:ℕ):ℝ)*h)+ρ)/(2*ρ));‖_r M t₀ h ρ V t-V k₀.castSucc.succ‖≤ρ*(‖u k₀.castSucc‖+‖u k₀.succ‖) ∧
  deriv (_r M t₀ h ρ V) t=(1-lam)•u k₀.castSucc+lam•u k₀.succ:=by
 set u:Fin (M+1) → E:=fun k=>h⁻¹•(V k.succ-V k.castSucc);set tk:=t₀+((k₀.val+1:ℕ):ℝ)*h;set lam:=_w ((t-tk+ρ)/(2*ρ));constructor
 ·
  have a0:_r M t₀ h ρ V t =V k₀.castSucc.castSucc+(t-(t₀+(k₀.val:ℝ)*h))•u k₀.castSucc +
    _k ρ (t-tk)•(u k₀.succ-u k₀.castSucc):=by
   change V 0+(t-t₀)•u 0 +∑ k:Fin M,_k ρ (t-(t₀+((k.val+1:ℕ):ℝ)*h))•(u k.succ-u k.castSucc)=_;have i:∑ k:Fin M,_k ρ (t-(t₀+((k.val+1:ℕ):ℝ)*h))•(u k.succ-u k.castSucc) =
     (∑ k:Fin M,if k.val<k₀.val then
       (t-(t₀+((k.val+1:ℕ):ℝ)*h))•(u k.succ-u k.castSucc) else 0) +
     _k ρ (t-tk)•(u k₀.succ-u k₀.castSucc):=by
    have e:∀ k:Fin M,
      _k ρ (t-(t₀+((k.val+1:ℕ):ℝ)*h))•(u k.succ-u k.castSucc) =
      (if k.val<k₀.val then
       (t-(t₀+((k.val+1:ℕ):ℝ)*h))•(u k.succ-u k.castSucc) else 0) +
      (if k=k₀ then _k ρ (t-tk)•(u k₀.succ-u k₀.castSucc) else 0):=by
     intro k;rcases lt_trichotomy k.val k₀.val with hlt | heq | hgt
     ·have l:k≠k₀:=fun h=>by rw[h] at hlt;exact lt_irrefl _ hlt
      rw[if_pos hlt,if_neg l,add_zero];have h7:((k.val+1:ℕ):ℝ)+1≤((k₀.val+1:ℕ):ℝ):=(by exact_mod_cast (show k.val+2≤k₀.val+1 by omega));have a6:ρ≤t-(t₀+((k.val+1:ℕ):ℝ)*h):=(by nlinarith[ht.1]);rw[_ae hρ a6]
     ·have w:k=k₀:=Fin.ext heq
      subst w;simp[tk]
     ·have l:k≠k₀:=fun h=>by rw[h] at hgt;exact lt_irrefl _ hgt
      rw[if_neg (not_lt.mpr hgt.le),if_neg l,add_zero];have h7:((k₀.val+1:ℕ):ℝ)+1≤((k.val+1:ℕ):ℝ):=(by exact_mod_cast (show k₀.val+2≤k.val+1 by omega));have v:t-(t₀+((k.val+1:ℕ):ℝ)*h)≤-ρ:=(by nlinarith[ht.2]);rw[_a2 hρ v,zero_smul]
    simp only[e,sum_add_distrib,Finset.sum_ite_eq',mem_univ,↓reduceIte]
   rw[i,← add_assoc];have o:=_c7 (t₀:=t₀) hh.ne' V k₀.castSucc t;exact congrArg (·+_k ρ (t-tk)•(u k₀.succ-u k₀.castSucc)) o
  have h5:V k₀.castSucc.castSucc+h•u k₀.castSucc=V k₀.castSucc.succ:=by
   have hu:u k₀.castSucc=h⁻¹•(V k₀.castSucc.succ-V k₀.castSucc.castSucc):=rfl;rw[hu,smul_smul,mul_inv_cancel₀ hh.ne',one_smul,add_sub_cancel]
  have h9:_r M t₀ h ρ V t-V k₀.castSucc.succ =
    (t-tk-_k ρ (t-tk))•u k₀.castSucc+_k ρ (t-tk)•u k₀.succ:=by
   rw[a0,← h5];have h8:t-(t₀+(k₀.val:ℝ)*h)=h+(t-tk):=by dsimp[tk];push_cast;ring
   rw[h8];module
  rw[h9];have h3:=_a5 hρ (x:=t-tk);have q:0≤_k ρ (t-tk):=by
   have:0 ≤ max 0 (t-tk):=le_max_left _ _
   linarith[h3.1]
  have h4:_k ρ (t-tk)≤ρ:=by
   have a9:max 0 (t-tk)≤ρ:=max_le hρ.le (by linarith[ht.2]);have a8:=_am hρ;have a5:_k ρ (t-tk)≤_k ρ ρ:=by
    unfold _k;have j:Continuous (fun s:ℝ=>_w ((s+ρ)/(2*ρ))) :=
     _K.continuous.comp ((continuous_id.add continuous_const).div_const _)
    have a7:=intervalIntegral.integral_add_adjacent_intervals (μ:=MeasureTheory.volume) (j.intervalIntegrable (-ρ) (t-tk)) (j.intervalIntegrable (t-tk) ρ);have b0:0≤∫ s in (t-tk)..ρ,_w ((s+ρ)/(2*ρ)) :=intervalIntegral.integral_nonneg (by linarith[ht.2]) fun s _=>(_G _).1;linarith
   linarith
  have h6:|t-tk-_k ρ (t-tk)|≤ρ:=by
   have h1:t-tk-_k ρ (t-tk)≤0:=by
    have:t-tk ≤ max 0 (t-tk):=le_max_right _ _
    linarith[h3.1]
   have h2:-ρ≤t-tk-_k ρ (t-tk):=by
    rcases le_or_gt 0 (t-tk) with h0 | h0
    ·rw[max_eq_right h0] at h3;linarith[h3.2]
    ·have:0≤_k ρ (t-tk):=q
     have r:-ρ≤t-tk:=(by linarith[ht.1]);have a4:_k ρ (t-tk)≤(t-tk)+ρ:=by
      unfold _k;have j:Continuous (fun s:ℝ=>_w ((s+ρ)/(2*ρ))) :=
       _K.continuous.comp ((continuous_id.add continuous_const).div_const _)
      have a3:∫ s in (-ρ)..(t-tk),_w ((s+ρ)/(2*ρ))≤∫ _ in (-ρ)..(t-tk),(1:ℝ) :=
       intervalIntegral.integral_mono_on r (j.intervalIntegrable (-ρ) (t-tk))
        (continuous_const.intervalIntegrable (-ρ) (t-tk)) fun s _=>(_G _).2
      simp only[intervalIntegral.integral_const,smul_eq_mul] at a3
      linarith
     linarith
   exact abs_le.mpr ⟨h2,by linarith⟩
  calc ‖(t-tk-_k ρ (t-tk))•u k₀.castSucc+_k ρ (t-tk)•u k₀.succ‖
        ≤ ‖(t-tk-_k ρ (t-tk))•u k₀.castSucc‖+‖_k ρ (t-tk)•u k₀.succ‖ :=norm_add_le _ _
   _ = |t-tk-_k ρ (t-tk)| * ‖u k₀.castSucc‖+|_k ρ (t-tk)| * ‖u k₀.succ‖:=by simp only[norm_smul,norm_eq_abs]
   _ ≤ ρ*‖u k₀.castSucc‖+ρ*‖u k₀.succ‖:=by
        rw[abs_of_nonneg q];exact add_le_add (mul_le_mul_of_nonneg_right h6 (norm_nonneg _)) (mul_le_mul_of_nonneg_right h4 (norm_nonneg _))
   _ = ρ*(‖u k₀.castSucc‖+‖u k₀.succ‖):=by ring
 ·rw[(_bh M t₀ h ρ V t).deriv]
  change u 0+∑ k:Fin M,
   _w ((t-(t₀+((k.val+1:ℕ):ℝ)*h)+ρ)/(2*ρ))•(u k.succ-u k.castSucc)=_
  have i:∑ k:Fin M,
    _w ((t-(t₀+((k.val+1:ℕ):ℝ)*h)+ρ)/(2*ρ))•(u k.succ-u k.castSucc) =
    (∑ k:Fin M,if k.val<k₀.val then u k.succ-u k.castSucc else 0) +
    lam•(u k₀.succ-u k₀.castSucc):=by
   have e:∀ k:Fin M,
     _w ((t-(t₀+((k.val+1:ℕ):ℝ)*h)+ρ)/(2*ρ))•(u k.succ-u k.castSucc) =
     (if k.val<k₀.val then u k.succ-u k.castSucc else 0) +
     (if k=k₀ then lam•(u k₀.succ-u k₀.castSucc) else 0):=by
    intro k;rcases lt_trichotomy k.val k₀.val with hlt | heq | hgt
    ·have l:k≠k₀:=fun h=>by rw[h] at hlt;exact lt_irrefl _ hlt
     rw[if_pos hlt,if_neg l,add_zero];have h7:((k.val+1:ℕ):ℝ)+1≤((k₀.val+1:ℕ):ℝ):=(by exact_mod_cast (show k.val+2≤k₀.val+1 by omega));have a1:1≤(t-(t₀+((k.val+1:ℕ):ℝ)*h)+ρ)/(2*ρ):=by rw[le_div_iff₀ (by positivity)];nlinarith[ht.1]
     rw[_W a1,one_smul]
    ·have w:k=k₀:=Fin.ext heq
     subst w;simp[lam,tk]
    ·have l:k≠k₀:=fun h=>by rw[h] at hgt;exact lt_irrefl _ hgt
     rw[if_neg (not_lt.mpr hgt.le),if_neg l,add_zero];have h7:((k₀.val+1:ℕ):ℝ)+1≤((k.val+1:ℕ):ℝ):=(by exact_mod_cast (show k₀.val+2≤k.val+1 by omega));have a2:(t-(t₀+((k.val+1:ℕ):ℝ)*h)+ρ)/(2*ρ)≤0 :=div_nonpos_of_nonpos_of_nonneg (by nlinarith[ht.2]) (by positivity);rw[_2 a2,zero_smul]
   simp only[e,sum_add_distrib,Finset.sum_ite_eq',mem_univ,↓reduceIte]
  have o:=_bi u k₀.castSucc;simp only[Fin.val_castSucc] at o
  rw[i,← add_assoc,o,smul_sub,sub_smul,one_smul];abel
def _ah (u v:ℂ):ℝ:=u.re*v.re+u.im*v.im
lemma _ch (u₁ u₂ v:ℂ):_ah (u₁+u₂) v=_ah u₁ v+_ah u₂ v:=by
 unfold _ah;simp only[add_re,add_im];ring
lemma _8 (c:ℝ) (u v:ℂ):_ah (c•u) v=c*_ah u v:=by
 unfold _ah;simp only[real_smul,mul_re,mul_im,ofReal_re,ofReal_im];ring
lemma _ea (u:ℂ):_ah u u=‖u‖^2:=by
 unfold _ah;rw[sq_norm,normSq_apply]
lemma _dx (u v:ℂ):_ah u v=_ah v u:=by unfold _ah;ring
lemma _d6 (u v:ℂ):_ah u v^2+_t u v^2=‖u‖^2*‖v‖^2:=by
 unfold _ah _t;rw[sq_norm,sq_norm,normSq_apply,normSq_apply];ring
lemma _d8 {f:ℝ→ℂ} {f' v:ℂ} {t:ℝ} (hf:HasDerivAt f f' t) :
  HasDerivAt (fun s=>_ah (f s) v) (_ah f' v) t:=by
 unfold _ah;have i:HasDerivAt (fun s=>(f s).re) f'.re t:=reCLM.hasFDerivAt.comp_hasDerivAt t hf;have e:HasDerivAt (fun s=>(f s).im) f'.im t:=imCLM.hasFDerivAt.comp_hasDerivAt t hf;exact (i.mul_const v.re).add (e.mul_const v.im)
lemma _by {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {lam r:ℝ} {x y z:E} (h0:0≤lam) (h1:lam≤1) (hx:‖x-z‖<r) (hy:‖y-z‖<r) :
  ‖((1-lam)•x+lam•y)-z‖<r:=by
 have e:(1-lam)•x+lam•y-z=(1-lam)•(x-z)+lam•(y-z):=by module
 rw[e];have i:‖(1-lam)•(x-z)+lam•(y-z)‖ ≤
   (1-lam)*‖x-z‖+lam*‖y-z‖:=by
  calc ‖(1-lam)•(x-z)+lam•(y-z)‖
        ≤ ‖(1-lam)•(x-z)‖+‖lam•(y-z)‖:=norm_add_le _ _
   _ = (1-lam)*‖x-z‖+lam*‖y-z‖:=by rw[norm_smul,norm_smul,norm_eq_abs,norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h1),abs_of_nonneg h0]
 have j:max ‖x-z‖ ‖y-z‖<r:=max_lt hx hy;have k:(1-lam)*‖x-z‖+lam*‖y-z‖ ≤
   (1-lam)*max ‖x-z‖ ‖y-z‖+lam*max ‖x-z‖ ‖y-z‖ :=
  add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr h1))
   (mul_le_mul_of_nonneg_left (le_max_right _ _) h0)
 linarith
lemma _c1 {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {γ:ℝ → E} (hγ_diff:Differentiable ℝ γ) {t₀ t₁ ε C₁ δ_uc h δ_v:ℝ} {M:ℕ} (hε:0<ε) (hC₁_nn:0≤C₁) (hh_pos:0<h) (hh_mul:((M+1:ℕ):ℝ)*h=t₁ - t₀) (hC₁_le:∀ s∈Icc t₀ t₁,‖deriv γ s‖≤C₁) (hδ_uc:∀ x∈Icc t₀ t₁,∀ y∈Icc t₀ t₁,dist x y<δ_uc → dist (deriv γ x) (deriv γ y)<ε / 4) (hh_uc:3*h<δ_uc) (hh_eps:4*(C₁+ε+1)*h<ε / 2) (hδv_h:δ_v≤h*ε / 16) (_hδv_e:δ_v≤ε / 16) (V:Fin (M+2) → E) (hV:∀ k:Fin (M+2),‖V k - γ (t₀+(k.val:ℝ)*h)‖≤δ_v)
  {ρ:ℝ} (hρ:0<ρ) (hρ_le:ρ≤h/4) {t:ℝ} (ht:t∈Icc t₀ t₁) :
  ‖_r M t₀ h ρ V t - γ t‖<ε ∧
  ‖deriv (_r M t₀ h ρ V) t-deriv γ t‖<ε:=by
 have b4:2*ρ≤h:=by linarith
 set u:Fin (M+1) → E:=fun k=>h⁻¹•(V k.succ-V k.castSucc);have i:∀ k:Fin (M+2),t₀+(k.val:ℝ)*h∈Icc t₀ t₁:=fun k=>by
  have c9:(k.val:ℝ)≤((M+1:ℕ):ℝ):=by exact_mod_cast (Nat.lt_succ_iff.mp k.isLt)
  exact⟨by nlinarith[Nat.cast_nonneg (α:=ℝ) k.val],by nlinarith⟩
 have e:∀(k:Fin (M+1)) (s:ℝ),s∈Icc t₀ t₁ →
   |s-(t₀+(k.val:ℝ)*h)|≤2*h→‖u k-deriv γ s‖<ε / 2:=by
  intro k s hs d4;set tk:=t₀+(k.val:ℝ)*h;set o:=t₀+((k.val+1:ℕ):ℝ)*h;have h7:o-tk=h:=by dsimp[tk,o];push_cast;ring
  let g:ℝ → E:=fun r=>γ r-r•deriv γ s;have a4:∀ r∈Icc tk o,HasDerivAt g (deriv γ r-deriv γ s) r:=fun r _=>by
   have h1:=(hγ_diff r).hasDerivAt;have h2:HasDerivAt (fun r:ℝ=>r•deriv γ s) ((1:ℝ)•deriv γ s) r :=(hasDerivAt_id r).smul_const (deriv γ s);simpa[g,one_smul] using h1.fun_sub h2
  have a3:∀ r∈Icc tk o,‖deriv γ r-deriv γ s‖≤ε / 4:=fun r hr=>by
   have b3:r∈Icc t₀ t₁ :=⟨le_trans (i k.castSucc).1 hr.1,le_trans hr.2 (i k.succ).2⟩;have d2:dist r s<δ_uc:=by
    rw[dist_eq];have h1:|r-tk|≤h:=by rw[abs_le];constructor <;> linarith[hr.1,hr.2,h7]
    have h2:|r-s|≤|r-tk|+|tk-s|:=by
     calc |r-s|=|(r-tk)+(tk-s)|:=by ring_nf
      _ ≤ |r-tk|+|tk-s|:=abs_add_le _ _
    rw[abs_sub_comm tk s] at h2;linarith
   rw[← dist_eq_norm];exact (hδ_uc r b3 s hs d2).le
  have c4:‖g o-g tk‖≤(ε / 4)*‖o-tk‖ :=
   Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f:=g)
    (f':=fun r=>deriv γ r-deriv γ s)
    (fun r hr=>(a4 r hr).hasDerivWithinAt) a3 (convex_Icc tk o)
    ⟨le_rfl,by linarith⟩ ⟨by linarith,le_rfl⟩
  have c6:‖(γ o - γ tk)-h•deriv γ s‖≤(ε / 4)*h:=by
   have d3:g o-g tk=(γ o - γ tk)-h•deriv γ s:=by dsimp[g];rw[← h7,sub_smul];abel
   rw[← d3];simpa[norm_eq_abs,h7,abs_of_pos hh_pos] using c4
  have a9:‖(V k.succ-V k.castSucc)-h•deriv γ s‖≤2*δ_v+(ε / 4)*h:=by
   have b0:(V k.succ-V k.castSucc)-h•deriv γ s =
     (V k.succ - γ o)-(V k.castSucc - γ tk)+((γ o - γ tk)-h•deriv γ s):=by abel
   rw[b0];have h1:=norm_add_le ((V k.succ - γ o)-(V k.castSucc - γ tk)) ((γ o - γ tk)-h•deriv γ s);have h2:=norm_sub_le (V k.succ - γ o) (V k.castSucc - γ tk);have d5:‖V k.succ - γ o‖≤δ_v:=hV k.succ;have b9:‖V k.castSucc - γ tk‖≤δ_v:=hV k.castSucc;linarith
  have b5:u k-deriv γ s=h⁻¹•((V k.succ-V k.castSucc)-h•deriv γ s):=by dsimp only[u];rw[smul_sub h⁻¹ (V k.succ-V k.castSucc),smul_smul,inv_mul_cancel₀ hh_pos.ne',one_smul]
  rw[b5,norm_smul,norm_eq_abs,abs_of_pos (inv_pos.mpr hh_pos)];have h1:h⁻¹*(2*δ_v+(ε / 4)*h)=2*δ_v/h+ε / 4:=by field_simp[hh_pos.ne']
  have h3:2*δ_v/h≤ε / 8:=by rw[div_le_iff₀ hh_pos];linarith
  calc h⁻¹*‖(V k.succ-V k.castSucc)-h•deriv γ s‖
        ≤ h⁻¹*(2*δ_v+(ε / 4)*h):=mul_le_mul_of_nonneg_left a9 (inv_nonneg.mpr hh_pos.le)
   _ = 2*δ_v/h+ε / 4:=h1
   _ < ε / 2:=by linarith
 have l:∀ k:Fin (M+1),‖u k‖≤C₁+ε / 2:=fun k=>by
  have h1:=e k (t₀+(k.val:ℝ)*h) (i k.castSucc) (by simp;positivity)
  have h2:=hC₁_le (t₀+(k.val:ℝ)*h) (i k.castSucc);have d6:‖u k‖≤‖u k-deriv γ (t₀+(k.val:ℝ)*h)‖+‖deriv γ (t₀+(k.val:ℝ)*h)‖:=by
   calc ‖u k‖=‖(u k-deriv γ (t₀+(k.val:ℝ)*h))+deriv γ (t₀+(k.val:ℝ)*h)‖:=by abel_nf
    _ ≤ _:=norm_add_le _ _
  linarith
 have b7:∃ k:Fin (M+1),t∈Icc (t₀+(k.val:ℝ)*h) (t₀+((k.val+1:ℕ):ℝ)*h):=by
  have c1:0≤(t-t₀)/h:=div_nonneg (by linarith[ht.1]) hh_pos.le;set n:=min M ⌊(t-t₀)/h⌋₊;refine⟨⟨n,by omega⟩,?_,?_⟩
  ·have h1:(n:ℝ)≤(t-t₀)/h:=by
    have:(n:ℝ)≤(⌊(t-t₀)/h⌋₊:ℝ):=by exact_mod_cast min_le_right M _
    exact le_trans this (Nat.floor_le c1)
   have:=(le_div_iff₀ hh_pos).mp h1
   linarith
  ·by_cases a5 : ⌊(t-t₀)/h⌋₊<M
   ·have hn:n=⌊(t-t₀)/h⌋₊:=min_eq_right a5.le
    have h1:(t-t₀)/h<((n+1:ℕ):ℝ):=by push_cast;rw[hn];exact Nat.lt_floor_add_one _
    have:=(div_lt_iff₀ hh_pos).mp h1
    linarith
   ·have hn:n=M:=min_eq_left (not_lt.mp a5)
    dsimp only;rw[hn];linarith[ht.2,hh_mul]
 obtain⟨k,d0,h6⟩:=b7;have h4:∀ s₁∈Icc t₀ t₁,∀ s₂∈Icc t₀ t₁,‖γ s₁ - γ s₂‖≤C₁*|s₁ - s₂|:=fun s₁ hs₁ s₂ hs₂=>by
  have:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f:=γ) (f':=deriv γ)
   (fun r _=>(hγ_diff r).hasDerivAt.hasDerivWithinAt) hC₁_le (convex_Icc t₀ t₁) hs₂ hs₁
  simpa[norm_eq_abs] using this
 have c7:h*(C₁+ε / 2)+C₁*h<ε / 2:=by nlinarith
 by_cases c3 : 0<k.val∧t≤t₀+(k.val:ℝ)*h+ρ
 ·set j:Fin M:=⟨k.val-1,by omega⟩
  have v:j.val+1=k.val:=by dsimp[j];omega
  have a7:t∈Icc (t₀+((j.val+1:ℕ):ℝ)*h - ρ) (t₀+((j.val+1:ℕ):ℝ)*h+ρ):=by rw[v];exact⟨by linarith,c3.2⟩
  obtain⟨q,h5⟩:=_ab hh_pos hρ b4 V j a7;have a1:V j.castSucc.succ=V k.castSucc:=by congr 1;apply Fin.ext;simp[j];omega
  constructor
  ·rw[a1] at q
   have h1:‖_r M t₀ h ρ V t - γ t‖ ≤‖_r M t₀ h ρ V t-V k.castSucc‖+‖V k.castSucc - γ (t₀+(k.val:ℝ)*h)‖ +
     ‖γ (t₀+(k.val:ℝ)*h) - γ t‖:=by
    calc ‖_r M t₀ h ρ V t - γ t‖
          = ‖(_r M t₀ h ρ V t-V k.castSucc)+(V k.castSucc - γ (t₀+(k.val:ℝ)*h)) +
          (γ (t₀+(k.val:ℝ)*h) - γ t)‖:=by abel_nf
     _ ≤ ‖(_r M t₀ h ρ V t-V k.castSucc)+(V k.castSucc - γ (t₀+(k.val:ℝ)*h))‖ +
          ‖γ (t₀+(k.val:ℝ)*h) - γ t‖:=norm_add_le _ _
     _ ≤ _:=add_le_add (norm_add_le _ _) le_rfl
   have h9:=h4 (t₀+(k.val:ℝ)*h) (i k.castSucc) t ht;have a0:|t₀+(k.val:ℝ)*h-t|≤ρ:=by rw[abs_le];constructor <;> linarith
   have a2:‖γ (t₀+(k.val:ℝ)*h) - γ t‖≤C₁*h :=le_trans h9 (mul_le_mul_of_nonneg_left (le_trans a0 (by linarith)) hC₁_nn);have b9:‖V k.castSucc - γ (t₀+(k.val:ℝ)*h)‖≤δ_v:=hV k.castSucc;have a6:ρ*(‖u j.castSucc‖+‖u j.succ‖)≤h*(C₁+ε / 2):=by
    have a8:‖u j.castSucc‖+‖u j.succ‖≤2*(C₁+ε / 2):=(by linarith[l j.castSucc,l j.succ]);have h1':ρ*(‖u j.castSucc‖+‖u j.succ‖)≤(h/4)*(2*(C₁+ε / 2)) :=mul_le_mul hρ_le a8 (by positivity) (by positivity);nlinarith
   have hval_c':‖_r M t₀ h ρ V t-V k.castSucc‖≤h*(C₁+ε / 2):=le_trans q a6;linarith
  ·rw[h5]
   have h8:=_G ((t-(t₀+((j.val+1:ℕ):ℝ)*h)+ρ)/(2*ρ));have c2:|t-(t₀+(j.castSucc.val:ℝ)*h)|≤2*h:=by
    have:(j.castSucc.val:ℝ)+1=(k.val:ℝ):=by exact_mod_cast v
    rw[abs_le];constructor <;> nlinarith
   have c0:|t-(t₀+(j.succ.val:ℝ)*h)|≤2*h:=by
    have:(j.succ.val:ℝ)=(k.val:ℝ):=by exact_mod_cast v
    rw[abs_le];constructor <;> nlinarith
   exact lt_trans (_by h8.1 h8.2 (e j.castSucc t ht c2) (e j.succ t ht c0)) (by linarith)
 ·by_cases b6 : k.val<M∧t₀+((k.val+1:ℕ):ℝ)*h - ρ≤t
  ·set j:Fin M:=⟨k.val,b6.1⟩
   have a7:t∈Icc (t₀+((j.val+1:ℕ):ℝ)*h - ρ) (t₀+((j.val+1:ℕ):ℝ)*h+ρ) :=⟨b6.2,by linarith⟩;obtain⟨q,h5⟩:=_ab hh_pos hρ b4 V j a7;have a1:V j.castSucc.succ=V k.succ:=rfl;constructor
   ·rw[a1] at q
    have h1:‖_r M t₀ h ρ V t - γ t‖ ≤‖_r M t₀ h ρ V t-V k.succ‖+‖V k.succ - γ (t₀+((k.val+1:ℕ):ℝ)*h)‖ +
      ‖γ (t₀+((k.val+1:ℕ):ℝ)*h) - γ t‖:=by
     calc ‖_r M t₀ h ρ V t - γ t‖
           = ‖(_r M t₀ h ρ V t-V k.succ)+(V k.succ - γ (t₀+((k.val+1:ℕ):ℝ)*h)) +
           (γ (t₀+((k.val+1:ℕ):ℝ)*h) - γ t)‖:=by abel_nf
      _ ≤ ‖(_r M t₀ h ρ V t-V k.succ)+(V k.succ - γ (t₀+((k.val+1:ℕ):ℝ)*h))‖ +
           ‖γ (t₀+((k.val+1:ℕ):ℝ)*h) - γ t‖:=norm_add_le _ _
      _ ≤ _:=add_le_add (norm_add_le _ _) le_rfl
    have h9:=h4 (t₀+((k.val+1:ℕ):ℝ)*h) (i k.succ) t ht;have a0:|t₀+((k.val+1:ℕ):ℝ)*h-t|≤ρ:=by rw[abs_le];constructor <;> linarith
    have a2:‖γ (t₀+((k.val+1:ℕ):ℝ)*h) - γ t‖≤C₁*h :=le_trans h9 (mul_le_mul_of_nonneg_left (le_trans a0 (by linarith)) hC₁_nn);have b9:‖V k.succ - γ (t₀+((k.val+1:ℕ):ℝ)*h)‖≤δ_v:=hV k.succ;have a6:ρ*(‖u j.castSucc‖+‖u j.succ‖)≤h*(C₁+ε / 2):=by
     have a8:‖u j.castSucc‖+‖u j.succ‖≤2*(C₁+ε / 2):=(by linarith[l j.castSucc,l j.succ]);have h1':ρ*(‖u j.castSucc‖+‖u j.succ‖)≤(h/4)*(2*(C₁+ε / 2)) :=mul_le_mul hρ_le a8 (by positivity) (by positivity);nlinarith
    have hval_c':‖_r M t₀ h ρ V t-V k.succ‖≤h*(C₁+ε / 2):=le_trans q a6;linarith
   ·rw[h5]
    have h8:=_G ((t-(t₀+((j.val+1:ℕ):ℝ)*h)+ρ)/(2*ρ));have c2:|t-(t₀+(j.castSucc.val:ℝ)*h)|≤2*h:=by
     have b8:(j.castSucc.val:ℝ)=(k.val:ℝ):=rfl;rw[b8,abs_le];push_cast at h6;constructor <;> linarith
    have c0:|t-(t₀+(j.succ.val:ℝ)*h)|≤2*h:=by
     have b8:(j.succ.val:ℝ)=(k.val:ℝ)+1:=(by simp[j]);rw[b8,abs_le];push_cast at h6;constructor <;> linarith
    exact lt_trans (_by h8.1 h8.2 (e j.castSucc t ht c2) (e j.succ t ht c0)) (by linarith)
  ·have c8:k.val=0∨t₀+(k.val:ℝ)*h+ρ≤t:=by
    by_cases h0 : k.val=0
    ·exact Or.inl h0
    ·right;by_contra a5;push Not at a5;exact c3 ⟨by omega,a5.le⟩
   have d1:k.val=M∨t≤t₀+((k.val+1:ℕ):ℝ)*h - ρ:=by
    by_cases hm : k.val=M
    ·exact Or.inl hm
    ·right;by_contra c5;push Not at c5;exact b6 ⟨by omega,c5.le⟩
   obtain⟨b2,b1⟩:=_U hh_pos hρ b4 V k c8 d1;constructor
   ·rw[b2]
    have h1:‖V k.castSucc+(t-(t₀+(k.val:ℝ)*h))•u k - γ t‖ ≤‖V k.castSucc - γ (t₀+(k.val:ℝ)*h)‖+‖(t-(t₀+(k.val:ℝ)*h))•u k‖ +
      ‖γ (t₀+(k.val:ℝ)*h) - γ t‖:=by
     calc ‖V k.castSucc+(t-(t₀+(k.val:ℝ)*h))•u k - γ t‖
           = ‖(V k.castSucc - γ (t₀+(k.val:ℝ)*h))+(t-(t₀+(k.val:ℝ)*h))•u k +
           (γ (t₀+(k.val:ℝ)*h) - γ t)‖:=by abel_nf
      _ ≤ ‖(V k.castSucc - γ (t₀+(k.val:ℝ)*h))+(t-(t₀+(k.val:ℝ)*h))•u k‖ +
           ‖γ (t₀+(k.val:ℝ)*h) - γ t‖:=norm_add_le _ _
      _ ≤ _:=add_le_add (norm_add_le _ _) le_rfl
    have w:0≤t-(t₀+(k.val:ℝ)*h)∧t-(t₀+(k.val:ℝ)*h)≤h:=by push_cast at h6;exact⟨by linarith,by linarith⟩
    have h9:=h4 (t₀+(k.val:ℝ)*h) (i k.castSucc) t ht;have a0:|t₀+(k.val:ℝ)*h-t|≤h:=by rw[abs_le];constructor <;> linarith[w.1,w.2]
    have a2:‖γ (t₀+(k.val:ℝ)*h) - γ t‖≤C₁*h :=le_trans h9 (mul_le_mul_of_nonneg_left a0 hC₁_nn);have d7:‖(t-(t₀+(k.val:ℝ)*h))•u k‖≤h*(C₁+ε / 2):=by
     rw[norm_smul,norm_eq_abs,abs_of_nonneg w.1];exact mul_le_mul w.2 (l k) (norm_nonneg _) hh_pos.le
    have b9:‖V k.castSucc - γ (t₀+(k.val:ℝ)*h)‖≤δ_v:=hV k.castSucc;linarith
   ·rw[b1]
    have hd:|t-(t₀+(k.val:ℝ)*h)|≤2*h:=by push_cast at h6;rw[abs_le];constructor <;> linarith
    linarith[e k t ht hd]
lemma _ct {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {γ:ℝ → E} (hγ:ContDiff ℝ ∞ γ) {t₀ t₁:ℝ} (ht01:t₀<t₁) {ε:ℝ} (hε:0<ε) :
  ∃(M:ℕ) (δ_v:ℝ),4≤M∧0<δ_v ∧
   let h:=(t₁ - t₀)/((M+1:ℕ):ℝ);h<ε ∧
   ∀(V:Fin (M+2) → E),(∀ k:Fin (M+2),‖V k - γ (t₀+(k.val:ℝ)*h)‖≤δ_v) →
    ∀ ρ:ℝ,0<ρ→ρ≤h/4 →
     ∀ t∈Icc t₀ t₁,‖_r M t₀ h ρ V t - γ t‖<ε ∧
      ‖deriv (_r M t₀ h ρ V) t-deriv γ t‖<ε:=by
 have v:Differentiable ℝ γ:=hγ.differentiable (by decide);have l:Continuous (deriv γ):=by
  have hf:ContDiff ℝ 0 (fderiv ℝ γ):=hγ.fderiv_right (m:=0) (by decide);exact hf.continuous.clm_apply continuous_const
 have j:IsCompact (Icc t₀ t₁):=isCompact_Icc;have u:(Icc t₀ t₁).Nonempty:=⟨t₀,le_rfl,ht01.le⟩;obtain⟨t_max,-,w⟩:=j.exists_isMaxOn u l.norm.continuousOn;set C₁:ℝ:=‖deriv γ t_max‖;have h5:0≤C₁:=norm_nonneg _;have h4:∀ s∈Icc t₀ t₁,‖deriv γ s‖≤C₁:=fun s hs=>w hs;have a0:UniformContinuousOn (deriv γ) (Icc t₀ t₁) :=j.uniformContinuousOn_of_continuous l.continuousOn;rw[Metric.uniformContinuousOn_iff] at a0;obtain⟨δ_uc,h7,h6⟩:=a0 (ε / 4) (by positivity);set h_bound:ℝ:=min (δ_uc/4) (ε / (8*(C₁+ε+1)));have i:0<h_bound:=lt_min (by positivity) (by positivity);obtain⟨M₀,a2⟩:=exists_nat_gt ((t₁ - t₀)/h_bound);set M:ℕ:=max 4 M₀;have a1:4≤M:=le_max_left _ _;set h:ℝ:=(t₁ - t₀)/((M+1:ℕ):ℝ);have e:(0:ℝ)<((M+1:ℕ):ℝ):=by positivity
 have h3:0<h:=div_pos (by linarith) e;have h0:((M+1:ℕ):ℝ)*h=t₁ - t₀:=mul_div_cancel₀ _ e.ne';have o:h<h_bound:=by
  rw[div_lt_iff₀ e];have h1:(t₁ - t₀)/h_bound<((M+1:ℕ):ℝ):=by
   have:(M₀:ℝ)≤(M:ℝ):=by exact_mod_cast le_max_right 4 M₀
   push_cast;linarith
  have:=(div_lt_iff₀ i).mp h1
  linarith
 have h8:3*h<δ_uc:=by
  have:h_bound≤δ_uc/4:=min_le_left _ _
  linarith
 have h2:4*(C₁+ε+1)*h<ε / 2:=by
  have:h_bound≤ε / (8*(C₁+ε+1)):=min_le_right _ _
  have h9:0<8*(C₁+ε+1):=by positivity
  have h1:h*(8*(C₁+ε+1))<ε:=by
   have:=(lt_div_iff₀ h9).mp (lt_of_lt_of_le o this)
   linarith
  linarith
 have q:h<ε:=by nlinarith
 set δ_v:ℝ:=min (h*ε / 16) (ε / 16);have r:0<δ_v:=lt_min (by positivity) (by positivity);exact⟨M,δ_v,a1,r,q,fun V hV ρ hρ hρ_le t ht =>
  _c1 v hε h5 h3 h0 h4 h6 h8 h2
   (min_le_left _ _) (min_le_right _ _) V hV hρ hρ_le ht⟩
lemma _cq {L:Knot} (hL:IsSmoothKnot L) :
  ∃ ε:ℝ,0<ε∧∀ L':Knot,ContDiff ℝ ∞ (lift L') →(∀ t:ℝ,‖lift L' t-lift L t‖<ε) →(∀ t:ℝ,‖deriv (lift L') t-deriv (lift L) t‖<ε) →
   IsSmoothKnot L':=by
 have h4:Continuous (deriv (lift L)):=by
  have hf:ContDiff ℝ 0 (fderiv ℝ (lift L)):=hL.2.1.fderiv_right (m:=0) (by decide);exact hf.continuous.clm_apply continuous_const
 obtain⟨t_min,-,b2⟩:=isCompact_Icc.exists_isMinOn (⟨0,by linarith[pi_pos],pi_pos.le⟩:(Icc (-π) π).Nonempty) h4.norm.continuousOn;set m₁:ℝ:=‖deriv (lift L) t_min‖;have b9:0 < m₁:=norm_pos_iff.mpr (hL.2.2 t_min);have o:∀(K':Knot) (r:ℝ) (k:ℤ),lift K' (r+(k:ℝ)*(2*π))=lift K' r:=by intro K' r k;simp[lift,Circle.periodic_exp.int_mul k r]
 have h6:∀(K':Knot) (r:ℝ) (k:ℤ),
   deriv (lift K') (r+(k:ℝ)*(2*π))=deriv (lift K') r:=by
  intro K' r k;have b8:(fun s=>lift K' (s+(k:ℝ)*(2*π)))=lift K' :=
   funext fun s=>o K' s k
  have a5:=deriv_comp_add_const (lift K') ((k:ℝ)*(2*π)) r;rw[b8] at a5;exact a5.symm
 have h5:∀ t:ℝ,m₁≤‖deriv (lift L) t‖:=by
  intro t;set s:=Complex.arg (exp t:ℂ);have hs:s∈Icc (-π) π:=⟨(neg_pi_lt_arg _).le,arg_le_pi _⟩;have a6:exp t=exp s:=(exp_arg (exp t)).symm;obtain⟨k,hk⟩:=exp_eq_exp.mp a6;have a0:t=s+(k:ℝ)*(2*π):=by
   have:t-s=(k:ℝ)*(2*π):=by linarith
   linarith
  rw[a0,h6 L s k];exact b2 hs
 have c6:UniformContinuousOn (deriv (lift L)) (Icc (-2*π) (2*π)) :=isCompact_Icc.uniformContinuousOn_of_continuous h4.continuousOn;rw[Metric.uniformContinuousOn_iff] at c6;obtain⟨δ₀,c1,d3⟩:=c6 (m₁ / 4) (by positivity);set δ:ℝ:=min (δ₀ / 2) (π / 4);have c8:0<δ:=lt_min (by positivity) (by positivity);have d4:δ≤π / 4:=min_le_right _ _;have b5:∀ s₁∈Icc (-2*π) (2*π),∀ s₂∈Icc (-2*π) (2*π),
   |s₁ - s₂|≤δ→‖deriv (lift L) s₁ - deriv (lift L) s₂‖ < m₁ / 4:=fun s₁ hs₁ s₂ hs₂ hle=>by
  rw[← dist_eq_norm];apply d3 s₁ hs₁ s₂ hs₂
  rw[dist_eq];have:δ≤δ₀ / 2:=min_le_left _ _
  linarith
 let K_far:Set (ℝ × ℝ) :=
  {q:ℝ × ℝ | q.1∈Icc (-π) π∧q.2∈Icc (-π) π ∧
   δ≤|q.1-q.2|∧|q.1-q.2|≤2*π - δ}
 have h3:IsCompact K_far:=by
  have a8:IsClosed K_far:=by
   have d0:IsClosed {q:ℝ × ℝ | q.1∈Icc (-π) π}:=isClosed_Icc.preimage continuous_fst;have d5:IsClosed {q:ℝ × ℝ | q.2∈Icc (-π) π}:=isClosed_Icc.preimage continuous_snd;have d8:IsClosed {q:ℝ × ℝ | δ≤|q.1-q.2|} :=isClosed_le continuous_const (continuous_fst.sub continuous_snd).abs;have d6:IsClosed {q:ℝ × ℝ | |q.1-q.2|≤2*π - δ} :=isClosed_le (continuous_fst.sub continuous_snd).abs continuous_const;exact d0.inter (d5.inter (d8.inter d6))
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset a8 fun q hq=>⟨hq.1,hq.2.1⟩
 have h7:K_far.Nonempty:=by
  refine⟨(0,π),⟨by linarith[pi_pos],pi_pos.le⟩,⟨by linarith[pi_pos],le_rfl⟩,?_,?_⟩
  ·rw[zero_sub,abs_neg,abs_of_pos pi_pos];linarith
  ·rw[zero_sub,abs_neg,abs_of_pos pi_pos];linarith
 have h8:Continuous (fun q:ℝ × ℝ=>‖lift L q.1-lift L q.2‖) :=((hL.2.1.continuous.comp continuous_fst).sub (hL.2.1.continuous.comp continuous_snd)).norm;obtain⟨q_min,w,h9⟩:=h3.exists_isMinOn h7 h8.continuousOn;set m₀:ℝ:=‖lift L q_min.1-lift L q_min.2‖;have c4:0 < m₀:=by
  apply norm_pos_iff.mpr
  intro h0;have b8:L (exp q_min.1)=L (exp q_min.2):=Subtype.ext (sub_eq_zero.mp h0);have a6:exp q_min.1=exp q_min.2:=hL.1 b8;obtain⟨k,hk⟩:=exp_eq_exp.mp a6;have b7:|q_min.1-q_min.2|=|(k:ℝ)| * (2*π):=by
   have:q_min.1-q_min.2=(k:ℝ)*(2*π):=by linarith
   rw[this,abs_mul,abs_of_pos (by positivity:(0:ℝ)<2*π)]
  have d1:=w.2.2.1;have d7:=w.2.2.2;rw[b7] at d1 d7;have b0:0 < |(k:ℝ)|:=by nlinarith[pi_pos]
  have c7:|(k:ℝ)| < 1:=by nlinarith[pi_pos]
  have b1:k≠0:=by intro h;simp[h] at b0
  have e2:(1:ℝ)≤|(k:ℝ)|:=by
   have:1≤|k|:=Int.one_le_abs b1
   exact_mod_cast this
  linarith
 set ε:ℝ:=min (m₁ / 4) (m₀ / 3);have hε_pos:0<ε:=lt_min (by positivity) (by positivity);refine⟨ε,hε_pos,fun L' hL'_cd hC0 hC1=>?_⟩
 have d9:ε ≤ m₁ / 4:=min_le_left _ _;have e0:ε ≤ m₀ / 3:=min_le_right _ _;refine⟨?_,hL'_cd,?_⟩
 ·
  intro z₁ z₂ d2;set u:=Complex.arg (z₁:ℂ);set t₂:=Complex.arg (z₂:ℂ);have a9:exp u=z₁:=exp_arg z₁;have b4:exp t₂=z₂:=exp_arg z₂;have e:u∈Icc (-π) π:=⟨(neg_pi_lt_arg _).le,arg_le_pi _⟩;have i:t₂∈Icc (-π) π:=⟨(neg_pi_lt_arg _).le,arg_le_pi _⟩;have l:∀ s₁ s₂:ℝ,s₁∈Icc (-2*π) (2*π) →s₂∈Icc (-2*π) (2*π)→|s₁ - s₂|≤δ →
    lift L' s₁=lift L' s₂ → s₁=s₂:=by
   intro s₁ s₂ hs₁ hs₂ v j;let g:ℝ→ℂ × ℂ:=fun r=>lift L' r-r•deriv (lift L) s₁;have a4:∀ r∈Icc (min s₁ s₂) (max s₁ s₂),
     HasDerivAt g (deriv (lift L') r-deriv (lift L) s₁) r:=fun r _=>by
    have h1:=(hL'_cd.differentiable (by decide) r).hasDerivAt;have h2:HasDerivAt (fun r:ℝ=>r•deriv (lift L) s₁) ((1:ℝ)•deriv (lift L) s₁) r :=(hasDerivAt_id r).smul_const (deriv (lift L) s₁);simpa[g,one_smul] using h1.fun_sub h2
   have a2:∀ r∈Icc (min s₁ s₂) (max s₁ s₂),
     ‖deriv (lift L') r-deriv (lift L) s₁‖ ≤ m₁ / 2:=fun r hr=>by
    have b3:r∈Icc (-2*π) (2*π) :=⟨le_trans (le_min hs₁.1 hs₂.1) hr.1,le_trans hr.2 (max_le hs₁.2 hs₂.2)⟩;have a7:|r-s₁|≤δ:=by
     rw[abs_le];rcases le_total s₁ s₂ with hle | hle
     ·rw[min_eq_left hle,max_eq_right hle] at hr
      rw[abs_of_nonpos (sub_nonpos.mpr hle)] at v;constructor <;> linarith[hr.1,hr.2]
     ·rw[min_eq_right hle,max_eq_left hle] at hr
      rw[abs_of_nonneg (sub_nonneg.mpr hle)] at v;constructor <;> linarith[hr.1,hr.2]
    have h1:=hC1 r;have h2:=b5 r b3 s₁ hs₁ a7;have c5:‖deriv (lift L') r-deriv (lift L) s₁‖ ≤
      ‖deriv (lift L') r-deriv (lift L) r‖+‖deriv (lift L) r-deriv (lift L) s₁‖:=by
     calc ‖deriv (lift L') r-deriv (lift L) s₁‖
           = ‖(deriv (lift L') r-deriv (lift L) r)+(deriv (lift L) r-deriv (lift L) s₁)‖:=by abel_nf
      _ ≤ _:=norm_add_le _ _
    linarith
   have c3:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f:=g)
    (f':=fun r=>deriv (lift L') r-deriv (lift L) s₁)
    (fun r hr=>(a4 r hr).hasDerivWithinAt) a2 (convex_Icc (min s₁ s₂) (max s₁ s₂))
    ⟨min_le_left _ _,le_max_left _ _⟩ ⟨min_le_right _ _,le_max_right _ _⟩
   have c2:g s₂ - g s₁=-((s₂ - s₁)•deriv (lift L) s₁):=by dsimp[g];rw[j,sub_smul];abel
   rw[c2,norm_neg,norm_smul,norm_eq_abs] at c3;have c9:m₁≤‖deriv (lift L) s₁‖:=h5 s₁;have b6:|s₂ - s₁|=0:=(by nlinarith[abs_nonneg (s₂ - s₁)]);linarith[abs_eq_zero.mp b6]
  have j:lift L' u=lift L' t₂:=by simp[lift,a9,b4,d2]
  by_cases h1 : |u-t₂|≤δ
  ·have a0:=l u t₂ ⟨by linarith[e.1],by linarith[e.2]⟩
    ⟨by linarith[i.1],by linarith[i.2]⟩ h1 j
   rw[← a9,← b4,a0]
  ·by_cases h2 : |u-t₂|≤2*π - δ
   ·exfalso
    have c0:(u,t₂)∈K_far:=⟨e,i,(not_le.mp h1).le,h2⟩;have e1:m₀≤‖lift L u-lift L t₂‖:=h9 c0;have c5:‖lift L u-lift L t₂‖≤‖lift L' u-lift L u‖+‖lift L' t₂ - lift L t₂‖:=by
     calc ‖lift L u-lift L t₂‖
           = ‖-(lift L' u-lift L u)+(lift L' t₂ - lift L t₂)‖:=by rw[j];abel_nf
      _ ≤ ‖-(lift L' u-lift L u)‖+‖lift L' t₂ - lift L t₂‖:=norm_add_le _ _
      _ = ‖lift L' u-lift L u‖+‖lift L' t₂ - lift L t₂‖:=by rw[norm_neg]
    linarith[hC0 u,hC0 t₂]
   ·push Not at h2
    rcases le_or_gt u t₂ with hle | hgt
    ·
     have a3:u+2*π∈Icc (-2*π) (2*π) :=⟨by linarith[e.1,pi_pos],by linarith[e.2,i.2,abs_of_nonpos (sub_nonpos.mpr hle)]⟩;have v:|(u+2*π)-t₂|≤δ:=by
      rw[abs_of_nonpos (sub_nonpos.mpr hle)] at h2;rw[abs_le];constructor <;> linarith[e.1,i.2]
     have hlift':lift L' (u+2*π)=lift L' t₂:=by
      have:=o L' u 1;simp only[Int.cast_one,one_mul] at this
      rw[this,j]
     have heq':=l (u+2*π) t₂ a3 ⟨by linarith[i.1],by linarith[i.2]⟩ v hlift';rw[← a9,← b4,← heq',Circle.exp_add,exp_two_pi,mul_one]
    ·
     have a1:t₂+2*π∈Icc (-2*π) (2*π) :=⟨by linarith[i.1,pi_pos],by linarith[e.2,i.2,abs_of_pos (sub_pos.mpr hgt)]⟩;have v:|u-(t₂+2*π)|≤δ:=by
      rw[abs_of_pos (sub_pos.mpr hgt)] at h2;rw[abs_le];constructor <;> linarith[e.2,i.1]
     have hlift':lift L' u=lift L' (t₂+2*π):=by
      have:=o L' t₂ 1;simp only[Int.cast_one,one_mul] at this
      rw[this,j]
     have heq':=l u (t₂+2*π) ⟨by linarith[e.1],by linarith[e.2]⟩ a1 v hlift';rw[← a9,← b4,heq',Circle.exp_add,exp_two_pi,mul_one]
 ·
  intro t h0;have h1:=h5 t;have h2:=hC1 t;rw[h0,zero_sub,norm_neg] at h2;linarith
lemma _cm {R A B C₁ ε:ℝ} (hR0:0≤R) (hR1:R<1) (hAB:A≤B) (hC₁:0≤C₁) (hε:0<ε) :
  ∃ δ:ℝ,0<δ∧δ≤(1-R)/2 ∧
   ∀(f g:ℝ→ℂ × ℝ) (t:ℝ),DifferentiableAt ℝ f t → DifferentiableAt ℝ g t →‖(f t).1‖≤R→(f t).2∈Icc A B→‖deriv f t‖≤C₁ →‖g t-f t‖<δ→‖deriv g t-deriv f t‖<δ →‖_H (g t).1 (g t).2-_H (f t).1 (f t).2‖<ε ∧
    ‖deriv (fun r=>_H (g r).1 (g r).2) t-deriv (fun r=>_H (f r).1 (f r).2) t‖<ε:=by
 let F:ℂ × ℝ→ℂ × ℂ:=fun p=>_H p.1 p.2;set R':ℝ:=(1+R)/2;have a3:R'<1:=by dsimp[R'];linarith
 have b0:R<R':=by dsimp[R'];linarith
 let K_box:Set (ℂ × ℝ):=Metric.closedBall (0:ℂ) R' ×ˢ Icc (A-1) (B+1);have e:IsCompact K_box:=(isCompact_closedBall (0:ℂ) R').prod isCompact_Icc;have l:∀ p∈K_box,ContDiffAt ℝ ∞ F p:=fun p hp=>by
  have hn:‖p.1‖<1:=by
   have h1:‖p.1‖≤R':=(by simpa[Metric.mem_closedBall,dist_zero_right] using hp.1);linarith
  exact _ca hn p.2
 have o:ContinuousOn F K_box:=fun p hp=>(l p hp).continuousAt.continuousWithinAt;have j:ContinuousOn (fderiv ℝ F) K_box:=fun p hp =>
  ((l p hp).fderiv_right (m:=0) (by decide)).continuousAt.continuousWithinAt
 have h7:K_box.Nonempty:=⟨(0,A),
  by simp[Metric.mem_closedBall,show 0≤R' by linarith],⟨by linarith,by linarith⟩⟩
 obtain⟨p_max,-,h4⟩:=e.exists_isMaxOn h7 j.norm;set M_DF:ℝ:=‖fderiv ℝ F p_max‖;have h8:0≤M_DF:=norm_nonneg _;have h9:∀ p∈K_box,‖fderiv ℝ F p‖≤M_DF:=fun p hp=>h4 hp;have u:=e.uniformContinuousOn_of_continuous o;have q:=e.uniformContinuousOn_of_continuous j;rw[Metric.uniformContinuousOn_iff] at u q;obtain⟨δ₁,h0,b2⟩:=u ε hε;obtain⟨δ₂,w,a9⟩:=q (ε / (2*(C₁+1))) (by positivity);set δ:ℝ:=min ((1-R)/2) (min 1 (min δ₁ (min δ₂ (ε / (2*(M_DF+1))))));have h5:0<δ:=lt_min (by linarith) (lt_min zero_lt_one (lt_min h0 (lt_min w (by positivity))));refine⟨δ,h5,min_le_left _ _,?_⟩
 intro f g t hf hg b9 h6 hf' a0 hgf';have b6:δ≤(1-R)/2:=min_le_left _ _;have b7:δ≤1:=le_trans (min_le_right _ _) (min_le_left _ _);have b3:δ≤δ₁:=le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _));have b4:δ≤δ₂:=le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)));have a2:δ≤ε / (2*(M_DF+1)) :=le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)));have k:f t∈K_box:=by
  refine⟨?_,⟨by linarith[h6.1],by linarith[h6.2]⟩⟩
  simp only[Metric.mem_closedBall,dist_zero_right];linarith
 have i:g t∈K_box:=by
  have h1:‖(g t).1-(f t).1‖<δ:=lt_of_le_of_lt (norm_fst_le (g t-f t)) a0;have h2:|(g t).2-(f t).2| < δ:=by have:=norm_snd_le (g t-f t);simpa[norm_eq_abs] using lt_of_le_of_lt this a0
  refine⟨?_,?_⟩
  ·simp only[Metric.mem_closedBall,dist_zero_right]
   have a4:‖(g t).1‖≤‖(g t).1-(f t).1‖+‖(f t).1‖:=by
    calc ‖(g t).1‖=‖((g t).1-(f t).1)+(f t).1‖:=by abel_nf
     _ ≤ _:=norm_add_le _ _
   dsimp[R'];linarith
  ·rw[abs_lt] at h2
   exact⟨by linarith[h6.1],by linarith[h6.2]⟩
 constructor
 ·rw[← dist_eq_norm]
  exact b2 (g t) i (f t) k (by rw[dist_eq_norm];linarith)
 ·have b1:HasDerivAt (F ∘ f) (fderiv ℝ F (f t) (deriv f t)) t :=((l (f t) k).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t hf.hasDerivAt
  have a8:HasDerivAt (F ∘ g) (fderiv ℝ F (g t) (deriv g t)) t :=((l (g t) i).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t hg.hasDerivAt;have a1:deriv (fun r=>_H (f r).1 (f r).2) t=fderiv ℝ F (f t) (deriv f t):=b1.deriv;have a5:deriv (fun r=>_H (g r).1 (g r).2) t=fderiv ℝ F (g t) (deriv g t):=a8.deriv;rw[a5,a1];have h3:fderiv ℝ F (g t) (deriv g t)-fderiv ℝ F (f t) (deriv f t) =
    fderiv ℝ F (g t) (deriv g t-deriv f t)+(fderiv ℝ F (g t)-fderiv ℝ F (f t)) (deriv f t):=by
   simp[map_sub]
  rw[h3];have h1:‖fderiv ℝ F (g t) (deriv g t-deriv f t)‖≤M_DF*‖deriv g t-deriv f t‖ :=le_trans (ContinuousLinearMap.le_opNorm _ _) (mul_le_mul_of_nonneg_right (h9 (g t) i) (norm_nonneg _));have s:‖fderiv ℝ F (g t)-fderiv ℝ F (f t)‖<ε / (2*(C₁+1)):=by
   rw[← dist_eq_norm];exact a9 (g t) i (f t) k (by rw[dist_eq_norm];linarith)
  have h2:‖(fderiv ℝ F (g t)-fderiv ℝ F (f t)) (deriv f t)‖ ≤
    ‖fderiv ℝ F (g t)-fderiv ℝ F (f t)‖*C₁ :=
   le_trans (ContinuousLinearMap.le_opNorm _ _) (mul_le_mul_of_nonneg_left hf' (norm_nonneg _))
  have a6:M_DF*‖deriv g t-deriv f t‖<ε / 2:=by
   have b8:M_DF*‖deriv g t-deriv f t‖≤M_DF*δ :=mul_le_mul_of_nonneg_left hgf'.le h8;have b5:M_DF*δ<ε / 2:=by
    have v:0<2*(M_DF+1):=(by positivity);have h1':δ*(2*(M_DF+1))≤ε:=(le_div_iff₀ v).mp a2;nlinarith
   linarith
  have a7:‖fderiv ℝ F (g t)-fderiv ℝ F (f t)‖*C₁<ε / 2:=by
   have v:0<2*(C₁+1):=(by positivity);have h1':‖fderiv ℝ F (g t)-fderiv ℝ F (f t)‖*(2*(C₁+1))<ε :=(lt_div_iff₀ v).mp s;nlinarith[norm_nonneg (fderiv ℝ F (g t)-fderiv ℝ F (f t))]
  have a4:=norm_add_le (fderiv ℝ F (g t) (deriv g t-deriv f t)) ((fderiv ℝ F (g t)-fderiv ℝ F (f t)) (deriv f t));linarith
def _i (a b:ℂ):Set ℂ :=(fun s:ℝ=>a+(s:ℂ)*(b-a)) '' Icc (0:ℝ) 1
lemma _dc (a b:ℂ):IsCompact (_i a b) :=isCompact_Icc.image (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
lemma _dh (a b:ℂ):(_i a b).Nonempty :=⟨a,0,⟨le_rfl,zero_le_one⟩,by simp⟩
lemma _m {a b x:ℂ} (hx:x∈_i a b) :
  _t (x-a) (b-a)=0:=by
 obtain⟨s,-,rfl⟩:=hx;have e:a+(s:ℂ)*(b-a)-a=(s:ℂ)*(b-a):=by ring
 rw[e,_bn,_bs,mul_zero]
lemma _ax {a₁ b₁ a₂ b₂:ℂ} (hdet:_t (b₁ - a₁) (b₂ - a₂)≠0) :
  _i a₁ b₁∩_i a₂ b₂⊆{_J (a₁,b₁) (a₂,b₂)}:=by
 intro x ⟨e,i⟩;exact Set.mem_singleton_iff.mpr (_I hdet (_m e) (_m i))
lemma _ay {x a b:ℂ} (hx:x∉_i a b) :
  ∃ r:ℝ,0<r∧∀ z∈_i a b,r≤‖x-z‖:=by
 have j:ContinuousOn (fun z:ℂ=>‖x-z‖) (_i a b) :=(continuous_const.sub continuous_id).norm.continuousOn;obtain⟨z₀,i,e⟩:=(_dc a b).exists_isMinOn (_dh a b) j;refine⟨‖x-z₀‖,norm_pos_iff.mpr (sub_ne_zero.mpr fun h=>hx (h▸i)),e⟩
lemma _bg {M:ℕ} {t₀ h ρ:ℝ} (hh:0<h) (hρ:0<ρ) (h2ρ:2*ρ≤h) (V:Fin (M+2)→ℂ) (j:Fin (M+1)) {t:ℝ} (ht_lo:t₀+(j.val:ℝ)*h≤t) (ht_hi:t≤t₀+((j.val+1:ℕ):ℝ)*h) (hlo:j.val=0∨t₀+(j.val:ℝ)*h+ρ≤t) (hhi:j.val=M∨t≤t₀+((j.val+1:ℕ):ℝ)*h - ρ) :
  _r M t₀ h ρ V t∈_i (V j.castSucc) (V j.succ):=by
 have e:=(_U hh hρ h2ρ V j hlo hhi).1;refine⟨(t-(t₀+(j.val:ℝ)*h))/h,⟨div_nonneg (by linarith) hh.le,?_⟩,?_⟩
 ·rw[div_le_one hh];push_cast at ht_hi;linarith
 ·rw[e]
  have i:(t-(t₀+(j.val:ℝ)*h))•(h⁻¹•(V j.succ-V j.castSucc)) =
    (((t-(t₀+(j.val:ℝ)*h))/h:ℝ):ℂ)*(V j.succ-V j.castSucc):=by
   rw[smul_smul,real_smul,div_eq_mul_inv]
  exact i.symm▸rfl
noncomputable def _aq (A B δ t:ℝ):ℝ :=A+_k δ (t-A)-_k δ (t-B)
lemma _d7 (A B δ:ℝ):ContDiff ℝ ∞ (_aq A B δ):=by
 unfold _aq;exact (contDiff_const.add ((_b0 δ).comp (contDiff_id.sub contDiff_const))).sub ((_b0 δ).comp (contDiff_id.sub contDiff_const))
lemma _dp {A B δ t:ℝ} (hδ:0<δ) (hlo:A+δ≤t) (hhi:t≤B - δ) :
  _aq A B δ t=t:=by
 unfold _aq;rw[_ae hδ (by linarith),_a2 hδ (by linarith)];ring
lemma _de {A B δ t:ℝ} (hδ:0<δ) (hAB:A+2*δ≤B) :
  _aq A B δ t∈Icc A B:=by
 unfold _aq;have h1:=_a5 hδ (x:=t-A);have h2:=_a5 hδ (x:=t-B);have e:Continuous (fun s:ℝ=>_w ((s+δ)/(2*δ))) :=
  _K.continuous.comp ((continuous_id.add continuous_const).div_const _)
 have i:Monotone (_k δ):=by
  intro x y q;unfold _k;have l:=intervalIntegral.integral_add_adjacent_intervals (μ:=MeasureTheory.volume) (e.intervalIntegrable (-δ) x) (e.intervalIntegrable x y);have u:0≤∫ s in x..y,_w ((s+δ)/(2*δ)) :=intervalIntegral.integral_nonneg q fun s _=>(_G _).1;linarith
 have k:_k δ (t-B)≤_k δ (t-A):=i (by linarith);have r:_k δ (t-A)-_k δ (t-B)≤B-A:=by
  unfold _k;have l:=intervalIntegral.integral_add_adjacent_intervals (μ:=MeasureTheory.volume) (e.intervalIntegrable (-δ) (t-B)) (e.intervalIntegrable (t-B) (t-A));have j:(∫ s in (-δ)..(t-A),_w ((s+δ)/(2*δ))) - (∫ s in (-δ)..(t-B),_w ((s+δ)/(2*δ))) =
    ∫ s in (t-B)..(t-A),_w ((s+δ)/(2*δ)):=by linarith
  rw[j];have o:∫ s in (t-B)..(t-A),_w ((s+δ)/(2*δ))≤∫ _ in (t-B)..(t-A),(1:ℝ) :=
   intervalIntegral.integral_mono_on (by linarith)
    (e.intervalIntegrable (t-B) (t-A)) (continuous_const.intervalIntegrable _ _)
    fun s _=>(_G _).2
  simp only[intervalIntegral.integral_const,smul_eq_mul] at o
  linarith
 exact⟨by linarith,by linarith⟩
structure _b5 (pts:Finset ℂ) (segs:Finset (ℂ × ℂ)):Prop where
 hsegs:∀ e∈segs,e.1≠e.2∧e.1∈pts∧e.2∈pts
 hvert_off:∀ v∈pts,∀ e∈segs,v≠e.1 → v≠e.2 → v∉_i e.1 e.2
 hinc_nonpar:∀ e₁∈segs,∀ e₂∈segs,e₁≠e₂ →
  (e₁.1=e₂.1∨e₁.1=e₂.2∨e₁.2=e₂.1∨e₁.2=e₂.2) →
  _t (e₁.2-e₁.1) (e₂.2-e₂.1)≠0
 hinter_nonpar:∀ e₁∈segs,∀ e₂∈segs,e₁≠e₂ →
  Disjoint (_i e₁.1 e₁.2) (_i e₂.1 e₂.2) ∨
  _t (e₁.2-e₁.1) (e₂.2-e₂.1)≠0
 hno_triple:∀ e₁∈segs,∀ e₂∈segs,∀ e₃∈segs,
  e₁≠e₂ → e₁≠e₃ → e₂≠e₃→∀ x:ℂ,
  ¬(x∈_i e₁.1 e₁.2∧x∈_i e₂.1 e₂.2∧x∈_i e₃.1 e₃.2)
def _F (segs:Finset (ℂ × ℂ)) (a:ℂ):Prop :=∀ e₁∈segs,∀ e₂∈segs,e₁≠e₂→(a=e₁.1∨a=e₁.2)→¬(a=e₂.1∨a=e₂.2)
lemma _e1 {pts:Finset ℂ} {segs:Finset (ℂ × ℂ)} (hGP:_b5 pts segs) {a:ℂ} (ha_mem:a∈pts) (ha_deg:_F segs a) (v₀:ℂ) {r:ℝ} (hr:0<r) :
  ∃ q:ℂ,‖q-v₀‖<r∧q∉pts ∧
   _b5 (insert q pts) (insert (a,q) segs) ∧
   _F (insert (a,q) segs) q ∧
   (∀ u∈pts,u≠a→_F segs u→_F (insert (a,q) segs) u):=by
 classical
 obtain⟨q,a0,-,w,h5,h4,s,h6⟩ :=
  _as v₀ hr {a} pts segs (fun e he=>(hGP.hsegs e he).1)
 have j:q∉pts:=fun h=>h5 q h rfl;have a5:a≠q:=fun h=>j (h▸ha_mem);have a1:(a,q)∉segs:=fun h=>j (hGP.hsegs _ h).2.2;have i:∀ e∈segs,_t (q-a) (e.2-e.1)≠0:=fun e he =>
  h4 a (mem_singleton_self a) e he
 refine⟨q,a0,j,?_,?_,?_⟩
 ·refine⟨?_,?_,?_,?_,?_⟩
  ·intro e he
   rcases mem_insert.mp he with rfl | he_old
   ·exact⟨a5,mem_insert_of_mem ha_mem,mem_insert_self q pts⟩
   ·obtain⟨h1,h2,h3⟩:=hGP.hsegs e he_old
    exact⟨h1,mem_insert_of_mem h2,mem_insert_of_mem h3⟩
  ·intro v hv e he hv1 hv2 hmem
   rcases mem_insert.mp hv with rfl | hv_old
   ·rcases mem_insert.mp he with rfl | he_old
    ·exact hv2 rfl
    ·exact w e he_old (_m hmem)
   ·rcases mem_insert.mp he with rfl | he_old
    ·have hc:=_m hmem
     have hc':=s a (mem_singleton_self a) v hv_old hv1;rw[_C] at hc';exact hc' (by linarith)
    ·exact hGP.hvert_off v hv_old e he_old hv1 hv2 hmem
  ·intro e₁ he₁ e₂ he₂ hne hinc
   rcases mem_insert.mp he₁ with rfl | he₁_old
   ·rcases mem_insert.mp he₂ with rfl | he₂_old
    ·exact absurd rfl hne
    ·exact i e₂ he₂_old
   ·rcases mem_insert.mp he₂ with rfl | he₂_old
    ·rw[_C];exact neg_ne_zero.mpr (i e₁ he₁_old)
    ·exact hGP.hinc_nonpar e₁ he₁_old e₂ he₂_old hne hinc
  ·intro e₁ he₁ e₂ he₂ hne
   rcases mem_insert.mp he₁ with rfl | he₁_old
   ·rcases mem_insert.mp he₂ with rfl | he₂_old
    ·exact absurd rfl hne
    ·exact Or.inr (i e₂ he₂_old)
   ·rcases mem_insert.mp he₂ with rfl | he₂_old
    ·exact Or.inr (by rw[_C];exact neg_ne_zero.mpr (i e₁ he₁_old))
    ·exact hGP.hinter_nonpar e₁ he₁_old e₂ he₂_old hne
  ·intro e₁ he₁ e₂ he₂ e₃ he₃ h12 h13 h23 x ⟨hx1,hx2,hx3⟩
   have k:∀ f₁∈segs,∀ f₂∈segs,f₁≠f₂ →
     x∈_i a q → x∈_i f₁.1 f₁.2 → x∈_i f₂.1 f₂.2 → False:=by
    intro f₁ hf₁ f₂ hf₂ a4 a6 h9 h8;have h7:_t (f₁.2-f₁.1) (f₂.2-f₂.1)≠0:=by
     rcases hGP.hinter_nonpar f₁ hf₁ f₂ hf₂ a4 with hdisj | h7
     ·exact (disjoint_left.mp hdisj h9 h8).elim
     ·exact h7
    have a3:x=_J f₁ f₂ :=
     _I h7 (_m h9)
      (_m h8)
    have a2:x≠a:=by
     intro h0;subst h0;by_cases h1 : x=f₁.1∨x=f₁.2
     ·have h2:=ha_deg f₁ hf₁ f₂ hf₂ a4 h1
      push Not at h2
      exact hGP.hvert_off x ha_mem f₂ hf₂ h2.1 h2.2 h8
     ·push Not at h1
      exact hGP.hvert_off x ha_mem f₁ hf₁ h1.1 h1.2 h9
    have hc:=h6 a (mem_singleton_self a) f₁ hf₁ f₂ hf₂ h7 (a3▸a2);rw[← a3,_C] at hc;exact hc (by linarith[_m a6])
   rcases mem_insert.mp he₁ with rfl | he₁_old
   ·rcases mem_insert.mp he₂ with rfl | he₂_old
    ·exact h12 rfl
    ·rcases mem_insert.mp he₃ with rfl | he₃_old
     ·exact h13 rfl
     ·exact k e₂ he₂_old e₃ he₃_old h23 hx1 hx2 hx3
   ·rcases mem_insert.mp he₂ with rfl | he₂_old
    ·rcases mem_insert.mp he₃ with rfl | he₃_old
     ·exact h23 rfl
     ·exact k e₁ he₁_old e₃ he₃_old h13 hx2 hx1 hx3
    ·rcases mem_insert.mp he₃ with rfl | he₃_old
     ·exact k e₁ he₁_old e₂ he₂_old h12 hx3 hx1 hx2
     ·exact hGP.hno_triple e₁ he₁_old e₂ he₂_old e₃ he₃_old h12 h13 h23 x ⟨hx1,hx2,hx3⟩
 ·intro e₁ he₁ e₂ he₂ hne hq1 hq2
  have o:∀ e∈segs,¬(q=e.1∨q=e.2):=fun e he h=>by
   rcases h with rfl | rfl
   ·exact j (hGP.hsegs e he).2.1
   ·exact j (hGP.hsegs e he).2.2
  rcases mem_insert.mp he₁ with rfl | he₁_old
  ·rcases mem_insert.mp he₂ with rfl | he₂_old
   ·exact hne rfl
   ·exact o e₂ he₂_old hq2
  ·exact o e₁ he₁_old hq1
 ·intro u hu hua hu_deg e₁ he₁ e₂ he₂ hne hu1 hu2
  have l:¬(u=a∨u=q):=fun h=>by
   rcases h with rfl | rfl
   ·exact hua rfl
   ·exact j hu
  rcases mem_insert.mp he₁ with rfl | he₁_old
  ·exact l hu1
  ·rcases mem_insert.mp he₂ with rfl | he₂_old
   ·exact l hu2
   ·exact hu_deg e₁ he₁_old e₂ he₂_old hne hu1 hu2
lemma _e0 {pts:Finset ℂ} {segs:Finset (ℂ × ℂ)} (hGP:_b5 pts segs) {a b:ℂ} (ha_mem:a∈pts) (hb_mem:b∈pts) (hab:a≠b) (ha_deg:_F segs a) (hb_deg:_F segs b) (v₀:ℂ) {r:ℝ} (hr:0<r) :
  ∃ q:ℂ,‖q-v₀‖<r∧q∉pts ∧
   _b5 (insert q pts) (insert (q,b) (insert (a,q) segs)) ∧
   (∀ u∈pts,u≠a → u≠b→_F segs u →
    _F (insert (q,b) (insert (a,q) segs)) u):=by
 classical
 obtain⟨q,b0,b4,h6,a8,a0,h7,a3⟩ :=
  _as v₀ hr {a,b} pts segs (fun e he=>(hGP.hsegs e he).1)
 have h9:a∈({a,b}:Finset ℂ):=mem_insert_self a {b};have h8:b∈({a,b}:Finset ℂ):=mem_insert_of_mem (mem_singleton_self b);have l:q∉pts:=fun h=>a8 q h rfl;have b8:a≠q:=fun h=>l (h▸ha_mem);have b7:q≠b:=fun h=>l (h.symm▸hb_mem);have i:_t (q-a) (b-q)≠0:=by
  have h1:=b4 a h9 b h8 hab;have a9:b-q=(b-a)-(q-a):=by ring
  rw[a9,_C (q-a),_d4,_bs,sub_zero,← _C];exact h1
 have j:∀ e∈segs,_t (q-a) (e.2-e.1)≠0:=fun e he=>a0 a h9 e he;have k:∀ e∈segs,_t (b-q) (e.2-e.1)≠0:=fun e he=>by
  have h1:=a0 b h8 e he;have a9:b-q=-(q-b):=by ring
  rw[a9];intro h0;apply h1
  unfold _t at h0 ⊢;simp only[Complex.neg_re,Complex.neg_im] at h0;linarith
 have h4:∀ f₁∈segs,∀ f₂∈segs,f₁≠f₂→∀ x:ℂ,
   x∈_i a q → x∈_i f₁.1 f₁.2 → x∈_i f₂.1 f₂.2 → False:=by
  intro f₁ hf₁ f₂ hf₂ a7 x b6 a2 a1;have h5:_t (f₁.2-f₁.1) (f₂.2-f₂.1)≠0:=by
   rcases hGP.hinter_nonpar f₁ hf₁ f₂ hf₂ a7 with hdisj | h5
   ·exact (disjoint_left.mp hdisj a2 a1).elim
   ·exact h5
  have a6:x=_J f₁ f₂ :=
   _I h5 (_m a2)
    (_m a1)
  have b1:x≠a:=by
   intro h0;subst h0;by_cases h1 : x=f₁.1∨x=f₁.2
   ·have h2:=ha_deg f₁ hf₁ f₂ hf₂ a7 h1;push Not at h2
    exact hGP.hvert_off x ha_mem f₂ hf₂ h2.1 h2.2 a1
   ·push Not at h1;exact hGP.hvert_off x ha_mem f₁ hf₁ h1.1 h1.2 a2
  have hc:=a3 a h9 f₁ hf₁ f₂ hf₂ h5 (a6▸b1);rw[← a6,_C] at hc;exact hc (by linarith[_m b6])
 have w:∀ f₁∈segs,∀ f₂∈segs,f₁≠f₂→∀ x:ℂ,
   x∈_i q b → x∈_i f₁.1 f₁.2 → x∈_i f₂.1 f₂.2 → False:=by
  intro f₁ hf₁ f₂ hf₂ a7 x b3 a2 a1;have h5:_t (f₁.2-f₁.1) (f₂.2-f₂.1)≠0:=by
   rcases hGP.hinter_nonpar f₁ hf₁ f₂ hf₂ a7 with hdisj | h5
   ·exact (disjoint_left.mp hdisj a2 a1).elim
   ·exact h5
  have a6:x=_J f₁ f₂ :=
   _I h5 (_m a2)
    (_m a1)
  have b2:x≠b:=by
   intro h0;subst h0;by_cases h1 : x=f₁.1∨x=f₁.2
   ·have h2:=hb_deg f₁ hf₁ f₂ hf₂ a7 h1;push Not at h2
    exact hGP.hvert_off x hb_mem f₂ hf₂ h2.1 h2.2 a1
   ·push Not at h1;exact hGP.hvert_off x hb_mem f₁ hf₁ h1.1 h1.2 a2
  have hc:=a3 b h8 f₁ hf₁ f₂ hf₂ h5 (a6▸b2);have b9:_t (x-b) (q-b)=0:=by
   obtain⟨s,-,rfl⟩:=b3;have a9:q+(s:ℂ)*(b-q)-b=((1-s:ℝ):ℂ)*(q-b):=by push_cast;ring
   rw[a9,_bn,_bs,mul_zero]
  rw[← a6,_C] at hc;exact hc (by linarith)
 have o:∀ f∈segs,∀ x:ℂ,
   x∈_i a q → x∈_i q b → x∈_i f.1 f.2 → False:=by
  intro f hf x b6 b3 c0;have b5:x=q:=by
   have h1:x=_J (a,q) (q,b) :=
    _I i (_m b6)
     (_m b3)
   have h2:q=_J (a,q) (q,b) :=
    _I i (_bs _) (by simp[_t])
   exact h1.trans h2.symm
  subst b5;exact h6 f hf (_m c0)
 refine⟨q,b0,l,?_,?_⟩
 ·refine⟨?_,?_,?_,?_,?_⟩
  ·intro e he
   rcases mem_insert.mp he with rfl | he'
   ·exact⟨b7,mem_insert_self q pts,mem_insert_of_mem hb_mem⟩
   ·rcases mem_insert.mp he' with rfl | he_old
    ·exact⟨b8,mem_insert_of_mem ha_mem,mem_insert_self q pts⟩
    ·obtain⟨h1,h2,h3⟩:=hGP.hsegs e he_old
     exact⟨h1,mem_insert_of_mem h2,mem_insert_of_mem h3⟩
  ·intro v hv e he hv1 hv2 hmem
   rcases mem_insert.mp hv with rfl | hv_old
   ·rcases mem_insert.mp he with rfl | he'
    ·exact hv1 rfl
    ·rcases mem_insert.mp he' with rfl | he_old
     ·exact hv2 rfl
     ·exact h6 e he_old (_m hmem)
   ·rcases mem_insert.mp he with rfl | he'
    ·have b9:_t (v-b) (q-b)=0:=by
      obtain⟨s,-,rfl⟩:=hmem;have a9:q+(s:ℂ)*(b-q)-b=((1-s:ℝ):ℂ)*(q-b):=by push_cast;ring
      rw[a9,_bn,_bs,mul_zero]
     have hc':=h7 b h8 v hv_old hv2;rw[_C] at hc';exact hc' (by linarith)
    ·rcases mem_insert.mp he' with rfl | he_old
     ·have hc:=_m hmem
      have hc':=h7 a h9 v hv_old hv1;rw[_C] at hc';exact hc' (by linarith)
     ·exact hGP.hvert_off v hv_old e he_old hv1 hv2 hmem
  ·intro e₁ he₁ e₂ he₂ hne hinc
   rcases mem_insert.mp he₁ with rfl | he₁'
   ·rcases mem_insert.mp he₂ with rfl | he₂'
    ·exact absurd rfl hne
    ·rcases mem_insert.mp he₂' with rfl | he₂_old
     ·rw[_C];exact neg_ne_zero.mpr i
     ·exact k e₂ he₂_old
   ·rcases mem_insert.mp he₁' with rfl | he₁_old
    ·rcases mem_insert.mp he₂ with rfl | he₂'
     ·exact i
     ·rcases mem_insert.mp he₂' with rfl | he₂_old
      ·exact absurd rfl hne
      ·exact j e₂ he₂_old
    ·rcases mem_insert.mp he₂ with rfl | he₂'
     ·rw[_C];exact neg_ne_zero.mpr (k e₁ he₁_old)
     ·rcases mem_insert.mp he₂' with rfl | he₂_old
      ·rw[_C];exact neg_ne_zero.mpr (j e₁ he₁_old)
      ·exact hGP.hinc_nonpar e₁ he₁_old e₂ he₂_old hne hinc
  ·intro e₁ he₁ e₂ he₂ hne
   rcases mem_insert.mp he₁ with rfl | he₁'
   ·rcases mem_insert.mp he₂ with rfl | he₂'
    ·exact absurd rfl hne
    ·rcases mem_insert.mp he₂' with rfl | he₂_old
     ·exact Or.inr (by rw[_C];exact neg_ne_zero.mpr i)
     ·exact Or.inr (k e₂ he₂_old)
   ·rcases mem_insert.mp he₁' with rfl | he₁_old
    ·rcases mem_insert.mp he₂ with rfl | he₂'
     ·exact Or.inr i
     ·rcases mem_insert.mp he₂' with rfl | he₂_old
      ·exact absurd rfl hne
      ·exact Or.inr (j e₂ he₂_old)
    ·rcases mem_insert.mp he₂ with rfl | he₂'
     ·exact Or.inr (by rw[_C];exact neg_ne_zero.mpr (k e₁ he₁_old))
     ·rcases mem_insert.mp he₂' with rfl | he₂_old
      ·exact Or.inr (by rw[_C];exact neg_ne_zero.mpr (j e₁ he₁_old))
      ·exact hGP.hinter_nonpar e₁ he₁_old e₂ he₂_old hne
  ·intro e₁ he₁ e₂ he₂ e₃ he₃ h12 h13 h23 x ⟨hx1,hx2,hx3⟩
   rcases mem_insert.mp he₁ with rfl | he₁'
   ·rcases mem_insert.mp he₂ with rfl | he₂'
    ·exact h12 rfl
    ·rcases mem_insert.mp he₂' with rfl | he₂_old
     ·rcases mem_insert.mp he₃ with rfl | he₃'
      ·exact h13 rfl
      ·rcases mem_insert.mp he₃' with rfl | he₃_old
       ·exact h23 rfl
       ·exact o e₃ he₃_old x hx2 hx1 hx3
     ·rcases mem_insert.mp he₃ with rfl | he₃'
      ·exact h13 rfl
      ·rcases mem_insert.mp he₃' with rfl | he₃_old
       ·exact o e₂ he₂_old x hx3 hx1 hx2
       ·exact w e₂ he₂_old e₃ he₃_old h23 x hx1 hx2 hx3
   ·rcases mem_insert.mp he₁' with rfl | he₁_old
    ·rcases mem_insert.mp he₂ with rfl | he₂'
     ·rcases mem_insert.mp he₃ with rfl | he₃'
      ·exact h23 rfl
      ·rcases mem_insert.mp he₃' with rfl | he₃_old
       ·exact h13 rfl
       ·exact o e₃ he₃_old x hx1 hx2 hx3
     ·rcases mem_insert.mp he₂' with rfl | he₂_old
      ·exact h12 rfl
      ·rcases mem_insert.mp he₃ with rfl | he₃'
       ·exact o e₂ he₂_old x hx1 hx3 hx2
       ·rcases mem_insert.mp he₃' with rfl | he₃_old
        ·exact h13 rfl
        ·exact h4 e₂ he₂_old e₃ he₃_old h23 x hx1 hx2 hx3
    ·rcases mem_insert.mp he₂ with rfl | he₂'
     ·rcases mem_insert.mp he₃ with rfl | he₃'
      ·exact h23 rfl
      ·rcases mem_insert.mp he₃' with rfl | he₃_old
       ·exact o e₁ he₁_old x hx3 hx2 hx1
       ·exact w e₁ he₁_old e₃ he₃_old h13 x hx2 hx1 hx3
     ·rcases mem_insert.mp he₂' with rfl | he₂_old
      ·rcases mem_insert.mp he₃ with rfl | he₃'
       ·exact o e₁ he₁_old x hx2 hx3 hx1
       ·rcases mem_insert.mp he₃' with rfl | he₃_old
        ·exact h23 rfl
        ·exact h4 e₁ he₁_old e₃ he₃_old h13 x hx2 hx1 hx3
      ·rcases mem_insert.mp he₃ with rfl | he₃'
       ·exact w e₁ he₁_old e₂ he₂_old h12 x hx3 hx1 hx2
       ·rcases mem_insert.mp he₃' with rfl | he₃_old
        ·exact h4 e₁ he₁_old e₂ he₂_old h12 x hx3 hx1 hx2
        ·exact hGP.hno_triple e₁ he₁_old e₂ he₂_old e₃ he₃_old h12 h13 h23 x ⟨hx1,hx2,hx3⟩
 ·intro u hu hua hub hu_deg e₁ he₁ e₂ he₂ hne hu1 hu2
  have a4:¬(u=a∨u=q):=fun h=>by
   rcases h with rfl | rfl;exact hua rfl;exact l hu
  have a5:¬(u=q∨u=b):=fun h=>by
   rcases h with rfl | rfl;exact l hu;exact hub rfl
  rcases mem_insert.mp he₁ with rfl | he₁'
  ·exact a5 hu1
  ·rcases mem_insert.mp he₁' with rfl | he₁_old
   ·exact a4 hu1
   ·rcases mem_insert.mp he₂ with rfl | he₂'
    ·exact a5 hu2
    ·rcases mem_insert.mp he₂' with rfl | he₂_old
     ·exact a4 hu2
     ·exact hu_deg e₁ he₁_old e₂ he₂_old hne hu1 hu2
lemma _dm :
  ∀(n:ℕ) {pts:Finset ℂ} {segs:Finset (ℂ × ℂ)},
   _b5 pts segs→∀ {a b:ℂ},a∈pts → b∈pts → a≠b →
   _F segs a→_F segs b →
   ∀(targets:Fin (n+1)→ℂ) {r:ℝ},0<r →
   ∃(pts':Finset ℂ) (segs':Finset (ℂ × ℂ)) (Q:Fin (n+3)→ℂ),pts⊆pts'∧segs⊆segs' ∧
    _b5 pts' segs' ∧
    Q 0=a∧Q (Fin.last (n+2))=b ∧
    (∀ i:Fin (n+1),‖Q i.castSucc.succ-targets i‖<r) ∧
    (∀ i:Fin (n+2),(Q i.castSucc,Q i.succ)∈segs') ∧
    (∀ u∈pts,u≠a → u≠b→_F segs u→_F segs' u) ∧
    (∀ i:Fin (n+1),Q i.castSucc.succ∉pts) ∧
    Function.Injective Q ∧
    (∀ v∈pts',v∈pts∨∃ i:Fin (n+1),v=Q i.castSucc.succ) ∧
    (∀ e∈segs',e∈segs∨∃ i:Fin (n+2),e=(Q i.castSucc,Q i.succ)):=by
 intro n;induction n with
 | zero =>
  intro pts segs a8 a b ha hb h3 h1 h2 targets r hr;obtain⟨q,s,j,a1,h5⟩:=_e0 a8 ha hb h3 h1 h2 (targets 0) hr;let Q:Fin 3→ℂ:=![a,q,b];refine⟨insert q pts,insert (q,b) (insert (a,q) segs),Q,subset_insert _ _,Finset.Subset.trans (subset_insert _ _) (subset_insert _ _),a1,rfl,rfl,?_,?_,h5,?_,?_,?_,?_⟩
  ·intro i
   have hi:i=0:=Fin.ext (by omega);subst hi;exact s
  ·intro i
   fin_cases i
   ·exact mem_insert_of_mem (mem_insert_self _ _)
   ·exact mem_insert_self _ _
  ·intro i
   have hi:i=0:=Fin.ext (by omega);subst hi;exact j
  ·intro i₁ i₂ hEq
   have b0:q≠a:=fun h=>j (h▸ha);have a2:q≠b:=fun h=>j (h▸hb);fin_cases i₁ <;> fin_cases i₂ <;> simp[Q] at hEq ⊢
   ·exact absurd hEq.symm b0
   ·exact absurd hEq h3
   ·exact absurd hEq b0
   ·exact absurd hEq a2
   ·exact absurd hEq.symm h3
   ·exact absurd hEq.symm a2
  ·intro v hv
   rcases mem_insert.mp hv with rfl | hv_old
   ·exact Or.inr ⟨0,rfl⟩
   ·exact Or.inl hv_old
  ·intro e he
   rcases mem_insert.mp he with rfl | he'
   ·exact Or.inr ⟨1,rfl⟩
   ·rcases mem_insert.mp he' with rfl | he_old
    ·exact Or.inr ⟨0,rfl⟩
    ·exact Or.inl he_old
 | succ n ih =>
  intro pts segs a8 a b ha hb h3 h1 h2 targets r hr;obtain⟨q,s,j,a9,a3,h9⟩ :=
   _e1 a8 ha h1 (targets 0) hr
  have b1:b∈insert q pts:=mem_insert_of_mem hb;have a2:q≠b:=fun h=>j (h▸hb);have a0:_F (insert (a,q) segs) b:=h9 b hb h3.symm h2;obtain⟨pts',segs',Q',a7,h7,a1,h4,w,a6,a4,h5,
    l,a5,h8,h6⟩ :=
   ih a9 (mem_insert_self q pts) b1 a2 a3 a0 (fun i=>targets i.succ) hr
  let Q:Fin (n+4)→ℂ:=Fin.cons a Q';refine⟨pts',segs',Q,Finset.Subset.trans (subset_insert _ _) a7,Finset.Subset.trans (subset_insert _ _) h7,a1,rfl,?_,?_,?_,?_,?_,?_,?_,?_⟩
  ·simpa[Q,← Fin.succ_last] using w
  ·intro i
   refine Fin.cases ?_ (fun i'=>?_) i
   ·simpa[Q,h4] using s
   ·simpa[Q] using a6 i'
  ·intro i
   refine Fin.cases ?_ (fun i'=>?_) i
   ·simpa[Q,h4] using h7 (mem_insert_self (a,q) segs)
   ·simpa[Q] using a4 i'
  ·intro u hu hua hub hu_deg
   have b2:u∈insert q pts:=mem_insert_of_mem hu;have b5:u≠q:=fun h=>j (h▸hu);exact h5 u b2 b5 hub (h9 u hu hua hu_deg)
  ·intro i
   refine Fin.cases ?_ (fun i'=>?_) i
   ·simpa[Q,h4] using j
   ·intro hmem;exact l i' (mem_insert_of_mem hmem)
  ·intro i₁ i₂
   refine Fin.cases ?_ (fun i₁'=>?_) i₁
   ·refine Fin.cases (fun _=>rfl) (fun i₂' hEq'=>?_) i₂
    ·simp only[Q,Fin.cons_zero,Fin.cons_succ] at hEq'
     by_cases h0 : i₂'=0
     ·subst h0;rw[h4] at hEq';exact absurd (hEq'▸ha) j
     ·by_cases o : i₂'=Fin.last (n+2)
      ·subst o;rw[w] at hEq';exact absurd hEq' h3
      ·have b4:∃ k:Fin (n+1),i₂'=k.castSucc.succ:=by
        refine⟨⟨i₂'.val-1,by have:=i₂'.isLt;have:i₂'.val≠0:=fun h=>h0 (Fin.ext h);have:i₂'.val≠n+2:=fun h=>o (Fin.ext h);omega⟩,?_⟩
        ext;dsimp;have:i₂'.val≠0:=fun h=>h0 (Fin.ext h);omega
       obtain⟨k,rfl⟩:=b4;exact absurd (mem_insert_of_mem (hEq'▸ha)) (l k)
   ·refine Fin.cases (fun hEq'=>?_) (fun i₂' hEq'=>?_) i₂
    ·simp only[Q,Fin.cons_zero,Fin.cons_succ] at hEq'
     by_cases h0 : i₁'=0
     ·subst h0;rw[h4] at hEq';exact absurd (hEq'.symm▸ha) j
     ·by_cases o : i₁'=Fin.last (n+2)
      ·subst o;rw[w] at hEq';exact absurd hEq'.symm h3
      ·have b3:∃ k:Fin (n+1),i₁'=k.castSucc.succ:=by
        refine⟨⟨i₁'.val-1,by have:=i₁'.isLt;have:i₁'.val≠0:=fun h=>h0 (Fin.ext h);have:i₁'.val≠n+2:=fun h=>o (Fin.ext h);omega⟩,?_⟩
        ext;dsimp;have:i₁'.val≠0:=fun h=>h0 (Fin.ext h);omega
       obtain⟨k,rfl⟩:=b3;exact absurd (mem_insert_of_mem (hEq'.symm▸ha)) (l k)
    ·simp only[Q,Fin.cons_succ] at hEq'
     exact congrArg Fin.succ (a5 hEq')
  ·intro v hv
   rcases h8 v hv with hv1 | ⟨k,rfl⟩
   ·rcases mem_insert.mp hv1 with rfl | hv0
    ·exact Or.inr ⟨0,by simp[Q,h4]⟩
    ·exact Or.inl hv0
   ·exact Or.inr ⟨k.succ,rfl⟩
  ·intro e he
   rcases h6 e he with he1 | ⟨k,rfl⟩
   ·rcases mem_insert.mp he1 with rfl | he0
    ·exact Or.inr ⟨0,by simp[Q,h4]⟩
    ·exact Or.inl he0
   ·exact Or.inr ⟨k.succ,rfl⟩
lemma _di :
  ∀(m:ℕ) {pts:Finset ℂ} {segs:Finset (ℂ × ℂ)},
   _b5 pts segs →
   ∀(n:Fin m→ℕ) (a b:Fin m→ℂ),(∀ j,a j∈pts∧b j∈pts∧_F segs (a j)∧_F segs (b j)) →(∀ j,a j≠b j) →(∀ i j,i≠j → a i≠a j∧b i≠b j∧a i≠b j) →∀(targets:(j:Fin m) → Fin (n j+1)→ℂ) {r:ℝ},0<r →
    ∃(pts':Finset ℂ) (segs':Finset (ℂ × ℂ)) (Q:(j:Fin m) → Fin (n j+3)→ℂ),pts⊆pts'∧segs⊆segs'∧_b5 pts' segs' ∧(∀ j,Q j 0=a j) ∧(∀ j,Q j (Fin.last (n j+2))=b j) ∧(∀ j (i:Fin (n j+1)),‖Q j i.castSucc.succ-targets j i‖<r) ∧(∀ j (i:Fin (n j+2)),(Q j i.castSucc,Q j i.succ)∈segs') ∧(∀ j,Function.Injective (Q j)) ∧(∀ j₁ j₂,j₁≠j₂→∀ i₁ i₂,Q j₁ i₁≠Q j₂ i₂) ∧(∀ j (i:Fin (n j+1)),Q j i.castSucc.succ∉pts) ∧
     (∀ e∈segs',e∈segs∨∃(j:Fin m) (i:Fin (n j+2)),e=(Q j i.castSucc,Q j i.succ)):=by
 intro m;induction m with
 | zero =>
  intro pts segs c2 n a b _ _ _ targets r _;exact⟨pts,segs,fun j=>Fin.elim0 j,Subset.rfl,Subset.rfl,c2,fun j=>Fin.elim0 j,fun j=>Fin.elim0 j,fun j=>Fin.elim0 j,fun j=>Fin.elim0 j,fun j=>Fin.elim0 j,fun j₁=>Fin.elim0 j₁,fun j=>Fin.elim0 j,fun _ he=>Or.inl he⟩
 | succ m ih =>
  intro pts segs c2 n a b l a3 w targets r hr;obtain⟨c9,c7,b3,b0⟩:=l 0;obtain⟨pts1,segs1,Q0,o,b7,b8,a0,q,a5,h3,a8,
    v,b2,c1,h9⟩ :=
   _dm (n 0) c2 c9 c7 (a3 0) b3 b0 (targets 0) hr
  have hab_init':∀ j:Fin m,a j.succ∈pts1∧b j.succ∈pts1 ∧
    _F segs1 (a j.succ)∧_F segs1 (b j.succ):=by
   intro j;obtain⟨c6,c5,b1,a6⟩:=l j.succ;have h5:(0:Fin (m+1))≠j.succ:=(Fin.succ_ne_zero j).symm;have a2:=w 0 j.succ h5;have c0:=w j.succ 0 h5.symm;exact⟨o c6,o c5,a8 (a j.succ) c6 a2.1.symm c0.2.2 b1,a8 (b j.succ) c5 a2.2.2.symm a2.2.1.symm a6⟩
  obtain⟨pts',segs',Q',c4,a4,d0,b9,h6,b5,a9,
    b6,b4,h2,a1⟩ :=
   ih b8 (fun j=>n j.succ) (fun j=>a j.succ) (fun j=>b j.succ)
    hab_init' (fun j=>a3 j.succ)
    (fun i j hij=>w i.succ j.succ (fun h=>hij (Fin.succ_injective _ h)))
    (fun j=>targets j.succ) hr
  have h4:∀ i,Q0 i∈pts1:=fun i=>by
   by_cases h0 : i=0
   ·subst h0;rw[a0];exact o c9
   ·by_cases h1 : i=Fin.last (n 0+2)
    ·subst h1;rw[q];exact o c7
    ·have d1:i.val<n 0+2:=by have:=i.isLt;have:i.val≠n 0+2:=fun h=>h1 (Fin.ext h);omega
     exact (b8.hsegs _ (h3 ⟨i.val,d1⟩)).2.1
  have h7:∀(j:Fin m) (i₁:Fin (n 0+3)) (i₂:Fin (n j.succ+3)),Q0 i₁≠Q' j i₂:=by
   intro j i₁ i₂ a7;have h5:(0:Fin (m+1))≠j.succ:=(Fin.succ_ne_zero j).symm;have a2:=w 0 j.succ h5;have c0:=w j.succ 0 h5.symm;have s:∀ u∈pts,u≠a 0 → u≠b 0 → Q0 i₁≠u:=by
    intro u hu d2 d5 h8;by_cases h0 : i₁=0
    ·subst h0;rw[a0] at h8;exact d2 h8.symm
    ·by_cases h1 : i₁=Fin.last (n 0+2)
     ·subst h1;rw[q] at h8;exact d5 h8.symm
     ·have d3:∃ k:Fin (n 0+1),i₁=k.castSucc.succ:=by
       refine⟨⟨i₁.val-1,by have:=i₁.isLt;have:i₁.val≠0:=fun h=>h0 (Fin.ext h);have:i₁.val≠n 0+2:=fun h=>h1 (Fin.ext h);omega⟩,?_⟩
       ext;dsimp;have:i₁.val≠0:=fun h=>h0 (Fin.ext h);omega
      obtain⟨k,rfl⟩:=d3;exact v k (h8.symm▸hu)
   by_cases c3 : i₂=0
   ·subst c3;rw[b9] at a7
    exact s (a j.succ) (l j.succ).1 a2.1.symm c0.2.2 a7
   ·by_cases c8 : i₂=Fin.last (n j.succ+2)
    ·subst c8;rw[h6] at a7
     exact s (b j.succ) (l j.succ).2.1 a2.2.2.symm a2.2.1.symm a7
    ·have d4:∃ k:Fin (n j.succ+1),i₂=k.castSucc.succ:=by
      refine⟨⟨i₂.val-1,by have:=i₂.isLt;have:i₂.val≠0:=fun h=>c3 (Fin.ext h);have:i₂.val≠n j.succ+2:=fun h=>c8 (Fin.ext h);omega⟩,?_⟩
      ext;dsimp;have:i₂.val≠0:=fun h=>c3 (Fin.ext h);omega
     obtain⟨k,rfl⟩:=d4;exact h2 j k (a7▸h4 i₁)
  refine⟨pts',segs',fun j=>Fin.cases Q0 Q' j,Finset.Subset.trans o c4,Finset.Subset.trans b7 a4,d0,?_,?_,?_,?_,?_,?_,?_,?_⟩
  ·intro j;refine Fin.cases a0 b9 j
  ·intro j;refine Fin.cases q h6 j
  ·intro j;refine Fin.cases a5 b5 j
  ·intro j;refine Fin.cases (fun i=>a4 (h3 i)) a9 j
  ·intro j;refine Fin.cases b2 b6 j
  ·intro j₁ j₂
   refine Fin.cases ?_ (fun j₁'=>?_) j₁
   ·refine Fin.cases (fun h=>absurd rfl h) (fun j₂' _=>h7 j₂') j₂
   ·refine Fin.cases (fun _ i₁ i₂ h=>h7 j₁' i₂ i₁ h.symm)
     (fun j₂' h=>b4 j₁' j₂' (fun heq=>h (congrArg Fin.succ heq))) j₂
  ·intro j;refine Fin.cases v (fun j' i hmem=>h2 j' i (o hmem)) j
  ·intro e he
   rcases a1 e he with he1 | ⟨j',i,rfl⟩
   ·rcases h9 e he1 with he0 | ⟨i,rfl⟩
    ·exact Or.inl he0
    ·exact Or.inr ⟨0,i,rfl⟩
   ·exact Or.inr ⟨j'.succ,i,rfl⟩
structure _A (K:Knot) (w:ℕ) where
 L:Knot
 isotopic:IsotopicIn axisComplement K L
 smooth:IsSmoothKnot L
 inAxis:∀ z:Circle,L z∈axisComplement
 η:ℝ
 hη_pos:0<η
 hη_lt:η<π / 4
 p:Fin w→ℂ
 hp_norm:∀ j,‖p j‖<1
 hp_re:∀ i j,i≠j→(p i).re≠(p j).re
 hp_nonpar:∀ i₁ j₁ i₂ j₂:Fin w,i₁<j₁ → i₂<j₂→(i₁,j₁)≠(i₂,j₂) →
  (p i₁ - p j₁).re*(p i₂ - p j₂).im≠(p i₁ - p j₁).im*(p i₂ - p j₂).re
 a:Fin w→ℝ
 b:Fin w→ℝ
 hab:∀ j,a j<b j
 hordered:∀ j:Fin w,∀ h:j.val+1<w,b j<a ⟨j.val+1,h⟩
 hwrap:∀ hw:0<w,b ⟨w-1,by omega⟩<a ⟨0,hw⟩+2*π
 hstrand_const:∀ j,∀ t∈Icc (a j) (b j),(lift L t).1=p j
 hstrand_re:∀ j,∀ t∈Icc (a j) (b j),0<(lift L t).2.re
 hstrand_deriv:∀ j,∀ t∈Icc (a j) (b j),deriv (fun u=>_b 0 (lift L u).2) t≠0
 hstrand_end:∀ j,
  (_b 0 (lift L (a j)).2=-η∧_b 0 (lift L (b j)).2=η) ∨
  (_b 0 (lift L (a j)).2=η∧_b 0 (lift L (b j)).2=-η)
 hstrand_range:∀ j,∀ t∈Ioo (a j) (b j),|_b 0 (lift L t).2| < η
 hout_arg:∀ z:Circle,z∉(⋃ j:Fin w,exp '' Icc (a j) (b j)) →
  η < |Complex.arg (L z).val.2|
 hcomp_imm:∀ z:Circle,z∉(⋃ j:Fin w,exp '' Ioo (a j) (b j)) →
  ∀ t:ℝ,exp t=z →
   deriv (fun u=>(_d (lift L u).2,(lift L u).1.re)) t≠0
 hcomp_no_triple:∀ z₁ z₂ z₃:Circle,
  z₁∉(⋃ j:Fin w,exp '' Ioo (a j) (b j)) →
  z₂∉(⋃ j:Fin w,exp '' Ioo (a j) (b j)) →
  z₃∉(⋃ j:Fin w,exp '' Ioo (a j) (b j)) →
  (_d (L z₁).val.2,(L z₁).val.1.re)=(_d (L z₂).val.2,(L z₂).val.1.re) →
  (_d (L z₁).val.2,(L z₁).val.1.re)=(_d (L z₃).val.2,(L z₃).val.1.re) →
  z₁=z₂∨z₁=z₃∨z₂=z₃
 hcomp_trans:∀ s t:ℝ,
  exp s∉(⋃ j:Fin w,exp '' Ioo (a j) (b j)) →
  exp t∉(⋃ j:Fin w,exp '' Ioo (a j) (b j)) →
  exp s≠exp t →
  (_d (lift L s).2,(lift L s).1.re)=(_d (lift L t).2,(lift L t).1.re) →
  let u:=deriv (fun r=>(_d (lift L r).2,(lift L r).1.re)) s
  let v:=deriv (fun r=>(_d (lift L r).2,(lift L r).1.re)) t
  u.1*v.2-u.2*v.1≠0
 hcomp_fin:{y:ℝ × ℝ | ∃ z₁ z₂:Circle,
  z₁∉(⋃ j:Fin w,exp '' Ioo (a j) (b j)) ∧
  z₂∉(⋃ j:Fin w,exp '' Ioo (a j) (b j)) ∧
  z₁≠z₂ ∧
  (_d (L z₁).val.2,(L z₁).val.1.re)=y ∧
  (_d (L z₂).val.2,(L z₂).val.1.re)=y}.Finite
def _N {w:ℕ} (hw:0<w) (j:Fin w):Fin w :=
 if h:j.val+1<w then ⟨j.val+1,h⟩ else ⟨0,hw⟩
noncomputable def _a {w:ℕ} (hw:0<w) (f:Fin w→ℝ) (j:Fin w):ℝ :=
 if h:j.val+1<w then f ⟨j.val+1,h⟩ else f ⟨0,hw⟩+2*π
lemma _bq {w:ℕ} (hw:0<w) (f:Fin w→ℝ) (j:Fin w) :
  exp (_a hw f j)=exp (f (_N hw j)):=by
 unfold _a _N;split_ifs with h
 ·rfl
 ·rw[Circle.exp_add,exp_two_pi,mul_one]
structure _P (K:Knot) (w:ℕ) where
 hw:2≤w
 S:_ad K w
 a₁:Fin w→ℝ
 b₁:Fin w→ℝ
 a_mid:Fin w→ℝ
 b_mid:Fin w→ℝ
 a_buf:Fin w→ℝ
 b_buf:Fin w→ℝ
 hchain:∀ j,S.a j<a_buf j∧a_buf j<a_mid j∧a_mid j<a₁ j ∧
  a₁ j<b₁ j∧b₁ j<b_mid j∧b_mid j<b_buf j∧b_buf j<S.b j
 hφ_end₁:∀ j,
  (_b 0 (lift S.L (a₁ j)).2=-(S.η / 2)∧_b 0 (lift S.L (b₁ j)).2=S.η / 2) ∨
  (_b 0 (lift S.L (a₁ j)).2=S.η / 2∧_b 0 (lift S.L (b₁ j)).2=-(S.η / 2))
 hφ_range₁:∀ j,∀ t∈Ioo (a₁ j) (b₁ j),|_b 0 (lift S.L t).2| < S.η / 2
 hout_arg₁:∀ z:Circle,z∉(⋃ j:Fin w,exp '' Icc (a₁ j) (b₁ j)) →
  S.η / 2 < |Complex.arg (S.L z).val.2|
 hcomp_disj:∀ i j:Fin w,i≠j →
  Disjoint (exp '' Icc (b₁ i) (_a (by omega) a₁ i))
       (exp '' Icc (b₁ j) (_a (by omega) a₁ j))
 hcomp_cover:∀ z:Circle,z∉(⋃ j:Fin w,exp '' Ioo (a₁ j) (b₁ j)) ↔
  ∃ j:Fin w,z∈exp '' Icc (b₁ j) (_a (by omega) a₁ j)
 hcomp_arg:∀ j,∀ t∈Icc (b₁ j) (_a (by omega) a₁ j),
  S.η / 2≤|Complex.arg (lift S.L t).2|
 hcolL_mono:∀ j,
  StrictMonoOn (fun t=>_d (lift S.L t).2) (Icc (b₁ j) (S.b j)) ∨
  StrictAntiOn (fun t=>_d (lift S.L t).2) (Icc (b₁ j) (S.b j))
 hcolR_mono:∀ j,
  StrictMonoOn (fun t=>_d (lift S.L t).2) (Icc (_a (by omega) S.a j) (_a (by omega) a₁ j)) ∨
  StrictAntiOn (fun t=>_d (lift S.L t).2) (Icc (_a (by omega) S.a j) (_a (by omega) a₁ j))
 hcolL_deriv:∀ j,∀ t∈Icc (b₁ j) (S.b j),deriv (fun u=>_d (lift S.L u).2) t≠0
 hcolR_deriv:∀ j,∀ t∈Icc (_a (by omega) S.a j) (_a (by omega) a₁ j),
  deriv (fun u=>_d (lift S.L u).2) t≠0
 hcolL_range:∀ j,∀ t∈Icc (b₁ j) (S.b j),
  (_d (lift S.L t).2∈Icc (S.η / 2) S.η) ∨
  (_d (lift S.L t).2∈Icc (2*π - S.η) (2*π - S.η / 2))
 hcol_same_strand_disj:∀ j,
  Disjoint
   ((fun t=>_d (lift S.L t).2) '' Icc (S.a j) (a₁ j))
   ((fun t=>_d (lift S.L t).2) '' Icc (b₁ j) (S.b j))
lemma _cx {K:Knot} {w:ℕ} (hw:2≤w) (S:_ad K w) :
  Nonempty (_P K w):=by
 have hw_pos:0<w:=by omega
 let φ:ℝ→ℝ:=fun u=>_b 0 (lift S.L u).2;have hφ_contOn:∀ j,ContinuousOn φ (Icc (S.a j) (S.b j)):=fun j t o=>by
  have a8:=S.hstrand_re j t o;have b6:0<((lift S.L t).2*Complex.exp (-(I*((0:ℝ):ℂ)))).re:=by simpa using a8
  exact (ContinuousAt.comp (g:=_b 0) (f:=fun u=>(lift S.L u).2)
   (_x (φ₀:=0) b6).continuousAt
   (continuous_snd.comp S.smooth.2.1.continuous).continuousAt).continuousWithinAt
 have a7:∀ j,ContinuousOn (deriv φ) (Icc (S.a j) (S.b j)):=fun j t o=>by
  have a8:=S.hstrand_re j t o;have b6:0<((lift S.L t).2*Complex.exp (-(I*((0:ℝ):ℂ)))).re:=by simpa using a8
  have i8:ContDiffAt ℝ ∞ φ t :=
   ContDiffAt.comp (g:=_b 0) (f:=fun u=>(lift S.L u).2) t
    (_x (φ₀:=0) b6) (contDiff_snd.comp S.smooth.2.1).contDiffAt
  exact ((i8.fderiv_right (m:=0) (by decide)).continuousAt.clm_apply continuousAt_const).continuousWithinAt
 have hφ_mono:∀ j,StrictMonoOn φ (Icc (S.a j) (S.b j))∨StrictAntiOn φ (Icc (S.a j) (S.b j)):=by
  intro j;rcases lt_or_gt_of_ne (S.hstrand_deriv j (S.a j) ⟨le_rfl,(S.hab j).le⟩) with h9 | h8
  ·right
   refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (hφ_contOn j) fun t o=>?_
   rw[interior_Icc] at o;by_contra e4;push Not at e4
   have b0:ContinuousOn (deriv φ) (Icc (S.a j) t) :=(a7 j).mono (Icc_subset_Icc le_rfl o.2.le);obtain⟨r,hr,f8⟩:=intermediate_value_Icc o.1.le b0 ⟨h9.le,e4⟩;exact S.hstrand_deriv j r ⟨hr.1,le_trans hr.2 o.2.le⟩ f8
  ·left
   refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (hφ_contOn j) fun t o=>?_
   rw[interior_Icc] at o;by_contra b4;push Not at b4
   have b0:ContinuousOn (deriv φ) (Icc (S.a j) t) :=(a7 j).mono (Icc_subset_Icc le_rfl o.2.le);obtain⟨r,hr,f8⟩:=intermediate_value_Icc' o.1.le b0 ⟨b4,h8.le⟩;exact S.hstrand_deriv j r ⟨hr.1,le_trans hr.2 o.2.le⟩ f8
 have e5:∀ j:Fin w,∃ a₁ b₁:ℝ,S.a j<a₁∧a₁<b₁∧b₁<S.b j ∧((φ a₁=-(S.η / 2)∧φ b₁=S.η / 2 ∧(∀ t∈Icc (S.a j) a₁,φ t∈Icc (-S.η) (-(S.η / 2))) ∧(∀ t∈Icc b₁ (S.b j),φ t∈Icc (S.η / 2) S.η)) ∨(φ a₁=S.η / 2∧φ b₁=-(S.η / 2) ∧(∀ t∈Icc (S.a j) a₁,φ t∈Icc (S.η / 2) S.η) ∧(∀ t∈Icc b₁ (S.b j),φ t∈Icc (-S.η) (-(S.η / 2))))) ∧(∀ t∈Ioo a₁ b₁,|φ t| < S.η / 2) ∧
   (∀ t∈Icc (S.a j) (S.b j),t∉Icc a₁ b₁ → S.η / 2 < |φ t|):=by
  intro j;rcases S.hstrand_end j with ⟨ha_eq0,hb_eq0⟩ | ⟨ha_eq0,hb_eq0⟩
  ·have a6:φ (S.a j)=-S.η:=ha_eq0
   have a5:φ (S.b j)=S.η:=hb_eq0;have hm:StrictMonoOn φ (Icc (S.a j) (S.b j)):=by
    rcases hφ_mono j with hm | ha
    ·exact hm
    ·have:=ha ⟨le_rfl,(S.hab j).le⟩ ⟨(S.hab j).le,le_rfl⟩ (S.hab j)
     linarith[S.hη_pos]
   obtain⟨a₁,e,a0⟩:=intermediate_value_Icc (S.hab j).le (hφ_contOn j) (show -(S.η / 2)∈Icc (φ (S.a j)) (φ (S.b j)) by rw[a6,a5];exact⟨by linarith[S.hη_pos],by linarith[S.hη_pos]⟩)
   obtain⟨b₁,l,h7⟩:=intermediate_value_Icc (S.hab j).le (hφ_contOn j) (show S.η / 2∈Icc (φ (S.a j)) (φ (S.b j)) by rw[a6,a5];exact⟨by linarith[S.hη_pos],by linarith[S.hη_pos]⟩)
   have h6:S.a j<a₁:=lt_of_le_of_ne e.1 fun h=>by rw[← h,a6] at a0;linarith[S.hη_pos]
   have h5:b₁<S.b j:=lt_of_le_of_ne l.2 fun h=>by rw[h,a5] at h7;linarith[S.hη_pos]
   have v:a₁<b₁:=by
    by_contra b4;push Not at b4
    have:=hm.monotoneOn l e b4
    linarith[S.hη_pos]
   refine⟨a₁,b₁,h6,v,h5,Or.inl ⟨a0,h7,?_,?_⟩,?_,?_⟩
   ·intro t o
    have h1:φ (S.a j)≤φ t:=hm.monotoneOn ⟨le_rfl,(S.hab j).le⟩ ⟨o.1,le_trans o.2 e.2⟩ o.1;have h2:φ t≤φ a₁:=hm.monotoneOn ⟨o.1,le_trans o.2 e.2⟩ e o.2;rw[a6] at h1;rw[a0] at h2;exact⟨h1,h2⟩
   ·intro t o
    have h1:φ b₁≤φ t:=hm.monotoneOn l ⟨le_trans l.1 o.1,o.2⟩ o.1;have h2:φ t≤φ (S.b j):=hm.monotoneOn ⟨le_trans l.1 o.1,o.2⟩ ⟨(S.hab j).le,le_rfl⟩ o.2;rw[h7] at h1;rw[a5] at h2;exact⟨h1,h2⟩
   ·intro t o
    have h1:φ a₁<φ t:=hm e ⟨le_trans e.1 o.1.le,le_trans o.2.le l.2⟩ o.1;have h2:φ t<φ b₁:=hm ⟨le_trans e.1 o.1.le,le_trans o.2.le l.2⟩ l o.2;rw[a0] at h1;rw[h7] at h2;exact abs_lt.mpr ⟨h1,h2⟩
   ·intro t o b2
    have c4:t<a₁∨b₁<t:=by by_contra h;push Not at h;exact b2 ⟨h.1,h.2⟩
    rcases c4 with c9 | hgt
    ·have h1:φ t<φ a₁:=hm o e c9
     rw[a0] at h1;rw[abs_of_neg (by linarith[S.hη_pos])];linarith
    ·have h2:φ b₁<φ t:=hm l o hgt
     rw[h7] at h2;rw[abs_of_pos (by linarith[S.hη_pos])];linarith
  ·have a6:φ (S.a j)=S.η:=ha_eq0
   have a5:φ (S.b j)=-S.η:=hb_eq0;have ha:StrictAntiOn φ (Icc (S.a j) (S.b j)):=by
    rcases hφ_mono j with hm | ha
    ·have:=hm ⟨le_rfl,(S.hab j).le⟩ ⟨(S.hab j).le,le_rfl⟩ (S.hab j)
     linarith[S.hη_pos]
    ·exact ha
   obtain⟨a₁,e,a0⟩:=intermediate_value_Icc' (S.hab j).le (hφ_contOn j) (show S.η / 2∈Icc (φ (S.b j)) (φ (S.a j)) by rw[a6,a5];exact⟨by linarith[S.hη_pos],by linarith[S.hη_pos]⟩)
   obtain⟨b₁,l,h7⟩:=intermediate_value_Icc' (S.hab j).le (hφ_contOn j) (show -(S.η / 2)∈Icc (φ (S.b j)) (φ (S.a j)) by rw[a6,a5];exact⟨by linarith[S.hη_pos],by linarith[S.hη_pos]⟩)
   have h6:S.a j<a₁:=lt_of_le_of_ne e.1 fun h=>by rw[← h,a6] at a0;linarith[S.hη_pos]
   have h5:b₁<S.b j:=lt_of_le_of_ne l.2 fun h=>by rw[h,a5] at h7;linarith[S.hη_pos]
   have v:a₁<b₁:=by
    by_contra b4;push Not at b4
    have:=ha.antitoneOn l e b4
    linarith[S.hη_pos]
   refine⟨a₁,b₁,h6,v,h5,Or.inr ⟨a0,h7,?_,?_⟩,?_,?_⟩
   ·intro t o
    have h1:φ a₁≤φ t:=ha.antitoneOn ⟨o.1,le_trans o.2 e.2⟩ e o.2;have h2:φ t≤φ (S.a j):=ha.antitoneOn ⟨le_rfl,(S.hab j).le⟩ ⟨o.1,le_trans o.2 e.2⟩ o.1;rw[a0] at h1;rw[a6] at h2;exact⟨h1,h2⟩
   ·intro t o
    have h1:φ (S.b j)≤φ t:=ha.antitoneOn ⟨le_trans l.1 o.1,o.2⟩ ⟨(S.hab j).le,le_rfl⟩ o.2;have h2:φ t≤φ b₁:=ha.antitoneOn l ⟨le_trans l.1 o.1,o.2⟩ o.1;rw[a5] at h1;rw[h7] at h2;exact⟨h1,h2⟩
   ·intro t o
    have h1:φ t<φ a₁:=ha e ⟨le_trans e.1 o.1.le,le_trans o.2.le l.2⟩ o.1;have h2:φ b₁<φ t:=ha ⟨le_trans e.1 o.1.le,le_trans o.2.le l.2⟩ l o.2;rw[a0] at h1;rw[h7] at h2;exact abs_lt.mpr ⟨h2,h1⟩
   ·intro t o b2
    have c4:t<a₁∨b₁<t:=by by_contra h;push Not at h;exact b2 ⟨h.1,h.2⟩
    rcases c4 with c9 | hgt
    ·have h1:φ a₁<φ t:=ha o e c9
     rw[a0] at h1;rw[abs_of_pos (by linarith[S.hη_pos])];linarith
    ·have h2:φ t<φ b₁:=ha l o hgt
     rw[h7] at h2;rw[abs_of_neg (by linarith[S.hη_pos])];linarith
 choose a₁ b₁ h6 v h5 hsign₁ hrange₁ hout₁ using e5;let a_buf:Fin w→ℝ:=fun j=>(2*S.a j+a₁ j)/3;let a_mid:Fin w→ℝ:=fun j=>(S.a j+2*a₁ j)/3;let b_mid:Fin w→ℝ:=fun j=>(2*b₁ j+S.b j)/3;let b_buf:Fin w→ℝ:=fun j=>(b₁ j+2*S.b j)/3;have a4:∀ j:Fin w,∀ h:j.val+1<w,b₁ j<a₁ ⟨j.val+1,h⟩:=fun j h =>
  lt_trans (h5 j) (lt_trans (S.hordered j h) (h6 ⟨j.val+1,h⟩))
 have a3:b₁ ⟨w-1,by omega⟩<a₁ ⟨0,hw_pos⟩+2*π:=by
  have h1:=h5 ⟨w-1,by omega⟩;have h2:=S.hwrap hw_pos;have h3:=h6 ⟨0,hw_pos⟩;linarith
 have q:StrictMono a₁:=by
  intro i j f1;have g4:∀(n m:ℕ) (hm:m<w) (f7:n < m),a₁ ⟨n,Nat.lt_trans f7 hm⟩<a₁ ⟨m,hm⟩:=by
   intro n m hm f7;induction m with
   | zero=>omega
   | succ m ih =>
    have e2:a₁ ⟨m,by omega⟩<a₁ ⟨m+1,hm⟩ :=lt_trans (v ⟨m,by omega⟩) (a4 ⟨m,by omega⟩ hm);rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp f7) with rfl | c9
    ·exact e2
    ·exact lt_trans (ih (by omega) c9) e2
  exact g4 i.val j.val j.isLt f1
 have g9:∀ j:Fin w,b₁ j<_a hw_pos a₁ j:=by
  intro j;unfold _a;split_ifs with h
  ·exact a4 j h
  ·have hj:j=⟨w-1,by omega⟩:=Fin.ext (by dsimp;have:=j.isLt;omega)
   rw[hj];exact a3
 have b8:∀ z:Circle,∃ t∈Ico (a₁ ⟨0,hw_pos⟩) (a₁ ⟨0,hw_pos⟩+2*π),
   exp t=z:=by
  intro z;set s:=Complex.arg (z:ℂ);set k:ℤ:=⌊(s-a₁ ⟨0,hw_pos⟩)/(2*π)⌋;set t:=s-(k:ℝ)*(2*π);have d6:(0:ℝ)<2*π:=by positivity
  have i7:(k:ℝ)≤(s-a₁ ⟨0,hw_pos⟩)/(2*π):=Int.floor_le _;have i9:(s-a₁ ⟨0,hw_pos⟩)/(2*π)<(k:ℝ)+1:=Int.lt_floor_add_one _;have d8:a₁ ⟨0,hw_pos⟩≤t:=by have:=(le_div_iff₀ d6).mp i7;dsimp[t];linarith
  have e1:t<a₁ ⟨0,hw_pos⟩+2*π:=by have:=(div_lt_iff₀ d6).mp i9;dsimp[t];linarith
  refine⟨t,⟨d8,e1⟩,?_⟩
  have i1:t=s+((-k:ℤ):ℝ)*(2*π):=by dsimp[t];push_cast;ring
  rw[i1,Circle.periodic_exp.int_mul (-k) s,exp_arg]
 have hcomp_disj:∀ i j:Fin w,i≠j →
   Disjoint (exp '' Icc (b₁ i) (_a hw_pos a₁ i))
        (exp '' Icc (b₁ j) (_a hw_pos a₁ j)):=by
  intro i j f1;rw[disjoint_left];rintro z ⟨ti,hti,rfl⟩ ⟨tj,htj,c8⟩
  have i2:∀(k:Fin w) (t:ℝ),t∈Icc (b₁ k) (_a hw_pos a₁ k) →
    t∈Icc (b₁ ⟨0,hw_pos⟩) (a₁ ⟨0,hw_pos⟩+2*π):=by
   intro k t o;have d8:b₁ ⟨0,hw_pos⟩≤b₁ k:=by
    by_cases i0 : k=⟨0,hw_pos⟩
    ·rw[i0]
    ·have c9:(⟨0,hw_pos⟩:Fin w)<k:=by
      simp only[Fin.lt_def];by_contra b4;exact i0 (Fin.ext (by dsimp;have:=k.isLt;omega))
     have h1:b₁ ⟨0,hw_pos⟩<a₁ ⟨1,by omega⟩:=a4 ⟨0,hw_pos⟩ (by omega);have h2:a₁ ⟨1,by omega⟩≤a₁ k:=q.monotone (by simp[Fin.le_def];omega)
     linarith[v k]
   have e1:_a hw_pos a₁ k≤a₁ ⟨0,hw_pos⟩+2*π:=by
    unfold _a;split_ifs with hk
    ·have b4:a₁ ⟨k.val+1,hk⟩≤a₁ ⟨w-1,by omega⟩ :=q.monotone (by simp[Fin.le_def];omega)
     linarith[v ⟨w-1,by omega⟩,a3]
    ·exact le_rfl
   exact⟨le_trans d8 o.1,le_trans o.2 e1⟩
  have f3:(a₁ ⟨0,hw_pos⟩+2*π)-b₁ ⟨0,hw_pos⟩<2*π:=by linarith[v ⟨0,hw_pos⟩]
  have g0:ti=tj :=exp_injOn_Icc f3 (i2 i ti hti) (i2 j tj htj) c8.symm;subst g0;rcases lt_or_gt_of_ne f1 with c9 | hgt
  ·have h1:_a hw_pos a₁ i≤a₁ j:=by
    unfold _a;rw[dif_pos (show i.val+1<w by omega)];exact q.monotone (by simp[Fin.le_def];omega)
   linarith[hti.2,htj.1,v j]
  ·have h1:_a hw_pos a₁ j≤a₁ i:=by
    unfold _a;rw[dif_pos (show j.val+1<w by omega)];exact q.monotone (by simp[Fin.le_def];omega)
   linarith[htj.2,hti.1,v i]
 have hcomp_cover:∀ z:Circle,z∉(⋃ j:Fin w,exp '' Ioo (a₁ j) (b₁ j)) ↔
   ∃ j:Fin w,z∈exp '' Icc (b₁ j) (_a hw_pos a₁ j):=by
  intro z;constructor
  ·intro b2
   obtain⟨t,o,rfl⟩:=b8 z;let s_le:Finset (Fin w):=Finset.univ.filter (fun j:Fin w=>a₁ j≤t);have d9:s_le.Nonempty:=⟨⟨0,hw_pos⟩,mem_filter.mpr ⟨mem_univ _,o.1⟩⟩;let j₀:Fin w:=s_le.max' d9;have f0:a₁ j₀≤t:=(mem_filter.mp (max'_mem s_le d9)).2;have c5:t<_a hw_pos a₁ j₀:=by
    unfold _a;split_ifs with h
    ·by_contra e4;push Not at e4
     have b9:(⟨j₀.val+1,h⟩:Fin w)∈s_le:=mem_filter.mpr ⟨mem_univ _,e4⟩;have i3:(⟨j₀.val+1,h⟩:Fin w)≤j₀:=Finset.le_max' s_le _ b9;have b4:j₀.val+1≤j₀.val:=i3;omega
    ·exact o.2
   by_cases hb : b₁ j₀≤t
   ·exact⟨j₀,t,⟨hb,c5.le⟩,rfl⟩
   ·push Not at hb
    have b7:t=a₁ j₀:=by
     by_contra a9
     exact b2 (mem_iUnion.mpr ⟨j₀,t,⟨lt_of_le_of_ne f0 (Ne.symm a9),hb⟩,rfl⟩)
    rw[b7];by_cases i5 : j₀.val=0
    ·have hj0':j₀=⟨0,hw_pos⟩:=Fin.ext i5
     rw[hj0'];refine⟨⟨w-1,by omega⟩,a₁ ⟨0,hw_pos⟩+2*π,?_,?_⟩
     ·refine⟨a3.le,?_⟩
      unfold _a;rw[dif_neg (by dsimp;omega)]
     ·rw[Circle.exp_add,exp_two_pi,mul_one]
    ·refine⟨⟨j₀.val-1,by omega⟩,a₁ j₀,?_,rfl⟩
     have hlt':(j₀.val-1)+1<w:=by have:=j₀.isLt;omega
     have f4:(⟨(j₀.val-1)+1,hlt'⟩:Fin w)=j₀:=Fin.ext (by dsimp;omega)
     have d8:b₁ ⟨j₀.val-1,by omega⟩≤a₁ j₀:=by
      have:=a4 ⟨j₀.val-1,by omega⟩ hlt'
      rw[f4] at this;exact this.le
     have e1:a₁ j₀≤_a hw_pos a₁ ⟨j₀.val-1,by omega⟩:=by unfold _a;rw[dif_pos hlt',f4]
     exact⟨d8,e1⟩
  ·rintro⟨j,t,o,rfl⟩ b9
   obtain⟨i,u,hu,c8⟩:=mem_iUnion.mp b9;have e0:u∈Ico (a₁ ⟨0,hw_pos⟩) (a₁ ⟨0,hw_pos⟩+2*π):=by
    have h1:a₁ ⟨0,hw_pos⟩≤a₁ i:=q.monotone (Nat.zero_le _);have h2:b₁ i≤b₁ ⟨w-1,by omega⟩:=by
     by_cases hi : i.val+1<w
     ·have h1':=a4 i hi
      have h2':a₁ ⟨i.val+1,hi⟩≤a₁ ⟨w-1,by omega⟩ :=q.monotone (by simp[Fin.le_def];omega)
      linarith[v ⟨w-1,by omega⟩]
     ·have:i=⟨w-1,by omega⟩:=Fin.ext (by dsimp;have:=i.isLt;omega)
      rw[this]
    exact⟨by linarith[hu.1],by linarith[hu.2,a3]⟩
   have g7:a₁ ⟨0,hw_pos⟩<t:=by
    have h1:a₁ ⟨0,hw_pos⟩≤a₁ j:=q.monotone (Nat.zero_le _);linarith[v j,o.1]
   have g5:t≤a₁ ⟨0,hw_pos⟩+2*π:=by
    unfold _a at o;split_ifs at o with hj
    ·have b4:a₁ ⟨j.val+1,hj⟩≤a₁ ⟨w-1,by omega⟩ :=q.monotone (by simp[Fin.le_def];omega)
     linarith[v ⟨w-1,by omega⟩,a3,o.2]
    ·exact o.2
   by_cases d5 : t=a₁ ⟨0,hw_pos⟩+2*π
   ·have e8:exp (a₁ ⟨0,hw_pos⟩)=exp u:=by
     have d6:exp (a₁ ⟨0,hw_pos⟩)=exp (a₁ ⟨0,hw_pos⟩+2*π):=(by rw[Circle.exp_add,exp_two_pi,mul_one]);rw[d6,← d5,← c8]
    have i6:a₁ ⟨0,hw_pos⟩=u :=
     Circle.exp_injOn_Ico (a:=a₁ ⟨0,hw_pos⟩) (by rw[add_sub_cancel_left])
      ⟨le_rfl,by linarith[pi_pos]⟩ e0 e8
    have h1:a₁ ⟨0,hw_pos⟩≤a₁ i:=q.monotone (Nat.zero_le _);linarith[hu.1]
   ·have f9:t∈Ico (a₁ ⟨0,hw_pos⟩) (a₁ ⟨0,hw_pos⟩+2*π) :=⟨g7.le,lt_of_le_of_ne g5 d5⟩
    have i4:u=t :=
     Circle.exp_injOn_Ico (a:=a₁ ⟨0,hw_pos⟩) (by rw[add_sub_cancel_left]) e0 f9 c8
    subst i4;rcases lt_trichotomy i j with f1 | rfl | hji
    ·have h1:b₁ i<a₁ j:=by
      have hlt':i.val+1<w:=(by omega);have h2:=a4 i hlt';have h3:a₁ ⟨i.val+1,hlt'⟩≤a₁ j:=q.monotone (by simp[Fin.le_def];omega)
      linarith
     linarith[hu.2,o.1,v j]
    ·linarith[hu.2,o.1]
    ·have h1:_a hw_pos a₁ j≤a₁ i:=by
      unfold _a;rw[dif_pos (show j.val+1<w by omega)];exact q.monotone (by simp[Fin.le_def];omega)
     linarith[hu.1,o.2]
 have hout_arg₁:∀ z:Circle,z∉(⋃ j:Fin w,exp '' Icc (a₁ j) (b₁ j)) →
   S.η / 2 < |Complex.arg (S.L z).val.2|:=by
  intro z hz;by_cases hS : z∈(⋃ j:Fin w,exp '' Icc (S.a j) (S.b j))
  ·obtain⟨j,u,hu,rfl⟩:=mem_iUnion.mp hS
   have e9:u∉Icc (a₁ j) (b₁ j):=fun hm=>hz (mem_iUnion.mpr ⟨j,u,hm,rfl⟩);have a8:=S.hstrand_re j u hu;show S.η / 2 < |Complex.arg (lift S.L u).2|
   rw[_l a8];exact hout₁ j u hu e9
  ·linarith[S.hout_arg z hS,S.hη_pos]
 have hcomp_arg:∀ j,∀ t∈Icc (b₁ j) (_a hw_pos a₁ j),
   S.η / 2≤|Complex.arg (lift S.L t).2|:=by
  intro j t o;by_cases b9 : exp t∈(⋃ i:Fin w,exp '' Icc (a₁ i) (b₁ i))
  ·obtain⟨i,u,hu,c8⟩:=mem_iUnion.mp b9
   have e6:u=a₁ i∨u=b₁ i:=by
    by_contra b2;push Not at b2
    have g8:u∈Ioo (a₁ i) (b₁ i) :=⟨lt_of_le_of_ne hu.1 (Ne.symm b2.1),lt_of_le_of_ne hu.2 b2.2⟩;exact (hcomp_cover (exp t)).mpr ⟨j,t,o,rfl⟩ (mem_iUnion.mpr ⟨i,u,g8,c8⟩)
   have g3:lift S.L t=lift S.L u:=(by simp[lift,c8]);rw[g3,_l (S.hstrand_re i u ⟨le_trans (h6 i).le hu.1,le_trans hu.2 (h5 i).le⟩)];rcases e6 with rfl | rfl <;> rcases hsign₁ i with ⟨h1,h2,-,-⟩ | ⟨h1,h2,-,-⟩
   ·show S.η / 2≤|φ (a₁ i)|;rw[h1,abs_neg,abs_of_pos (by linarith[S.hη_pos])]
   ·show S.η / 2≤|φ (a₁ i)|;rw[h1,abs_of_pos (by linarith[S.hη_pos])]
   ·show S.η / 2≤|φ (b₁ i)|;rw[h2,abs_of_pos (by linarith[S.hη_pos])]
   ·show S.η / 2≤|φ (b₁ i)|;rw[h2,abs_neg,abs_of_pos (by linarith[S.hη_pos])]
  ·exact (hout_arg₁ (exp t) b9).le
 have c3:∀ j,
   (∀ t∈Icc (S.a j) (a₁ j),_d (lift S.L t).2=φ t+2*π ∧
    _d (lift S.L t).2∈Icc (2*π - S.η) (2*π - S.η / 2)) ∨
   (∀ t∈Icc (S.a j) (a₁ j),_d (lift S.L t).2=φ t ∧
    _d (lift S.L t).2∈Icc (S.η / 2) S.η):=by
  intro j;rcases hsign₁ j with ⟨_,_,ha_rng,_⟩ | ⟨_,_,ha_rng,_⟩
  ·left;intro t o
   have a8:=S.hstrand_re j t ⟨o.1,le_trans o.2 (lt_trans (v j) (h5 j)).le⟩;have a9:(lift S.L t).2≠0:=S.inAxis (exp t);have h4:Complex.arg (lift S.L t).2=φ t:=_l a8;have h9:Complex.arg (lift S.L t).2<0:=by rw[h4];linarith[(ha_rng t o).2,S.hη_pos]
   have b5:_d (lift S.L t).2=φ t+2*π:=(by rw[_y a9 h9,h4]);exact⟨b5,by rw[b5];exact⟨by linarith[(ha_rng t o).1],by linarith[(ha_rng t o).2]⟩⟩
  ·right;intro t o
   have a8:=S.hstrand_re j t ⟨o.1,le_trans o.2 (lt_trans (v j) (h5 j)).le⟩;have a9:(lift S.L t).2≠0:=S.inAxis (exp t);have h4:Complex.arg (lift S.L t).2=φ t:=_l a8;have h8:0<Complex.arg (lift S.L t).2:=by rw[h4];linarith[(ha_rng t o).1,S.hη_pos]
   have b5:_d (lift S.L t).2=φ t:=(by rw[_D a9 h8,h4]);exact⟨b5,by rw[b5];exact ha_rng t o⟩
 have b3:∀ j,
   (∀ t∈Icc (b₁ j) (S.b j),_d (lift S.L t).2=φ t ∧
    _d (lift S.L t).2∈Icc (S.η / 2) S.η) ∨
   (∀ t∈Icc (b₁ j) (S.b j),_d (lift S.L t).2=φ t+2*π ∧
    _d (lift S.L t).2∈Icc (2*π - S.η) (2*π - S.η / 2)):=by
  intro j;rcases hsign₁ j with ⟨_,_,_,hb_rng⟩ | ⟨_,_,_,hb_rng⟩
  ·left;intro t o
   have a8:=S.hstrand_re j t ⟨le_trans (lt_trans (h6 j) (v j)).le o.1,o.2⟩;have a9:(lift S.L t).2≠0:=S.inAxis (exp t);have h4:Complex.arg (lift S.L t).2=φ t:=_l a8;have h8:0<Complex.arg (lift S.L t).2:=by rw[h4];linarith[(hb_rng t o).1,S.hη_pos]
   have b5:_d (lift S.L t).2=φ t:=(by rw[_D a9 h8,h4]);exact⟨b5,by rw[b5];exact hb_rng t o⟩
  ·right;intro t o
   have a8:=S.hstrand_re j t ⟨le_trans (lt_trans (h6 j) (v j)).le o.1,o.2⟩;have a9:(lift S.L t).2≠0:=S.inAxis (exp t);have h4:Complex.arg (lift S.L t).2=φ t:=_l a8;have h9:Complex.arg (lift S.L t).2<0:=by rw[h4];linarith[(hb_rng t o).2,S.hη_pos]
   have b5:_d (lift S.L t).2=φ t+2*π:=(by rw[_y a9 h9,h4]);exact⟨b5,by rw[b5];exact⟨by linarith[(hb_rng t o).1],by linarith[(hb_rng t o).2]⟩⟩
 have a2:∀ j t,t∈Icc (S.a j) (S.b j) → S.η / 2≤|φ t| →
   deriv (fun u=>_d (lift S.L u).2) t=deriv φ t:=by
  intro j t o c6;have a8:=S.hstrand_re j t o;have h4:Complex.arg (lift S.L t).2=φ t:=_l a8;have c0:{u:ℝ | 0<(lift S.L u).2.re}∈𝓝 t :=
   (isOpen_lt continuous_const (Complex.continuous_re.comp
    (continuous_snd.comp S.smooth.2.1.continuous))).mem_nhds a8
  have c7:ContinuousAt φ t:=by
   have b6:0<((lift S.L t).2*Complex.exp (-(I*((0:ℝ):ℂ)))).re:=(by simpa using a8);exact ContinuousAt.comp (g:=_b 0) (f:=fun u=>(lift S.L u).2)
    (_x (φ₀:=0) b6).continuousAt
    (continuous_snd.comp S.smooth.2.1.continuous).continuousAt
  rcases lt_or_gt_of_ne (show φ t≠0 by intro h0;rw[h0,abs_zero] at c6;linarith[S.hη_pos]) with h9 | h8
  ·have d1:{u:ℝ | φ u<0}∈𝓝 t:=c7.preimage_mem_nhds (Iio_mem_nhds h9)
   have g2:(fun u=>_d (lift S.L u).2) =ᶠ[𝓝 t] (fun u=>φ u+2*π):=by
    filter_upwards [c0,d1] with u hu1 hu2
    have d0:(lift S.L u).2≠0:=S.inAxis (exp u);have b1:Complex.arg (lift S.L u).2=φ u:=_l hu1;have e7:Complex.arg (lift S.L u).2<0:=(by rwa[b1]);rw[_y d0 e7,b1]
   rw[g2.deriv_eq,deriv_add_const]
  ·have d2:{u:ℝ | 0<φ u}∈𝓝 t:=c7.preimage_mem_nhds (Ioi_mem_nhds h8)
   have g2:(fun u=>_d (lift S.L u).2) =ᶠ[𝓝 t] φ:=by
    filter_upwards [c0,d2] with u hu1 hu2
    have d0:(lift S.L u).2≠0:=S.inAxis (exp u);have b1:Complex.arg (lift S.L u).2=φ u:=_l hu1;have f2:0<Complex.arg (lift S.L u).2:=(by rwa[b1]);rw[_D d0 f2,b1]
   exact g2.deriv_eq
 refine⟨{
  hw:=hw
  S:=S
  a₁:=a₁
  b₁:=b₁
  a_mid:=a_mid
  b_mid:=b_mid
  a_buf:=a_buf
  b_buf:=b_buf
  hchain:=fun j=>⟨by dsimp[a_buf];linarith[h6 j],by dsimp[a_buf,a_mid];linarith[h6 j],
   by dsimp[a_mid];linarith[h6 j],v j,by dsimp[b_mid];linarith[h5 j],
   by dsimp[b_mid,b_buf];linarith[h5 j],by dsimp[b_buf];linarith[h5 j]⟩
  hφ_end₁:=fun j=>by
   rcases hsign₁ j with ⟨h1,h2,-,-⟩ | ⟨h1,h2,-,-⟩
   ·exact Or.inl ⟨h1,h2⟩
   ·exact Or.inr ⟨h1,h2⟩
  hφ_range₁:=hrange₁
  hout_arg₁:=hout_arg₁
  hcomp_disj:=hcomp_disj
  hcomp_cover:=hcomp_cover
  hcomp_arg:=hcomp_arg
  hcolL_mono:=fun j=>by
   have a1:Icc (b₁ j) (S.b j)⊆Icc (S.a j) (S.b j) :=Icc_subset_Icc (lt_trans (h6 j) (v j)).le le_rfl;rcases b3 j with h8 | h9
   ·rcases hφ_mono j with hm | ha
    ·left;intro x hx y hy hxy
     dsimp only;rw[(h8 x hx).1,(h8 y hy).1];exact hm (a1 hx) (a1 hy) hxy
    ·right;intro x hx y hy hxy
     dsimp only;rw[(h8 x hx).1,(h8 y hy).1];exact ha (a1 hx) (a1 hy) hxy
   ·rcases hφ_mono j with hm | ha
    ·left;intro x hx y hy hxy
     dsimp only;rw[(h9 x hx).1,(h9 y hy).1];linarith[hm (a1 hx) (a1 hy) hxy]
    ·right;intro x hx y hy hxy
     dsimp only;rw[(h9 x hx).1,(h9 y hy).1];linarith[ha (a1 hx) (a1 hy) hxy]
  hcolR_mono:=fun j=>by
   have d7:∀(k:Fin w),StrictMonoOn (fun t=>_d (lift S.L t).2) (Icc (S.a k) (a₁ k)) ∨
     StrictAntiOn (fun t=>_d (lift S.L t).2) (Icc (S.a k) (a₁ k)):=fun k=>by
    have a1:Icc (S.a k) (a₁ k)⊆Icc (S.a k) (S.b k) :=Icc_subset_Icc le_rfl (lt_trans (v k) (h5 k)).le;rcases c3 k with h9 | h8
    ·rcases hφ_mono k with hm | ha
     ·left;intro x hx y hy hxy
      dsimp only;rw[(h9 x hx).1,(h9 y hy).1];linarith[hm (a1 hx) (a1 hy) hxy]
     ·right;intro x hx y hy hxy
      dsimp only;rw[(h9 x hx).1,(h9 y hy).1];linarith[ha (a1 hx) (a1 hy) hxy]
    ·rcases hφ_mono k with hm | ha
     ·left;intro x hx y hy hxy
      dsimp only;rw[(h8 x hx).1,(h8 y hy).1];exact hm (a1 hx) (a1 hy) hxy
     ·right;intro x hx y hy hxy
      dsimp only;rw[(h8 x hx).1,(h8 y hy).1];exact ha (a1 hx) (a1 hy) hxy
   unfold _a;split_ifs with h
   ·exact d7 ⟨j.val+1,h⟩
   ·have c1:∀ t,lift S.L (t+2*π)=lift S.L t:=fun t=>by
     simp[lift,Circle.exp_add,exp_two_pi]
    rcases d7 ⟨0,hw_pos⟩ with hm | ha
    ·left;intro x hx y hy hxy
     have h1:x-2*π∈Icc (S.a ⟨0,hw_pos⟩) (a₁ ⟨0,hw_pos⟩):=⟨by linarith[hx.1],by linarith[hx.2]⟩;have h2:y-2*π∈Icc (S.a ⟨0,hw_pos⟩) (a₁ ⟨0,hw_pos⟩):=⟨by linarith[hy.1],by linarith[hy.2]⟩;have hx':lift S.L x=lift S.L (x-2*π):=(by simpa[sub_add_cancel] using c1 (x-2*π));have hy':lift S.L y=lift S.L (y-2*π):=(by simpa[sub_add_cancel] using c1 (y-2*π));dsimp only;rw[hx',hy'];exact hm h1 h2 (by linarith)
    ·right;intro x hx y hy hxy
     have h1:x-2*π∈Icc (S.a ⟨0,hw_pos⟩) (a₁ ⟨0,hw_pos⟩):=⟨by linarith[hx.1],by linarith[hx.2]⟩;have h2:y-2*π∈Icc (S.a ⟨0,hw_pos⟩) (a₁ ⟨0,hw_pos⟩):=⟨by linarith[hy.1],by linarith[hy.2]⟩;have hx':lift S.L x=lift S.L (x-2*π):=(by simpa[sub_add_cancel] using c1 (x-2*π));have hy':lift S.L y=lift S.L (y-2*π):=(by simpa[sub_add_cancel] using c1 (y-2*π));dsimp only;rw[hx',hy'];exact ha h1 h2 (by linarith)
  hcolL_deriv:=fun j t o=>by
   have f6:t∈Icc (S.a j) (S.b j):=⟨le_trans (lt_trans (h6 j) (v j)).le o.1,o.2⟩;have c6:S.η / 2≤|φ t|:=by
    rcases hsign₁ j with ⟨_,_,_,hb_rng⟩ | ⟨_,_,_,hb_rng⟩
    ·rw[abs_of_pos (by linarith[(hb_rng t o).1,S.hη_pos])];exact (hb_rng t o).1
    ·rw[abs_of_neg (by linarith[(hb_rng t o).2,S.hη_pos])];linarith[(hb_rng t o).2]
   rw[a2 j t f6 c6];exact S.hstrand_deriv j t f6
  hcolR_deriv:=fun j t o=>by
   have c2:∀(k:Fin w) (s:ℝ),s∈Icc (S.a k) (a₁ k) →
     deriv (fun u=>_d (lift S.L u).2) s≠0:=fun k s hs=>by
    have f5:s∈Icc (S.a k) (S.b k):=⟨hs.1,le_trans hs.2 (lt_trans (v k) (h5 k)).le⟩;have c6:S.η / 2≤|φ s|:=by
     rcases hsign₁ k with ⟨_,_,ha_rng,_⟩ | ⟨_,_,ha_rng,_⟩
     ·rw[abs_of_neg (by linarith[(ha_rng s hs).2,S.hη_pos])];linarith[(ha_rng s hs).2]
     ·rw[abs_of_pos (by linarith[(ha_rng s hs).1,S.hη_pos])];exact (ha_rng s hs).1
    rw[a2 k s f5 c6];exact S.hstrand_deriv k s f5
   unfold _a at o;split_ifs at o with h
   ·exact c2 ⟨j.val+1,h⟩ t o
   ·have c1:(fun u=>_d (lift S.L (u+2*π)).2) =
      (fun u=>_d (lift S.L u).2):=by
     funext u;simp[lift,Circle.exp_add,exp_two_pi]
    have e3:=deriv_comp_add_const (fun u=>_d (lift S.L u).2) (2*π) (t-2*π);rw[c1,sub_add_cancel] at e3;rw[← e3];exact c2 ⟨0,hw_pos⟩ (t-2*π) ⟨by linarith[o.1],by linarith[o.2]⟩
  hcolL_range:=fun j t o=>by
   rcases b3 j with h8 | h9
   ·exact Or.inl (h8 t o).2
   ·exact Or.inr (h9 t o).2
  hcol_same_strand_disj:=fun j=>by
   rw[disjoint_left];rintro y ⟨ta,b7,rfl⟩ ⟨tb,htb,c8⟩
   rcases hsign₁ j with ⟨_,_,ha_rng,hb_rng⟩ | ⟨_,_,ha_rng,hb_rng⟩
   ·have d3:=S.hstrand_re j ta ⟨b7.1,le_trans b7.2 (lt_trans (v j) (h5 j)).le⟩
    have d4:=S.hstrand_re j tb ⟨le_trans (lt_trans (h6 j) (v j)).le htb.1,htb.2⟩;have g6:_d (lift S.L ta).2=φ ta+2*π:=by
     have h4:=_l d3;have a9:(lift S.L ta).2≠0:=S.inAxis (exp ta);rw[_y a9 (by rw[h4];linarith[(ha_rng ta b7).2,S.hη_pos]),h4]
    have g1:_d (lift S.L tb).2=φ tb:=by
     have h4:=_l d4;have a9:(lift S.L tb).2≠0:=S.inAxis (exp tb);rw[_D a9 (by rw[h4];linarith[(hb_rng tb htb).1,S.hη_pos]),h4]
    have h1:=(ha_rng ta b7).1;have h2:=(hb_rng tb htb).2;linarith[S.hη_lt,pi_pos]
   ·have d3:=S.hstrand_re j ta ⟨b7.1,le_trans b7.2 (lt_trans (v j) (h5 j)).le⟩
    have d4:=S.hstrand_re j tb ⟨le_trans (lt_trans (h6 j) (v j)).le htb.1,htb.2⟩;have g6:_d (lift S.L ta).2=φ ta:=by
     have h4:=_l d3;have a9:(lift S.L ta).2≠0:=S.inAxis (exp ta);rw[_D a9 (by rw[h4];linarith[(ha_rng ta b7).1,S.hη_pos]),h4]
    have g1:_d (lift S.L tb).2=φ tb+2*π:=by
     have h4:=_l d4;have a9:(lift S.L tb).2≠0:=S.inAxis (exp tb);rw[_y a9 (by rw[h4];linarith[(hb_rng tb htb).2,S.hη_pos]),h4]
    have h1:=(ha_rng ta b7).2;have h2:=(hb_rng tb htb).1;linarith[S.hη_lt,pi_pos]
 }⟩
noncomputable def _c:(ℂ × ℝ) →L[ℝ] ℂ :=(ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℝ)) +((ContinuousLinearMap.smulRight (reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) I))
lemma _a9 (p:ℂ × ℝ):_c p=(p.2:ℂ)+(p.1.re:ℂ)*I:=by
 simp[_c,real_smul]
lemma _a1 (p:ℂ × ℝ):(_c p).re=p.2:=by
 simp[_a9]
lemma _a6 (p:ℂ × ℝ):(_c p).im=p.1.re:=by
 simp[_a9]
def _cz (p:ℂ × ℝ) (q:ℂ):ℂ × ℝ :=(⟨q.im,p.1.im⟩,q.re)
lemma _e9 (p:ℂ × ℝ) (q:ℂ):_c (_cz p q)=q:=by
 apply Complex.ext
 ·simp[_a1,_cz]
 ·simp[_a6,_cz]
lemma _dl (p:ℂ × ℝ) (q:ℂ):‖_cz p q-p‖≤‖q-_c p‖:=by
 rw[norm_def];apply max_le
 ·have e:(_cz p q-p).1=((q.im-p.1.re:ℝ):ℂ):=by
   apply Complex.ext <;> simp[_cz]
  rw[e,norm_real,norm_eq_abs];have i:q.im-p.1.re=(q-_c p).im:=by simp[_a6]
  rw[i];exact abs_im_le_norm (q-_c p)
 ·have e:(_cz p q-p).2=(q-_c p).re:=by simp[_cz,_a1]
  rw[e,norm_eq_abs];exact abs_re_le_norm (q-_c p)
lemma _cu {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (f:E →ₗ[ℝ] F) {M K:ℕ} {t₀ h ρ:ℝ} (hK1:1≤K) (hρ:0<ρ) (hh:0<h) (V:Fin (M+2) → E) (c:F) (hconst:∀ k:Fin (M+2),k.val≤K → f (V k)=c) {t:ℝ} (ht:t≤t₀+(K:ℝ)*h - ρ) :
  f (_r M t₀ h ρ V t)=c:=by
 rw[_ba f];unfold _r;have e:∀ k:Fin (M+1),k.val+1≤K →
   h⁻¹•(f (V k.succ)-f (V k.castSucc))=0:=fun k o=>by
  rw[hconst k.succ (by simpa using o),hconst k.castSucc (by simp;omega),sub_self,smul_zero]
 have q:f (V 0)=c:=hconst 0 (Nat.zero_le _);have j:h⁻¹•(f (V (0:Fin (M+1)).succ)-f (V (0:Fin (M+1)).castSucc))=0 :=e 0 (by simpa using hK1);have i:∑ k:Fin M,_k ρ (t-(t₀+((k.val+1:ℕ):ℝ)*h)) •
   (h⁻¹•(f (V k.succ.succ)-f (V k.succ.castSucc)) -
    h⁻¹•(f (V k.castSucc.succ)-f (V k.castSucc.castSucc)))=0:=by
  apply Finset.sum_eq_zero
  intro k _;by_cases o : k.val+1<K
  ·rw[e k.succ (by simp;omega),e k.castSucc (by simp;omega),sub_self,smul_zero]
  ·have r:(K:ℝ)≤((k.val+1:ℕ):ℝ):=by exact_mod_cast (show K≤k.val+1 by omega)
   have l:t-(t₀+((k.val+1:ℕ):ℝ)*h)≤-ρ:=(by nlinarith);rw[_a2 hρ l,zero_smul]
 dsimp only[Function.comp_apply];rw[q,j,smul_zero,add_zero,i,add_zero]
lemma _cn {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (f:E →ₗ[ℝ] F) {M K:ℕ} {t₀ h ρ:ℝ} (hKM:K≤M) (hρ:0<ρ) (hh:0<h) (V:Fin (M+2) → E) (c:F) (hconst:∀ k:Fin (M+2),K≤k.val → f (V k)=c) {t:ℝ} (ht:t₀+(K:ℝ)*h+ρ≤t) :
  f (_r M t₀ h ρ V t)=c:=by
 rw[_ba f];unfold _r;set u:Fin (M+1) → F:=fun k=>h⁻¹•(f (V k.succ)-f (V k.castSucc));have e:∀ k:Fin (M+1),K≤k.val → u k=0:=fun k hk=>by
  dsimp[u];rw[hconst k.succ (by simp;omega),hconst k.castSucc (by simp;omega),sub_self,smul_zero]
 have j:∑ k:Fin M,_k ρ (t-(t₀+((k.val+1:ℕ):ℝ)*h)) • (u k.succ-u k.castSucc) =
   ∑ k:Fin M,if k.val<K then
    (t-(t₀+((k.val+1:ℕ):ℝ)*h))•(u k.succ-u k.castSucc) else 0:=by
  apply sum_congr rfl
  intro k _;split_ifs with hlt
  ·have o:((k.val+1:ℕ):ℝ)≤(K:ℝ):=by exact_mod_cast (show k.val+1≤K by omega)
   have l:ρ≤t-(t₀+((k.val+1:ℕ):ℝ)*h):=(by nlinarith);rw[_ae hρ l]
  ·rw[e k.succ (by simp;omega),e k.castSucc (by simp;omega),sub_self,smul_zero]
 have i:=_c7 (t₀:=t₀) hh.ne' (fun k=>f (V k)) ⟨K,by omega⟩ t;dsimp only[Function.comp_apply];change f (V 0)+(t-t₀)•u 0 +∑ k:Fin M,_k ρ (t-(t₀+((k.val+1:ℕ):ℝ)*h))•(u k.succ-u k.castSucc)=c;rw[j];have htel':f (V 0)+(t-t₀)•u 0 +
   ∑ k:Fin M,(if k.val<K then
    (t-(t₀+((k.val+1:ℕ):ℝ)*h))•(u k.succ-u k.castSucc) else 0) =
   f (V ⟨K,by omega⟩)+(t-(t₀+(K:ℝ)*h))•u ⟨K,by omega⟩:=i
 rw[htel',hconst ⟨K,by omega⟩ le_rfl,e ⟨K,by omega⟩ le_rfl,smul_zero,add_zero]
lemma _dg {f:ℝ→ℂ} (hf:ContDiff ℝ ∞ f) {t_lo t_c t_hi ρ:ℝ} {a b:ℂ} (hdet:_t a b≠0) (hL:∀ t∈Icc t_lo (t_c - ρ),∃ c:ℝ,0<c∧deriv f t=c•a) (hC:∀ t∈Icc (t_c - ρ) (t_c+ρ),∃ lam∈Icc (0:ℝ) 1,deriv f t=(1-lam)•a+lam•b) (hR:∀ t∈Icc (t_c+ρ) t_hi,∃ c:ℝ,0<c∧deriv f t=c•b) :
  (∀ t∈Icc t_lo t_hi,deriv f t≠0)∧InjOn f (Icc t_lo t_hi):=by
 have h1:a≠0:=by intro h0;apply hdet;rw[h0];simp[_t]
 have h2:b≠0:=by intro h0;apply hdet;rw[h0];simp[_t]
 have r:0<‖a‖:=norm_pos_iff.mpr h1;have s:0<‖b‖:=norm_pos_iff.mpr h2;set w:ℂ:=‖a‖⁻¹•a+‖b‖⁻¹•b;have j:-(‖a‖*‖b‖)<_ah a b:=by
  have a2:=_d6 a b;have a1:0<_t a b^2:=sq_pos_of_ne_zero hdet;have h8:_ah a b^2<(‖a‖*‖b‖)^2:=by nlinarith
  nlinarith[sq_nonneg (_ah a b+‖a‖*‖b‖),mul_pos r s]
 have h6:0<_ah a w:=by
  have h4:_ah a w=‖a‖+‖b‖⁻¹*_ah a b:=by
   dsimp only[w];rw[_dx a _,_ch,_8 ‖a‖⁻¹ a a,_8 ‖b‖⁻¹ b a,
    _ea,_dx b a]
   field_simp[r.ne']
  rw[h4];have h1':-‖a‖<‖b‖⁻¹*_ah a b:=by
   have:=mul_lt_mul_of_pos_left j (inv_pos.mpr s)
   have h7:‖b‖⁻¹*-(‖a‖*‖b‖)=-‖a‖:=(by field_simp[s.ne']);linarith
  linarith
 have h5:0<_ah b w:=by
  have h4:_ah b w=‖a‖⁻¹*_ah a b+‖b‖:=by
   dsimp only[w];rw[_dx b _,_ch,_8 ‖a‖⁻¹ a b,_8 ‖b‖⁻¹ b b,
    _ea]
   field_simp[s.ne']
  rw[h4];have h1':-‖b‖<‖a‖⁻¹*_ah a b:=by
   have:=mul_lt_mul_of_pos_left j (inv_pos.mpr r)
   have h7:‖a‖⁻¹*-(‖a‖*‖b‖)=-‖b‖:=(by field_simp[r.ne']);linarith
  linarith
 have e:∀ t∈Icc t_lo t_hi,0<_ah (deriv f t) w:=by
  intro t q;by_cases v : t≤t_c - ρ
  ·obtain⟨c,hc,i⟩:=hL t ⟨q.1,v⟩
   rw[i,_8];exact mul_pos hc h6
  ·by_cases h3 : t_c+ρ≤t
   ·obtain⟨c,hc,i⟩:=hR t ⟨h3,q.2⟩
    rw[i,_8];exact mul_pos hc h5
   ·push Not at v h3
    obtain⟨lam,u,i⟩:=hC t ⟨v.le,h3.le⟩;rw[i,_ch,_8,_8];have a0:0 < min (_ah a w) (_ah b w):=lt_min h6 h5;have a3:(1-lam)*min (_ah a w) (_ah b w)+lam*min (_ah a w) (_ah b w) ≤
      (1-lam)*_ah a w+lam*_ah b w :=
     add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) (sub_nonneg.mpr u.2))
      (mul_le_mul_of_nonneg_left (min_le_right _ _) u.1)
    linarith
 constructor
 ·intro t q h0
  have hp:=e t q;rw[h0] at hp;simp[_ah] at hp
 ·let g:ℝ→ℝ:=fun t=>_ah (f t) w
  have l:ContinuousOn g (Icc t_lo t_hi) :=
   ((Complex.continuous_re.comp hf.continuous).mul continuous_const |>.add
    ((Complex.continuous_im.comp hf.continuous).mul continuous_const)).continuousOn
  have k:∀ t∈Icc t_lo t_hi,HasDerivAt g (_ah (deriv f t) w) t:=fun t _ =>
   _d8 (hf.differentiable (by decide) t).hasDerivAt
  have o:StrictMonoOn g (Icc t_lo t_hi) :=
   strictMonoOn_of_deriv_pos (convex_Icc _ _) l fun t q=>by
    rw[interior_Icc] at q;rw[(k t ⟨q.1.le,q.2.le⟩).deriv];exact e t ⟨q.1.le,q.2.le⟩
  intro x hx y hy h9;exact o.injOn hx hy (by dsimp[g];rw[h9])
lemma _c5 {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Γ P:ℝ → E} {α:ℝ→ℝ} (hΓ:ContDiff ℝ ∞ Γ) (hP:ContDiff ℝ ∞ P) (hα:ContDiff ℝ ∞ α) {tL bm am tR K_α ε:ℝ} (hK:0≤K_α) (hε:0<ε) (hα_rng:∀ t,α t∈Icc (0:ℝ) 1) (hα_zeroL:∀ t≤bm,α t=0) (hα_zeroR:∀ t,am≤t→α t=0) (hα_der:∀ t∈Icc bm am,|deriv α t|≤K_α) (hP_close:∀ t∈Icc bm am,‖P t - Γ t‖<ε∧‖deriv P t-deriv Γ t‖<ε) :
  let Q:ℝ → E:=fun t=>(1 - α t)•Γ t+α t•P t;ContDiff ℝ ∞ Q ∧
  (∀ t≤bm,Q t=Γ t) ∧
  (∀ t,am≤t → Q t=Γ t) ∧
  (∀ t∈Icc tL tR,‖Q t - Γ t‖<ε∧‖deriv Q t-deriv Γ t‖<(K_α+1)*ε):=by
 intro Q;have l:ContDiff ℝ ∞ Q :=((contDiff_const.sub hα).smul hΓ).add (hα.smul hP);have h3:∀ t≤bm,Q t=Γ t:=fun t ht=>by
  simp[Q,hα_zeroL t ht]
 have h4:∀ t,am≤t → Q t=Γ t:=fun t ht=>by
  simp[Q,hα_zeroR t ht]
 refine⟨l,h3,h4,?_⟩
 intro t _;have i:∀ s:ℝ,Q s - Γ s=α s•(P s - Γ s):=fun s=>by
  dsimp[Q];rw[sub_smul,one_smul,smul_sub];abel
 have j:HasDerivAt (fun s=>Q s - Γ s)
   (deriv α t•(P t - Γ t)+α t•(deriv P t-deriv Γ t)) t:=by
  have h8:(fun s=>Q s - Γ s)=(fun s=>α s•(P s - Γ s)):=funext i;rw[h8];have h5:=(hα.differentiable (by decide) t).hasDerivAt;have u:=((hP.differentiable (by decide) t).hasDerivAt).fun_sub ((hΓ.differentiable (by decide) t).hasDerivAt);simpa[add_comm] using h5.fun_smul u
 have e:deriv Q t-deriv Γ t =
   deriv α t•(P t - Γ t)+α t•(deriv P t-deriv Γ t):=by
  have h1:=((l.differentiable (by decide) t).hasDerivAt).fun_sub ((hΓ.differentiable (by decide) t).hasDerivAt);exact h1.unique j
 by_cases k : t∈Icc bm am
 ·obtain⟨h0,h1⟩:=hP_close t k
  have o:=hα_rng t;constructor
  ·rw[i t,norm_smul,norm_eq_abs,abs_of_nonneg o.1]
   have h9:α t*‖P t - Γ t‖≤1*‖P t - Γ t‖ :=mul_le_mul_of_nonneg_right o.2 (norm_nonneg _);linarith
  ·rw[e]
   have w:=norm_add_le (deriv α t•(P t - Γ t)) (α t•(deriv P t-deriv Γ t));rw[norm_smul,norm_smul,norm_eq_abs,norm_eq_abs,abs_of_nonneg o.1] at w;have a1:|deriv α t| * ‖P t - Γ t‖≤K_α*ε:=by
    calc |deriv α t| * ‖P t - Γ t‖≤K_α*‖P t - Γ t‖ :=mul_le_mul_of_nonneg_right (hα_der t k) (norm_nonneg _)
     _ ≤ K_α*ε:=mul_le_mul_of_nonneg_left h0.le hK
   have a0:α t*‖deriv P t-deriv Γ t‖<1*ε:=by
    have:=mul_le_mul_of_nonneg_right o.2 (norm_nonneg (deriv P t-deriv Γ t))
    linarith
   linarith
 ·have h2:α t=0:=by
   rcases lt_or_ge t bm with q | hge
   ·exact hα_zeroL t q.le
   ·exact hα_zeroR t (by by_contra hlt';exact k ⟨hge,le_of_not_ge hlt'⟩)
  have v:deriv α t=0:=by
   rcases lt_or_ge t bm with q | hge
   ·have r:α =ᶠ[nhds t] fun _=>(0:ℝ):=by
     filter_upwards [gt_mem_nhds q] with s hs;exact hα_zeroL s hs.le
    rw[r.deriv_eq];simp
   ·have h7:am<t:=by by_contra h6;exact k ⟨hge,le_of_not_gt h6⟩
    have r:α =ᶠ[nhds t] fun _=>(0:ℝ):=by
     filter_upwards [lt_mem_nhds h7] with s hs;exact hα_zeroR s hs.le
    rw[r.deriv_eq];simp
  constructor
  ·rw[i t,h2,zero_smul,norm_zero];exact hε
  ·rw[e,v,h2,zero_smul,zero_smul,add_zero,norm_zero];positivity
lemma _b7 {K:Knot} {w:ℕ} (C:_P K w) (j:Fin w) :
  let hw_pos:0<w:=by have:=C.hw;omega
  _a hw_pos C.a₁ j-C.b₁ j<2*π:=by
 have hw_pos:0<w:=by have:=C.hw;omega
 have i:∀ k:Fin w,∀ hk:k.val+1<w,C.b₁ k<C.a₁ ⟨k.val+1,hk⟩:=fun k hk=>by
  have l:=(C.hchain k).2.2.2.2;have v:=C.S.hordered k hk;have o:=(C.hchain ⟨k.val+1,hk⟩);linarith[l.1,l.2.1,l.2.2,o.1,o.2.1,o.2.2.1]
 have hwrap:C.b₁ ⟨w-1,by omega⟩<C.a₁ ⟨0,hw_pos⟩+2*π:=by
  have l:=(C.hchain ⟨w-1,by omega⟩).2.2.2.2;have v:=C.S.hwrap hw_pos;have o:=(C.hchain ⟨0,hw_pos⟩);linarith[l.1,l.2.1,l.2.2,o.1,o.2.1,o.2.2.1]
 have e:∀ m n:ℕ,(s:m<w)→(r:n<w) → m≤n → C.a₁ ⟨m,s⟩≤C.a₁ ⟨n,r⟩:=by
  intro m n;induction n with
  | zero =>
   intro s r q;have h0:m=0:=(by omega);subst m;exact le_rfl
  | succ n ih =>
   intro s r q;rcases eq_or_lt_of_le q with rfl | hlt
   ·exact le_rfl
   ·exact le_trans (ih s (by omega) (Nat.lt_succ_iff.mp hlt))
     (lt_trans (C.hchain ⟨n,by omega⟩).2.2.2.1 (i ⟨n,by omega⟩ r)).le
 have h4:C.a₁ ⟨0,hw_pos⟩<C.b₁ j:=by
  have l:=e 0 j.val hw_pos j.isLt (Nat.zero_le _);linarith[(C.hchain j).2.2.2.1]
 have u:_a hw_pos C.a₁ j≤C.a₁ ⟨0,hw_pos⟩+2*π:=by
  unfold _a;split_ifs with hj
  ·have l:=e (j.val+1) (w-1) hj (by omega) (by omega)
   linarith[(C.hchain ⟨w-1,by omega⟩).2.2.2.1,hwrap]
  ·exact le_rfl
 linarith
lemma _af {K:Knot} {w:ℕ} (C:_P K w) (j:Fin w)
  {t:ℝ} (ht:t∈Ioo (C.b₁ j) (_a (by have:=C.hw;omega) C.a₁ j)) :
  exp t∉⋃ i:Fin w,exp '' Icc (C.a₁ i) (C.b₁ i):=by
 have o:0<w:=by have:=C.hw;omega
 have h0:=_b7 C j;intro h6;obtain⟨i,u,hu,s⟩:=mem_iUnion.mp h6;have r:exp t∉⋃ k:Fin w,exp '' Ioo (C.a₁ k) (C.b₁ k) :=(C.hcomp_cover (exp t)).mpr ⟨j,t,⟨ht.1.le,ht.2.le⟩,rfl⟩;have e:∀ k:Fin w,C.b₁ k<_a o C.a₁ k:=fun k=>by
  unfold _a;split_ifs with hk
  ·have h1:=(C.hchain k).2.2.2.2;have h2:=C.S.hordered k hk;have h3:=C.hchain ⟨k.val+1,hk⟩
   linarith[h1.1,h1.2.1,h1.2.2,h3.1,h3.2.1,h3.2.2.1]
  ·have h5:k=⟨w-1,by omega⟩:=Fin.ext (by dsimp;have:=k.isLt;omega)
   rw[h5];have h1:=(C.hchain ⟨w-1,by omega⟩).2.2.2.2;have h2:=C.S.hwrap o;have h3:=C.hchain ⟨0,o⟩;linarith[h1.1,h1.2.1,h1.2.2,h3.1,h3.2.1,h3.2.2.1]
 rcases eq_or_lt_of_le hu.1 with rfl | hlt1
 ·let l:Fin w:=if h:i.val=0 then ⟨w-1,by omega⟩ else ⟨i.val-1,by omega⟩
  have q:exp (_a o C.a₁ l)=exp (C.a₁ i):=by
   dsimp[l];split_ifs with hi0
   ·unfold _a;rw[dif_neg (by dsimp;omega),Circle.exp_add,exp_two_pi,mul_one]
    exact congrArg (fun k=>exp (C.a₁ k)) (Fin.ext hi0).symm
   ·have hlt':(i.val-1)+1<w:=by have:=i.isLt;omega
    unfold _a;rw[dif_pos hlt'];exact congrArg (fun k=>exp (C.a₁ k)) (Fin.ext (by dsimp;omega))
  by_cases v : j=l
  ·rw[← v] at q
   have h4:t=_a o C.a₁ j :=exp_injOn_Icc h0 ⟨ht.1.le,ht.2.le⟩ ⟨(e j).le,le_rfl⟩ (s.symm.trans q.symm);linarith[ht.2]
  ·exact disjoint_left.mp (C.hcomp_disj j l v) ⟨t,⟨ht.1.le,ht.2.le⟩,rfl⟩
    ⟨_a o C.a₁ l,⟨(e l).le,le_rfl⟩,q.trans s⟩
 ·rcases eq_or_lt_of_le hu.2 with rfl | hlt2
  ·by_cases h7 : j=i
   ·subst h7
    have h4:t=C.b₁ j :=exp_injOn_Icc h0 ⟨ht.1.le,ht.2.le⟩ ⟨le_rfl,(e j).le⟩ s.symm;linarith[ht.1]
   ·exact disjoint_left.mp (C.hcomp_disj j i h7) ⟨t,⟨ht.1.le,ht.2.le⟩,rfl⟩
     ⟨C.b₁ i,⟨le_rfl,(e i).le⟩,s⟩
  ·exact r (mem_iUnion.mpr ⟨i,u,⟨hlt1,hlt2⟩,s⟩)
lemma _bk {Q Γ:ℝ→ℂ × ℝ} (hQ:ContDiff ℝ ∞ Q) (hΓ:ContDiff ℝ ∞ Γ) {p:ℂ} {t₁ t₂ A_val B_val m_col:ℝ} (ht12:t₁<t₂) (hQ_fst:∀ t∈Icc t₁ t₂,(Q t).1=p) (hm_col:∀ t∈Icc t₁ t₂,m_col≤|deriv (fun r=>(Γ r).2) t|) (hdiff:∀ t∈Icc t₁ t₂,|deriv (fun r=>(Q r).2) t-deriv (fun r=>(Γ r).2) t| < m_col/2) (hmono:(StrictMonoOn (fun r=>(Γ r).2) (Icc t₁ t₂)∧A_val≤(Q t₁).2∧(Q t₂).2≤B_val∧A_val<B_val) ∨(StrictAntiOn (fun r=>(Γ r).2) (Icc t₁ t₂)∧B_val≤(Q t₂).2∧(Q t₁).2≤A_val∧B_val<A_val)) :
  let A:ℂ:=(A_val:ℂ)+(p.re:ℂ)*I;let B:ℂ:=(B_val:ℂ)+(p.re:ℂ)*I;(∀ t∈Icc t₁ t₂,_c (Q t)∈_i A B ∧∃ c:ℝ,0<c∧deriv (fun r=>_c (Q r)) t=c•(B-A)) ∧
  InjOn (fun r=>_c (Q r)) (Icc t₁ t₂):=by
 intro A B;have a0:ContDiff ℝ ∞ (fun r=>(Q r).1.re):=reCLM.contDiff.comp (contDiff_fst.comp hQ);have h0:∀ t∈Icc t₁ t₂,deriv (fun r=>(Q r).1.re) t=0:=fun t ht=>by
  have h6:Continuous (deriv (fun r=>(Q r).1.re)) :=
   (a0.fderiv_right (m:=0) (by decide)).continuous.clm_apply continuous_const
  by_cases h7 : t<t₂
  ·by_cases b1 : t₁<t
   ·have h5:(fun r=>(Q r).1.re) =ᶠ[nhds t] (fun _=>p.re):=by
     filter_upwards [isOpen_Ioo.mem_nhds (⟨b1,h7⟩:t∈Ioo t₁ t₂)] with s hs
     rw[hQ_fst s ⟨hs.1.le,hs.2.le⟩]
    rw[h5.deriv_eq];simp
   ·have b3:t=t₁:=le_antisymm (le_of_not_gt b1) ht.1;subst t
    have a9:∀ᶠ s in nhdsWithin t₁ (Ioi t₁),deriv (fun r=>(Q r).1.re) s=0:=by
     filter_upwards [Ioo_mem_nhdsGT ht12] with s hs
     have h5:(fun r=>(Q r).1.re) =ᶠ[nhds s] (fun _=>p.re):=by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu;rw[hQ_fst u ⟨hu.1.le,hu.2.le⟩]
     rw[h5.deriv_eq];simp
    exact tendsto_nhds_unique (h6.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (tendsto_const_nhds.congr' (a9.mono fun _ h=>h.symm))
  ·have b3:t=t₂:=le_antisymm ht.2 (le_of_not_gt h7);subst t
   have a6:∀ᶠ s in nhdsWithin t₂ (Iio t₂),deriv (fun r=>(Q r).1.re) s=0:=by
    filter_upwards [Ioo_mem_nhdsLT ht12] with s hs
    have h5:(fun r=>(Q r).1.re) =ᶠ[nhds s] (fun _=>p.re):=by
     filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu;rw[hQ_fst u ⟨hu.1.le,hu.2.le⟩]
    rw[h5.deriv_eq];simp
   exact tendsto_nhds_unique (h6.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (tendsto_const_nhds.congr' (a6.mono fun _ h=>h.symm))
 have l:∀ t∈Icc t₁ t₂,deriv (fun r=>_c (Q r)) t=((deriv (fun r=>(Q r).2) t:ℝ):ℂ):=fun t ht=>by
  have hd:=_c.hasFDerivAt.comp_hasDerivAt t (hQ.differentiable (by decide) t).hasDerivAt;have b8:(deriv Q t).1.re=deriv (fun r=>(Q r).1.re) t :=
   ((reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).hasFDerivAt.comp_hasDerivAt t
    (hQ.differentiable (by decide) t).hasDerivAt).deriv.symm
  have b7:(deriv Q t).2=deriv (fun r=>(Q r).2) t :=
   ((ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt t
    (hQ.differentiable (by decide) t).hasDerivAt).deriv.symm
  change deriv (⇑_c ∘ Q) t=_;rw[hd.deriv,_a9,b8,b7,h0 t ht];simp
 have h9:B-A=((B_val-A_val:ℝ):ℂ):=by apply Complex.ext <;> simp[A,B]
 have q:ContinuousOn (fun r=>(Q r).2) (Icc t₁ t₂):=(contDiff_snd.comp hQ).continuous.continuousOn;have k:ContDiff ℝ ∞ (fun r=>(Γ r).2):=contDiff_snd.comp hΓ;have o:∀ t∈Icc t₁ t₂,∀ δ₀>0,∃ u₁ u₂,u₁∈Icc t₁ t₂∧u₂∈Icc t₁ t₂∧u₁<u₂ ∧
   ∀ u∈Icc u₁ u₂,dist u t<δ₀:=fun t ht δ₀ h8=>by
  by_cases h7 : t<t₂
  ·set ε₀:=min (δ₀ / 2) ((t₂ - t)/2)
   have hε:0<ε₀:=lt_min (by positivity) (by linarith);refine⟨t,t+ε₀,ht,⟨by linarith[ht.1],by linarith[min_le_right (δ₀ / 2) ((t₂ - t)/2)]⟩,by linarith,fun u hu=>?_⟩
   rw[dist_eq,abs_of_nonneg (by linarith[hu.1])];linarith[hu.2,min_le_left (δ₀ / 2) ((t₂ - t)/2)]
  ·set ε₀:=min (δ₀ / 2) ((t-t₁)/2)
   have hε:0<ε₀:=lt_min (by positivity) (by linarith[le_of_not_gt h7]);refine⟨t - ε₀,t,⟨by linarith[min_le_right (δ₀ / 2) ((t-t₁)/2)],by linarith[ht.2]⟩,ht,by linarith,fun u hu=>?_⟩
   rw[dist_eq,abs_of_nonpos (by linarith[hu.2])];linarith[hu.1,min_le_left (δ₀ / 2) ((t-t₁)/2)]
 rcases hmono with ⟨hm,b2,b0,c0⟩ | ⟨ha,hloB,hhiA,hBA_lt⟩
 ·have w:∀ t∈Icc t₁ t₂,0<deriv (fun r=>(Q r).2) t:=fun t ht=>by
   have b5:0≤deriv (fun r=>(Γ r).2) t:=by
    by_contra a1;push Not at a1
    have h4:∀ᶠ u in nhds t,deriv (fun r=>(Γ r).2) u<0 :=
     ((k.fderiv_right (m:=0) (by decide)).continuous.clm_apply continuous_const).continuousAt.eventually (Iio_mem_nhds a1)
    rw[Metric.eventually_nhds_iff] at h4;obtain⟨δ₀,h8,a8⟩:=h4;obtain⟨u₁,u₂,a4,a5,e,hd⟩:=o t ht δ₀ h8;have a3:=strictAntiOn_of_deriv_neg (convex_Icc _ _) k.continuous.continuousOn fun u hu =>
     a8 (hd u (interior_subset hu))
    linarith[a3 ⟨le_rfl,e.le⟩ ⟨e.le,le_rfl⟩ e,hm.monotoneOn a4 a5 e.le]
   have h1:=hm_col t ht;rw[abs_of_nonneg b5] at h1;have h2:=hdiff t ht;rw[abs_lt] at h2;linarith
  have i:StrictMonoOn (fun r=>(Q r).2) (Icc t₁ t₂) :=strictMonoOn_of_deriv_pos (convex_Icc _ _) q fun t ht=>w t (interior_subset ht);refine⟨fun t ht=>⟨?_,?_⟩,fun x hx y hy hxy=>i.injOn hx hy (by simpa[_a1] using congrArg Complex.re hxy)⟩
  ·have b4:A_val≤(Q t).2:=le_trans b2 (i.monotoneOn ⟨le_rfl,ht12.le⟩ ht ht.1)
   have b6:(Q t).2≤B_val:=le_trans (i.monotoneOn ht ⟨ht12.le,le_rfl⟩ ht.2) b0;refine⟨((Q t).2-A_val)/(B_val-A_val),⟨div_nonneg (by linarith) (by linarith),by rw[div_le_one (by linarith)];linarith⟩,?_⟩
   rw[h9];apply Complex.ext
   ·simp only[add_re,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero,A,_a1,Complex.I_re]
    field_simp[(show B_val-A_val≠0 by linarith)];ring
   ·simp only[A,add_im,mul_im,ofReal_re,ofReal_im,Complex.I_im,Complex.I_re,_a6,hQ_fst t ht];ring
  ·refine⟨deriv (fun r=>(Q r).2) t/(B_val-A_val),div_pos (w t ht) (by linarith),?_⟩
   rw[l t ht,h9,real_smul,← ofReal_mul,div_mul_cancel₀ _ (show B_val-A_val≠0 by linarith)]
 ·have v:∀ t∈Icc t₁ t₂,deriv (fun r=>(Q r).2) t<0:=fun t ht=>by
   have b9:deriv (fun r=>(Γ r).2) t≤0:=by
    by_contra a2;push Not at a2
    have h3:∀ᶠ u in nhds t,0<deriv (fun r=>(Γ r).2) u :=
     ((k.fderiv_right (m:=0) (by decide)).continuous.clm_apply continuous_const).continuousAt.eventually (Ioi_mem_nhds a2)
    rw[Metric.eventually_nhds_iff] at h3;obtain⟨δ₀,h8,a7⟩:=h3;obtain⟨u₁,u₂,a4,a5,e,hd⟩:=o t ht δ₀ h8;have hmono':=strictMonoOn_of_deriv_pos (convex_Icc _ _) k.continuous.continuousOn fun u hu =>
     a7 (hd u (interior_subset hu))
    linarith[hmono' ⟨le_rfl,e.le⟩ ⟨e.le,le_rfl⟩ e,ha.antitoneOn a4 a5 e.le]
   have h1:=hm_col t ht;rw[abs_of_nonpos b9] at h1;have h2:=hdiff t ht;rw[abs_lt] at h2;linarith
  have j:StrictAntiOn (fun r=>(Q r).2) (Icc t₁ t₂) :=strictAntiOn_of_deriv_neg (convex_Icc _ _) q fun t ht=>v t (interior_subset ht);refine⟨fun t ht=>⟨?_,?_⟩,fun x hx y hy hxy=>j.injOn hx hy (by simpa[_a1] using congrArg Complex.re hxy)⟩
  ·have b6:(Q t).2≤A_val:=le_trans (j.antitoneOn ⟨le_rfl,ht12.le⟩ ht ht.1) hhiA
   have b4:B_val≤(Q t).2:=le_trans hloB (j.antitoneOn ht ⟨ht12.le,le_rfl⟩ ht.2);refine⟨((Q t).2-A_val)/(B_val-A_val),⟨div_nonneg_of_nonpos (by linarith) (by linarith),by rw[div_le_one_of_neg (by linarith)];linarith⟩,?_⟩
   rw[h9];apply Complex.ext
   ·simp only[add_re,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero,A,_a1,Complex.I_re]
    field_simp[(show B_val-A_val≠0 by linarith)];ring
   ·simp only[A,add_im,mul_im,ofReal_re,ofReal_im,Complex.I_im,Complex.I_re,_a6,hQ_fst t ht];ring
  ·refine⟨deriv (fun r=>(Q r).2) t/(B_val-A_val),div_pos_of_neg_of_neg (v t ht) (by linarith),?_⟩
   rw[l t ht,h9,real_smul,← ofReal_mul,div_mul_cancel₀ _ (show B_val-A_val≠0 by linarith)]
structure _bl {K:Knot} {w:ℕ} (C:_P K w) (δ_target:ℝ) where
 hw_pos:0<w
 Γ:Fin w→ℝ→ℂ × ℝ
 Q:Fin w→ℝ→ℂ × ℝ
 hΓ_cd:∀ j,ContDiff ℝ ∞ (Γ j)
 hQ_cd:∀ j,ContDiff ℝ ∞ (Q j)
 hΓ_eq:∀ j,∀ t∈Icc (C.b₁ j) (_a hw_pos C.a₁ j),
  Γ j t=((lift C.S.L t).1,_d (lift C.S.L t).2)
 hQ_eq_L:∀ j,∀ t≤C.b_mid j,Q j t=Γ j t
 hQ_eq_R:∀ j,∀ t,_a hw_pos C.a_mid j≤t → Q j t=Γ j t
 hQ_close:∀ j,∀ t∈Icc (C.b₁ j) (_a hw_pos C.a₁ j),
  ‖Q j t - Γ j t‖<δ_target∧‖deriv (Q j) t-deriv (Γ j) t‖<δ_target
 hQ_ang_mid:∀ j,∀ t∈Icc (C.b_mid j) (_a hw_pos C.a_mid j),
  (Q j t).2∈Ioo (C.S.η / 2) (2*π - C.S.η / 2)
 M:Fin w→ℕ
 h:Fin w→ℝ
 hh_pos:∀ j,0<h j
 kL:Fin w→ℕ
 kR:Fin w→ℕ
 n_int:Fin w→ℕ
 hn_int_eq:∀ j,kL j+(n_int j+2)=kR j
 hkL_bounds:∀ j,4≤kL j∧C.b_buf j+3*h j<C.b_mid j+(kL j:ℝ)*h j ∧
  C.b_mid j+(kL j:ℝ)*h j≤C.S.b j
 hkR_bounds:∀ j,_a hw_pos C.S.a j<C.b_mid j+(kR j:ℝ)*h j ∧
  C.b_mid j+(kR j:ℝ)*h j<_a hw_pos C.a_buf j-3*h j ∧
  kL j+4≤kR j∧kR j+3≤M j+1
 V:(j:Fin w) → Fin (M j+2)→ℂ × ℝ
 ρ:ℝ
 hρ_pos:0<ρ
 hρ_le_h4:∀ j,ρ≤h j/4
 hQ_eq_P:∀ j,∀ t∈Icc (C.b_buf j) (_a hw_pos C.a_buf j),
  Q j t=_r (M j) (C.b_mid j) (h j) ρ (V j) t
 hV_unpert:∀ j (k:Fin (M j+2)),(k.val≤kL j∨kR j≤k.val) →
  V j k=Γ j (C.b_mid j+(k.val:ℝ)*h j)
 pts₀:Finset ℂ
 segs₀:Finset (ℂ × ℂ)
 pts':Finset ℂ
 segs':Finset (ℂ × ℂ)
 Qch:(j:Fin w) → Fin (n_int j+3)→ℂ
 hpts_sub:pts₀⊆pts'
 hsegs_sub:segs₀⊆segs'
 hGP':_b5 pts' segs'
 hQch0:∀ j,Qch j 0=_c (Γ j (C.b_mid j+(kL j:ℝ)*h j))
 hQch_last:∀ j,Qch j (Fin.last (n_int j+2))=_c (Γ j (C.b_mid j+(kR j:ℝ)*h j))
 hQch_segs:∀ j (i:Fin (n_int j+2)),(Qch j i.castSucc,Qch j i.succ)∈segs'
 hQch_inj:∀ j,Function.Injective (Qch j)
 hQch_disj:∀ j₁ j₂,j₁≠j₂→∀ i₁ i₂,Qch j₁ i₁≠Qch j₂ i₂
 hQch_fresh:∀ j (i:Fin (n_int j+1)),Qch j i.castSucc.succ∉pts₀
 hsegs'_class:∀ e∈segs',e∈segs₀∨∃(j:Fin w) (i:Fin (n_int j+2)),e=(Qch j i.castSucc,Qch j i.succ)
 hV2_chain:∀ j (i:Fin (n_int j+3)),
  _c (V j ⟨kL j+i.val,by have:=hn_int_eq j;have:=(hkR_bounds j).2.2.2;have:=i.isLt;omega⟩)=Qch j i
 hpts₀_mem:∀ j,_c (Γ j (C.b₁ j))∈pts₀∧_c (Γ j (C.b_mid j+(kL j:ℝ)*h j))∈pts₀ ∧
  _c (Γ j (C.b_mid j+(kR j:ℝ)*h j))∈pts₀∧_c (Γ j (_a hw_pos C.a₁ j))∈pts₀
 hsegs₀_mem:∀ j,(_c (Γ j (C.b₁ j)),_c (Γ j (C.b_mid j+(kL j:ℝ)*h j)))∈segs₀ ∧
  (_c (Γ j (C.b_mid j+(kR j:ℝ)*h j)),_c (Γ j (_a hw_pos C.a₁ j)))∈segs₀
 hsegs₀_class:∀ e∈segs₀,(∃ j,e=(_c (Γ j (C.b₁ j)),_c (Γ j (C.b_mid j+(kL j:ℝ)*h j)))) ∨
  (∃ j,e=(_c (Γ j (C.b_mid j+(kR j:ℝ)*h j)),_c (Γ j (_a hw_pos C.a₁ j))))
 hcol_disj_LL:∀ i j,i≠j → Disjoint (_i (_c (Γ i (C.b₁ i))) (_c (Γ i (C.b_mid i+(kL i:ℝ)*h i))))
  (_i (_c (Γ j (C.b₁ j))) (_c (Γ j (C.b_mid j+(kL j:ℝ)*h j))))
 hcol_disj_RR:∀ i j,i≠j → Disjoint (_i (_c (Γ i (C.b_mid i+(kR i:ℝ)*h i))) (_c (Γ i (_a hw_pos C.a₁ i))))
  (_i (_c (Γ j (C.b_mid j+(kR j:ℝ)*h j))) (_c (Γ j (_a hw_pos C.a₁ j))))
 hcol_disj_LR:∀ i j,Disjoint (_i (_c (Γ i (C.b₁ i))) (_c (Γ i (C.b_mid i+(kL i:ℝ)*h i))))
  (_i (_c (Γ j (C.b_mid j+(kR j:ℝ)*h j))) (_c (Γ j (_a hw_pos C.a₁ j))))
 hAL_ne_BL:∀ j,_c (Γ j (C.b₁ j))≠_c (Γ j (C.b_mid j+(kL j:ℝ)*h j))
 hAR_ne_BR:∀ j,_c (Γ j (C.b_mid j+(kR j:ℝ)*h j))≠_c (Γ j (_a hw_pos C.a₁ j))
 d_sep:ℝ
 hd_sep_pos:0<d_sep
 hd_vv:∀ v₁∈pts',∀ v₂∈pts',v₁≠v₂ → d_sep≤‖v₁ - v₂‖
 hd_vs:∀ v∈pts',∀ e∈segs',v≠e.1 → v≠e.2→∀ z∈_i e.1 e.2,d_sep≤‖v-z‖
 U_max:ℝ
 hU_le:∀ j (k:Fin (M j+1)),‖(h j)⁻¹•(_c (V j k.succ)-_c (V j k.castSucc))‖≤U_max
 hρ_ball:4*ρ*U_max<d_sep/4
 hord:∀ j,C.b₁ j<C.b_mid j∧C.b_mid j<C.b_buf j∧C.b_buf j<C.S.b j ∧
  C.S.b j<_a hw_pos C.S.a j∧_a hw_pos C.S.a j<_a hw_pos C.a_buf j ∧
  _a hw_pos C.a_buf j<_a hw_pos C.a_mid j∧_a hw_pos C.a_mid j<_a hw_pos C.a₁ j
 hΓ_fst_L:∀ j,∀ t∈Icc (C.b₁ j) (C.S.b j),(Γ j t).1=C.S.p j
 hΓ_fst_R:∀ j,∀ t∈Icc (_a hw_pos C.S.a j) (_a hw_pos C.a₁ j),(Γ j t).1=C.S.p (_N hw_pos j)
 m_col:Fin w→ℝ
 hm_colL:∀ j,∀ t∈Icc (C.b₁ j) (C.S.b j),m_col j≤|deriv (fun u=>(Γ j u).2) t|
 hm_colR:∀ j,∀ t∈Icc (_a hw_pos C.S.a j) (_a hw_pos C.a₁ j),m_col j≤|deriv (fun u=>(Γ j u).2) t|
 hcol_der_diff:∀ j,∀ t∈Icc (C.b₁ j) (_a hw_pos C.a₁ j),
  |deriv (fun r=>(Q j r).2) t-deriv (fun r=>(Γ j r).2) t| < m_col j/2
 hQ_fst_L:∀ j,∀ t∈Icc (C.b₁ j) (C.b_mid j+(kL j:ℝ)*h j - ρ),(Q j t).1=C.S.p j
 hQ_fst_R:∀ j,∀ t∈Icc (C.b_mid j+(kR j:ℝ)*h j+ρ) (_a hw_pos C.a₁ j),(Q j t).1=C.S.p (_N hw_pos j)
structure _d9 {K:Knot} {w:ℕ} (C:_P K w) (δ_target:ℝ) where
 hw_pos:0<w
 hord:∀ j,C.b₁ j<C.b_mid j∧C.b_mid j<C.b_buf j∧C.b_buf j<C.S.b j ∧
  C.S.b j<_a hw_pos C.S.a j∧_a hw_pos C.S.a j<_a hw_pos C.a_buf j ∧
  _a hw_pos C.a_buf j<_a hw_pos C.a_mid j∧_a hw_pos C.a_mid j<_a hw_pos C.a₁ j
 Γ:Fin w→ℝ→ℂ × ℝ
 hΓ_cd:∀ j,ContDiff ℝ ∞ (Γ j)
 hΓ_eq:∀ j,∀ t∈Icc (C.b₁ j) (_a hw_pos C.a₁ j),
  Γ j t=((lift C.S.L t).1,_d (lift C.S.L t).2)
 α:Fin w→ℝ→ℝ
 hα_cd:∀ j,ContDiff ℝ ∞ (α j)
 hα_rng:∀ j t,α j t∈Icc (0:ℝ) 1
 hα_zeroL:∀ j,∀ t≤C.b_mid j,α j t=0
 hα_zeroR:∀ j,∀ t,_a hw_pos C.a_mid j≤t→α j t=0
 hα_one:∀ j,∀ t∈Icc (C.b_buf j) (_a hw_pos C.a_buf j),α j t=1
 K_α:Fin w→ℝ
 m_col:Fin w→ℝ
 μ_ang:Fin w→ℝ
 hK_nn:∀ j,0≤K_α j
 hm_col_pos:∀ j,0 < m_col j
 hμ_pos:∀ j,0<μ_ang j
 hK_le:∀ j,∀ t∈Icc (C.b_mid j) (_a hw_pos C.a_mid j),|deriv (α j) t|≤K_α j
 hm_colL:∀ j,∀ t∈Icc (C.b₁ j) (C.S.b j),m_col j≤|deriv (fun u=>(Γ j u).2) t|
 hm_colR:∀ j,∀ t∈Icc (_a hw_pos C.S.a j) (_a hw_pos C.a₁ j),m_col j≤|deriv (fun u=>(Γ j u).2) t|
 hμ_bound:∀ j,∀ t∈Icc (C.b_mid j) (_a hw_pos C.a_mid j),
  C.S.η / 2+μ_ang j≤(Γ j t).2∧(Γ j t).2≤2*π - C.S.η / 2 - μ_ang j
 ε_arc:Fin w→ℝ
 hε_pos:∀ j,0<ε_arc j
 hε_target:∀ j,ε_arc j≤δ_target/(K_α j+2)
 hε_mcol:∀ j,ε_arc j ≤ m_col j/(2*(K_α j+2))
 hε_μ:∀ j,ε_arc j≤μ_ang j/2
 M:Fin w→ℕ
 δ_v:Fin w→ℝ
 h:Fin w→ℝ
 hδ_v_pos:∀ j,0<δ_v j
 hh_pos:∀ j,0<h j
 hm_mul:∀ j,((M j+1:ℕ):ℝ)*h j=_a hw_pos C.a_mid j-C.b_mid j
 happrox:∀ j (V:Fin (M j+2)→ℂ × ℝ),
  (∀ k:Fin (M j+2),‖V k - Γ j (C.b_mid j+(k.val:ℝ)*h j)‖≤δ_v j) →
  ∀ ρ:ℝ,0<ρ→ρ≤h j/4 →
   ∀ t∈Icc (C.b_mid j) (_a hw_pos C.a_mid j),
    ‖_r (M j) (C.b_mid j) (h j) ρ V t - Γ j t‖<ε_arc j ∧
    ‖deriv (_r (M j) (C.b_mid j) (h j) ρ V) t-deriv (Γ j) t‖<ε_arc j
 kL:Fin w→ℕ
 kR:Fin w→ℕ
 hkL_bounds:∀ j,4≤kL j∧C.b_buf j+3*h j<C.b_mid j+(kL j:ℝ)*h j ∧
  C.b_mid j+(kL j:ℝ)*h j≤C.S.b j
 hkR_bounds:∀ j,_a hw_pos C.S.a j<C.b_mid j+(kR j:ℝ)*h j ∧
  C.b_mid j+(kR j:ℝ)*h j<_a hw_pos C.a_buf j-3*h j ∧
  kL j+4≤kR j∧kR j+3≤M j+1
lemma _dk {K:Knot} {w:ℕ} (C:_P K w) {δ_target:ℝ} (hδ_target:0<δ_target) :
  Nonempty (_d9 C δ_target):=by
 classical
 have hw_pos:0<w:=by have:=C.hw;omega
 set S:=C.S;set tL:Fin w→ℝ:=C.b₁;set e:Fin w→ℝ:=C.b_mid;set bb:Fin w→ℝ:=C.b_buf;set sb:Fin w→ℝ:=S.b;set sa:Fin w→ℝ:=_a hw_pos S.a;set ab:Fin w→ℝ:=_a hw_pos C.a_buf;set am:Fin w→ℝ:=_a hw_pos C.a_mid;set tR:Fin w→ℝ:=_a hw_pos C.a₁;have h5:∀(f g:Fin w→ℝ),(∀ j,f j<g j) →
   ∀ j,_a hw_pos f j<_a hw_pos g j:=by
  intro f g e3 j;unfold _a;split_ifs with h
  ·exact e3 ⟨j.val+1,h⟩
  ·linarith[e3 ⟨0,hw_pos⟩]
 have d0:∀ j:Fin w,sb j < sa j:=fun j=>by
  dsimp[sb,sa,_a];split_ifs with h
  ·exact S.hordered j h
  ·have hj:j=⟨w-1,by omega⟩:=Fin.ext (by dsimp;have:=j.isLt;omega)
   rw[hj];exact S.hwrap hw_pos
 have hord:∀ j:Fin w,tL j<e j∧e j<bb j∧bb j < sb j ∧
   sb j < sa j∧sa j<ab j∧ab j<am j∧am j<tR j:=fun j =>
  ⟨(C.hchain j).2.2.2.2.1,(C.hchain j).2.2.2.2.2.1,(C.hchain j).2.2.2.2.2.2,d0 j,h5 S.a C.a_buf (fun k=>(C.hchain k).1) j,h5 C.a_buf C.a_mid (fun k=>(C.hchain k).2.1) j,h5 C.a_mid C.a₁ (fun k=>(C.hchain k).2.2.1) j⟩
 have a0:Continuous (fun t:ℝ=>‖(lift S.L t).2‖ - (lift S.L t).2.re) :=
  (continuous_snd.comp S.smooth.2.1.continuous).norm.sub
   (Complex.continuous_re.comp (continuous_snd.comp S.smooth.2.1.continuous))
 have l:∀ j,∀ t∈Icc (tL j) (tR j),0<‖(lift S.L t).2‖ - (lift S.L t).2.re:=by
  intro j t v;have b4:(lift S.L t).2≠0:=S.inAxis (exp t);have e2:=C.hcomp_arg j t v;refine _b1 b4 ?_
  rintro⟨d8,e1⟩
  have h0:Complex.arg (lift S.L t).2=0:=arg_eq_zero_iff.mpr ⟨e1.le,d8⟩;rw[h0,abs_zero] at e2;linarith[S.hη_pos]
 have b6:∀ j:Fin w,∃ δ_e:ℝ,0<δ_e ∧
   ∀ t∈Icc (tL j-2*δ_e) (tR j+2*δ_e),0<‖(lift S.L t).2‖ - (lift S.L t).2.re:=by
  intro j;have c4:∀ᶠ t in nhds (tL j),0<‖(lift S.L t).2‖ - (lift S.L t).2.re :=a0.continuousAt.eventually (Ioi_mem_nhds (l j (tL j) ⟨le_rfl,by linarith[(hord j).1,(hord j).2.1,(hord j).2.2.1,(hord j).2.2.2.1,(hord j).2.2.2.2.1,(hord j).2.2.2.2.2.1,(hord j).2.2.2.2.2.2]⟩));have c3:∀ᶠ t in nhds (tR j),0<‖(lift S.L t).2‖ - (lift S.L t).2.re :=a0.continuousAt.eventually (Ioi_mem_nhds (l j (tR j) ⟨by linarith[(hord j).1,(hord j).2.1,(hord j).2.2.1,(hord j).2.2.2.1,(hord j).2.2.2.2.1,(hord j).2.2.2.2.2.1,(hord j).2.2.2.2.2.2],le_rfl⟩));rw[Metric.eventually_nhds_iff] at c4 c3;obtain⟨r₁,f8,e4⟩:=c4;obtain⟨r₂,g0,f4⟩:=c3;refine⟨min (r₁ / 3) (r₂ / 3),lt_min (by positivity) (by positivity),fun t v=>?_⟩
  by_cases h1 : t<tL j
  ·exact e4 (by rw[dist_eq,abs_of_neg (by linarith)];linarith[v.1,min_le_left (r₁ / 3) (r₂ / 3)])
  ·by_cases h2 : tR j<t
   ·exact f4 (by rw[dist_eq,abs_of_pos (by linarith)];linarith[v.2,min_le_right (r₁ / 3) (r₂ / 3)])
   ·exact l j t ⟨le_of_not_gt h1,le_of_not_gt h2⟩
 choose δ_e hδ_e_pos hδ_e_den using b6;let cl:Fin w→ℝ→ℝ:=fun j t=>_aq (tL j-2*δ_e j) (tR j+2*δ_e j) (δ_e j) t;let Γ:Fin w→ℝ→ℂ × ℝ:=fun j t=>((lift S.L (cl j t)).1,_d (lift S.L (cl j t)).2);have hΓ_cd:∀ j,ContDiff ℝ ∞ (Γ j):=fun j=>by
  have b0:ContDiff ℝ ∞ (cl j):=_d7 _ _ _;have h1:ContDiff ℝ ∞ (fun t=>(lift S.L (cl j t)).1) :=contDiff_fst.comp (S.smooth.2.1.comp b0);have h2:ContDiff ℝ ∞ (fun t=>_d (lift S.L (cl j t)).2):=by
   rw[contDiff_iff_contDiffAt];intro t;have b7:cl j t∈Icc (tL j-2*δ_e j) (tR j+2*δ_e j) :=
    _de (hδ_e_pos j) (by linarith[(hord j).1,(hord j).2.1,(hord j).2.2.1,(hord j).2.2.2.1,(hord j).2.2.2.2.1,(hord j).2.2.2.2.2.1,(hord j).2.2.2.2.2.2,hδ_e_pos j])
   have f6:=hδ_e_den j (cl j t) b7;have b4:(lift S.L (cl j t)).2≠0:=S.inAxis (exp (cl j t));have e0:¬((lift S.L (cl j t)).2.im=0∧0<(lift S.L (cl j t)).2.re):=by
    rintro⟨d8,e1⟩
    have f5:‖(lift S.L (cl j t)).2‖=(lift S.L (cl j t)).2.re:=by
     have f7:‖(lift S.L (cl j t)).2‖^2=(lift S.L (cl j t)).2.re^2:=by rw[sq_norm,normSq_apply,d8];ring
     nlinarith[norm_nonneg (lift S.L (cl j t)).2]
    linarith
   exact ContDiffAt.comp (g:=_d) (f:=fun r=>(lift S.L (cl j r)).2) t (_a8 b4 e0) ((contDiff_snd.comp (S.smooth.2.1.comp b0)).contDiffAt)
  exact h1.prodMk h2
 have h6:∀ j,∀ t∈Icc (tL j - δ_e j) (tR j+δ_e j),
   Γ j t=((lift S.L t).1,_d (lift S.L t).2):=fun j t v=>by
  have f3:cl j t=t:=_dp (hδ_e_pos j) (by linarith[v.1]) (by linarith[v.2]);simp[Γ,f3]
 have hΓ_eq:∀ j,∀ t∈Icc (tL j) (tR j),
   Γ j t=((lift S.L t).1,_d (lift S.L t).2):=fun j t v =>
  h6 j t ⟨by linarith[v.1,hδ_e_pos j],by linarith[v.2,hδ_e_pos j]⟩
 have s:∀ j,∀ t∈Icc (tL j) (tR j),
   deriv (fun u=>(Γ j u).2) t=deriv (fun u=>_d (lift S.L u).2) t:=fun j t v=>by
  have e6:(fun u=>(Γ j u).2) =ᶠ[nhds t] (fun u=>_d (lift S.L u).2):=by
   have b7:t∈Ioo (tL j - δ_e j) (tR j+δ_e j) :=⟨by linarith[v.1,hδ_e_pos j],by linarith[v.2,hδ_e_pos j]⟩;filter_upwards [isOpen_Ioo.mem_nhds b7] with u hu
   exact congrArg Prod.snd (h6 j u ⟨hu.1.le,hu.2.le⟩)
  exact e6.deriv_eq
 let α:Fin w→ℝ→ℝ:=fun j t =>
  _w ((t-e j)/(bb j-e j))*_w ((am j-t)/(am j-ab j))
 have hα_cd:∀ j,ContDiff ℝ ∞ (α j):=fun j =>
  (_K.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
   (_K.comp ((contDiff_const.sub contDiff_id).div_const _))
 have hα_rng:∀ j t,α j t∈Icc (0:ℝ) 1:=fun j t=>by
  have h1:=_G ((t-e j)/(bb j-e j));have h2:=_G ((am j-t)/(am j-ab j));exact⟨mul_nonneg h1.1 h2.1,mul_le_one₀ h1.2 h2.1 h2.2⟩
 have hα_zeroL:∀ j,∀ t≤e j,α j t=0:=fun j t v=>by
  have h1:(t-e j)/(bb j-e j)≤0 :=div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith[(hord j).2.1]);simp[α,_2 h1]
 have hα_zeroR:∀ j,∀ t,am j≤t→α j t=0:=fun j t v=>by
  have h1:(am j-t)/(am j-ab j)≤0 :=div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith[(hord j).2.2.2.2.2.1]);simp[α,_2 h1]
 have hα_one:∀ j,∀ t∈Icc (bb j) (ab j),α j t=1:=fun j t v=>by
  have h1:1≤(t-e j)/(bb j-e j):=by rw[one_le_div (by linarith[(hord j).2.1])];linarith[v.1]
  have h2:1≤(am j-t)/(am j-ab j):=by rw[one_le_div (by linarith[(hord j).2.2.2.2.2.1])];linarith[v.2]
  simp[α,_W h1,_W h2]
 have a4:∀ j:Fin w,∃(K_α m_col μ_ang:ℝ),0≤K_α∧0 < m_col∧0<μ_ang ∧(∀ t∈Icc (e j) (am j),|deriv (α j) t|≤K_α) ∧(∀ t∈Icc (tL j) (sb j),m_col≤|deriv (fun u=>(Γ j u).2) t|) ∧(∀ t∈Icc (sa j) (tR j),m_col≤|deriv (fun u=>(Γ j u).2) t|) ∧
   (∀ t∈Icc (e j) (am j),S.η / 2+μ_ang≤(Γ j t).2∧(Γ j t).2≤2*π - S.η / 2 - μ_ang):=by
  intro j;have b3:Continuous (deriv (α j)) :=
   ((hα_cd j).fderiv_right (m:=0) (by decide)).continuous.clm_apply continuous_const
  have a8:e j≤am j:=by linarith[(hord j).2.1,(hord j).2.2.1,(hord j).2.2.2.1,(hord j).2.2.2.2.1,(hord j).2.2.2.2.2.1]
  obtain⟨tK,-,f1⟩:=isCompact_Icc.exists_isMaxOn (⟨e j,le_rfl,a8⟩:(Icc (e j) (am j)).Nonempty) b3.abs.continuousOn;have a3:ContDiff ℝ ∞ (fun u=>(Γ j u).2):=contDiff_snd.comp (hΓ_cd j);have h7:Continuous (deriv (fun u=>(Γ j u).2)) :=
   (a3.fderiv_right (m:=0) (by decide)).continuous.clm_apply continuous_const
  have a7:tL j ≤ sb j:=by linarith[(hord j).1,(hord j).2.1,(hord j).2.2.1]
  have a9:sa j≤tR j:=by linarith[(hord j).2.2.2.2.1,(hord j).2.2.2.2.2.1,(hord j).2.2.2.2.2.2]
  obtain⟨t1,a1,c1⟩:=isCompact_Icc.exists_isMinOn (⟨tL j,le_rfl,a7⟩:(Icc (tL j) (sb j)).Nonempty) h7.abs.continuousOn;obtain⟨t2,h8,c6⟩:=isCompact_Icc.exists_isMinOn (⟨sa j,le_rfl,a9⟩:(Icc (sa j) (tR j)).Nonempty) h7.abs.continuousOn;have b8:0 < |deriv (fun u=>(Γ j u).2) t1|:=by
   rw[abs_pos,s j t1 ⟨a1.1,by linarith[a1.2,(hord j).2.2.2.1,a9]⟩];exact C.hcolL_deriv j t1 a1
  have c0:0 < |deriv (fun u=>(Γ j u).2) t2|:=by
   rw[abs_pos,s j t2 ⟨by linarith[h8.1,a7,(hord j).2.2.2.1],h8.2⟩];exact C.hcolR_deriv j t2 h8
  have a5:Continuous (fun t=>min ((Γ j t).2-S.η / 2) ((2*π - S.η / 2)-(Γ j t).2)) :=(a3.continuous.sub continuous_const).min (continuous_const.sub a3.continuous);obtain⟨tm,q,a6⟩:=isCompact_Icc.exists_isMinOn (⟨e j,le_rfl,a8⟩:(Icc (e j) (am j)).Nonempty) a5.continuousOn;have b9:0 < min ((Γ j tm).2-S.η / 2) ((2*π - S.η / 2)-(Γ j tm).2):=by
   have d6:tm∈Icc (tL j) (tR j):=⟨by linarith[(hord j).1,q.1],by linarith[q.2,(hord j).2.2.2.2.2.2]⟩;have b2:exp tm∉⋃ i:Fin w,exp '' Icc (C.a₁ i) (C.b₁ i) :=
    _af C j ⟨by linarith[(hord j).1,q.1],by linarith[q.2,(hord j).2.2.2.2.2.2]⟩
   have h9:S.η / 2 < |Complex.arg (lift S.L tm).2|:=C.hout_arg₁ (exp tm) b2;have b4:(lift S.L tm).2≠0:=S.inAxis (exp tm);have f2:(Γ j tm).2=_d (lift S.L tm).2:=congrArg Prod.snd (hΓ_eq j tm d6);rw[f2];rcases lt_or_gt_of_ne (show Complex.arg (lift S.L tm).2≠0 by
     intro h0;rw[h0,abs_zero] at h9;linarith[S.hη_pos]) with d2 | d1
   ·rw[_y b4 d2]
    rw[abs_of_neg d2] at h9;have f9:=neg_pi_lt_arg (lift S.L tm).2;exact lt_min (by linarith[S.hη_lt,pi_pos]) (by linarith)
   ·rw[_D b4 d1]
    rw[abs_of_pos d1] at h9;have c9:=arg_le_pi (lift S.L tm).2;exact lt_min (by linarith) (by linarith[S.hη_lt,pi_pos])
  refine⟨|deriv (α j) tK|,min |deriv (fun u=>(Γ j u).2) t1| |deriv (fun u=>(Γ j u).2) t2|,min ((Γ j tm).2-S.η / 2) ((2*π - S.η / 2)-(Γ j tm).2),abs_nonneg _,lt_min b8 c0,b9,fun t v=>f1 v,fun t v=>le_trans (min_le_left _ _) (c1 v),fun t v=>le_trans (min_le_right _ _) (c6 v),
   fun t v=>⟨by
    linarith[le_trans (a6 v) (min_le_left ((Γ j t).2-S.η / 2) ((2*π - S.η / 2)-(Γ j t).2))],
    by linarith[le_trans (a6 v) (min_le_right ((Γ j t).2-S.η / 2) ((2*π - S.η / 2)-(Γ j t).2))]⟩⟩
 choose K_α m_col μ_ang hK_nn hm_col_pos hμ_pos hK_le hm_colL hm_colR hμ_bound using a4;let d5:Fin w→ℝ:=fun j =>
  min ((sb j-bb j)/4) (min ((ab j-sa j)/4) ((sa j-sb j)/4))
 have b5:∀ j,0<d5 j:=fun j =>
  lt_min (by linarith[(hord j).2.2.1]) (lt_min (by linarith[(hord j).2.2.2.2.1]) (by linarith[(hord j).2.2.2.1]))
 let ε_arc:Fin w→ℝ:=fun j =>
  min (δ_target/(K_α j+2)) (min (m_col j/(2*(K_α j+2))) (min (μ_ang j/2) (d5 j)))
 have hε_pos:∀ j,0<ε_arc j:=fun j =>
  lt_min (div_pos hδ_target (by linarith[hK_nn j]))
   (lt_min (div_pos (hm_col_pos j) (by linarith[hK_nn j]))
    (lt_min (by linarith[hμ_pos j]) (b5 j)))
 have b1:∀ j:Fin w,∃(M:ℕ) (δ_v:ℝ),4≤M∧0<δ_v ∧
   let h:=(am j-e j)/((M+1:ℕ):ℝ);h<ε_arc j ∧
   ∀(V:Fin (M+2)→ℂ × ℝ),(∀ k:Fin (M+2),‖V k - Γ j (e j+(k.val:ℝ)*h)‖≤δ_v) →
    ∀ ρ:ℝ,0<ρ→ρ≤h/4 →
     ∀ t∈Icc (e j) (am j),‖_r M (e j) h ρ V t - Γ j t‖<ε_arc j ∧
      ‖deriv (_r M (e j) h ρ V) t-deriv (Γ j) t‖<ε_arc j:=fun j =>
  _ct (hΓ_cd j)
   (by linarith[(hord j).2.1,(hord j).2.2.1,(hord j).2.2.2.1,(hord j).2.2.2.2.1,(hord j).2.2.2.2.2.1])
   (hε_pos j)
 choose M δ_v hM4 hδ_v_pos hh_lt happrox using b1;let h:Fin w→ℝ:=fun j=>(am j-e j)/((M j+1:ℕ):ℝ);have hh_pos:∀ j,0<h j:=fun j =>
  div_pos (by linarith[(hord j).2.1,(hord j).2.2.1,(hord j).2.2.2.1,(hord j).2.2.2.2.1,(hord j).2.2.2.2.2.1])
   (by positivity)
 have o:∀ j,h j<d5 j:=fun j =>
  lt_of_lt_of_le (hh_lt j) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
 let kL:Fin w→ℕ:=fun j=>Nat.floor ((sb j-e j)/h j);let kR:Fin w→ℕ:=fun j=>Nat.floor ((sa j-e j)/h j)+1;have hkL_bounds:∀ j,4≤kL j∧bb j+3*h j<e j+(kL j:ℝ)*h j ∧
   e j+(kL j:ℝ)*h j ≤ sb j:=fun j=>by
  have e9:h j<(sb j-bb j)/4:=lt_of_lt_of_le (o j) (min_le_left _ _);have c2:(4:ℝ)<(sb j-e j)/h j:=by rw[lt_div_iff₀ (hh_pos j)];linarith[(hord j).2.1]
  have h4:4≤kL j:=Nat.le_floor c2.le;have c9:(kL j:ℝ)≤(sb j-e j)/h j:=Nat.floor_le (by linarith);have d4:(sb j-e j)/h j<(kL j:ℝ)+1:=Nat.lt_floor_add_one _;have h1:=(le_div_iff₀ (hh_pos j)).mp c9;have h2:=(div_lt_iff₀ (hh_pos j)).mp d4;exact⟨h4,by linarith,by linarith⟩
 have hkR_bounds:∀ j,sa j<e j+(kR j:ℝ)*h j ∧e j+(kR j:ℝ)*h j<ab j-3*h j ∧
   kL j+4≤kR j∧kR j+3≤M j+1:=fun j=>by
  have f0:h j<(ab j-sa j)/4 :=lt_of_lt_of_le (o j) (le_trans (min_le_right _ _) (min_le_left _ _));have e7:h j<(sa j-sb j)/4 :=lt_of_lt_of_le (o j) (le_trans (min_le_right _ _) (min_le_right _ _));have e5:0≤(sa j-e j)/h j:=div_nonneg (by linarith[(hord j).2.1,(hord j).2.2.1,(hord j).2.2.2.1]) (hh_pos j).le;have c9:(Nat.floor ((sa j-e j)/h j):ℝ)≤(sa j-e j)/h j:=Nat.floor_le e5;have d4:(sa j-e j)/h j<(Nat.floor ((sa j-e j)/h j):ℝ)+1:=Nat.lt_floor_add_one _;have h1:=(le_div_iff₀ (hh_pos j)).mp c9;have h2:=(div_lt_iff₀ (hh_pos j)).mp d4;have a2:(kR j:ℝ)=(Nat.floor ((sa j-e j)/h j):ℝ)+1:=by simp[kR]
  have c7:sa j<e j+(kR j:ℝ)*h j:=by rw[a2];linarith
  have c8:e j+(kR j:ℝ)*h j<ab j-3*h j:=by rw[a2];linarith
  have d9:(4:ℝ)<(kR j:ℝ)-(kL j:ℝ):=by
   have h3:=(hkL_bounds j).2.2;nlinarith[hh_pos j]
  have c5:kL j+4≤kR j:=by
   have e8:kL j+4<kR j+1:=by exact_mod_cast (show ((kL j+4:ℕ):ℝ)<((kR j+1:ℕ):ℝ) by push_cast;linarith)
   omega
  have hm_mul:((M j+1:ℕ):ℝ)*h j=am j-e j :=mul_div_cancel₀ _ (by positivity);have d3:((kR j+3:ℕ):ℝ)<((M j+1:ℕ):ℝ):=by
   have h3:((kR j+3:ℕ):ℝ)*h j<((M j+1:ℕ):ℝ)*h j:=by rw[hm_mul];push_cast;linarith[(hord j).2.2.2.2.2.1]
   exact lt_of_mul_lt_mul_right h3 (hh_pos j).le
  have d7:kR j+3≤M j+1:=le_of_lt (by exact_mod_cast d3);exact⟨c7,c8,c5,d7⟩
 exact⟨{
  hw_pos:=hw_pos,hord:=hord
  Γ:=Γ,hΓ_cd:=hΓ_cd,hΓ_eq:=hΓ_eq
  α:=α,hα_cd:=hα_cd,hα_rng:=hα_rng,hα_zeroL:=hα_zeroL,hα_zeroR:=hα_zeroR,hα_one:=hα_one
  K_α:=K_α,m_col:=m_col,μ_ang:=μ_ang
  hK_nn:=hK_nn,hm_col_pos:=hm_col_pos,hμ_pos:=hμ_pos
  hK_le:=hK_le,hm_colL:=hm_colL,hm_colR:=hm_colR,hμ_bound:=hμ_bound
  ε_arc:=ε_arc,hε_pos:=hε_pos
  hε_target:=fun j=>min_le_left _ _
  hε_mcol:=fun j=>le_trans (min_le_right _ _) (min_le_left _ _)
  hε_μ:=fun j=>le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  M:=M,δ_v:=δ_v,h:=h,hδ_v_pos:=hδ_v_pos,hh_pos:=hh_pos
  hm_mul:=fun j=>mul_div_cancel₀ _ (by positivity)
  happrox:=happrox
  kL:=kL,kR:=kR,hkL_bounds:=hkL_bounds,hkR_bounds:=hkR_bounds
 }⟩
lemma _ed {pts':Finset ℂ} {segs':Finset (ℂ × ℂ)} (hGP':_b5 pts' segs') {a b:ℂ} (ha:a∈pts') (hb:b∈pts') (hab:a≠b) :
  ∃ d_sep:ℝ,0<d_sep ∧(∀ v₁∈pts',∀ v₂∈pts',v₁≠v₂ → d_sep≤‖v₁ - v₂‖) ∧
   (∀ v∈pts',∀ e∈segs',v≠e.1 → v≠e.2→∀ z∈_i e.1 e.2,d_sep≤‖v-z‖):=by
 classical
 let k:Finset (ℂ × ℂ):=(pts' ×ˢ pts').filter (fun p=>p.1≠p.2);have o:k.Nonempty:=⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,hab⟩⟩;obtain⟨d_vv,l,q⟩ :=
  _L o (fun p=>‖p.1-p.2‖)
   (fun p hp=>norm_pos_iff.mpr (sub_ne_zero.mpr (mem_filter.mp hp).2))
 let i:Finset (ℂ × (ℂ × ℂ)):=(pts' ×ˢ segs').filter (fun p=>p.1≠p.2.1∧p.1≠p.2.2);have w:∀ p:ℂ × (ℂ × ℂ),∃ r:ℝ,0<r ∧
   (p∈i→∀ z∈_i p.2.1 p.2.2,r≤‖p.1-z‖):=by
  intro p;by_cases hp : p∈i
  ·have hp':=mem_filter.mp hp
   have h0:=mem_product.mp hp'.1;obtain⟨r,hr,h3⟩:=_ay (hGP'.hvert_off p.1 h0.1 p.2 h0.2 hp'.2.1 hp'.2.2);exact⟨r,hr,fun _=>h3⟩
  ·exact⟨1,zero_lt_one,fun h=>absurd h hp⟩
 choose r_vs hr_vs_pos hr_vs_le using w;obtain⟨d_vs,j,s⟩:∃ d_vs:ℝ,0<d_vs ∧
   ∀ v∈pts',∀ e∈segs',v≠e.1 → v≠e.2→∀ z∈_i e.1 e.2,d_vs≤‖v-z‖:=by
  by_cases u : i.Nonempty
  ·obtain⟨d,hd,h4⟩:=_L u r_vs (fun p _=>hr_vs_pos p)
   exact⟨d,hd,fun v hv e he h1 h2 z hz =>
    le_trans (h4 (v,e) (mem_filter.mpr ⟨mem_product.mpr ⟨hv,he⟩,h1,h2⟩))
     (hr_vs_le (v,e) (mem_filter.mpr ⟨mem_product.mpr ⟨hv,he⟩,h1,h2⟩) z hz)⟩
  ·refine⟨1,zero_lt_one,fun v hv e he h1 h2 _ _=>?_⟩
   exact (u ⟨(v,e),mem_filter.mpr ⟨mem_product.mpr ⟨hv,he⟩,h1,h2⟩⟩).elim
 exact⟨min d_vv d_vs,lt_min l j,fun v₁ hv₁ v₂ hv₂ u=>le_trans (min_le_left _ _) (q (v₁,v₂) (mem_filter.mpr ⟨mem_product.mpr ⟨hv₁,hv₂⟩,u⟩)),fun v hv e he h1 h2 z hz=>le_trans (min_le_right _ _) (s v hv e he h1 h2 z hz)⟩
lemma _e2 {K:Knot} {w:ℕ} {C:_P K w} {δ_target:ℝ} (G:_d9 C δ_target) :
  ∃(pts₀:Finset ℂ) (segs₀:Finset (ℂ × ℂ)),(∀ j,∀ t∈Icc (C.b₁ j) (C.S.b j),(G.Γ j t).1=C.S.p j) ∧(∀ j,∀ t∈Icc (_a G.hw_pos C.S.a j) (_a G.hw_pos C.a₁ j),(G.Γ j t).1=C.S.p (_N G.hw_pos j)) ∧(∀ j,_c (G.Γ j (C.b₁ j))≠_c (G.Γ j (C.b_mid j+(G.kL j:ℝ)*G.h j))) ∧(∀ j,_c (G.Γ j (C.b_mid j+(G.kR j:ℝ)*G.h j))≠_c (G.Γ j (_a G.hw_pos C.a₁ j))) ∧
   (∀ i j,i≠j → Disjoint (_i (_c (G.Γ i (C.b₁ i))) (_c (G.Γ i (C.b_mid i+(G.kL i:ℝ)*G.h i))))
    (_i (_c (G.Γ j (C.b₁ j))) (_c (G.Γ j (C.b_mid j+(G.kL j:ℝ)*G.h j))))) ∧
   (∀ i j,i≠j → Disjoint (_i (_c (G.Γ i (C.b_mid i+(G.kR i:ℝ)*G.h i))) (_c (G.Γ i (_a G.hw_pos C.a₁ i))))
    (_i (_c (G.Γ j (C.b_mid j+(G.kR j:ℝ)*G.h j))) (_c (G.Γ j (_a G.hw_pos C.a₁ j))))) ∧
   (∀ i j,Disjoint (_i (_c (G.Γ i (C.b₁ i))) (_c (G.Γ i (C.b_mid i+(G.kL i:ℝ)*G.h i))))
    (_i (_c (G.Γ j (C.b_mid j+(G.kR j:ℝ)*G.h j))) (_c (G.Γ j (_a G.hw_pos C.a₁ j))))) ∧
   _b5 pts₀ segs₀∧(∀ v∈pts₀,_F segs₀ v) ∧
   (∀ j,_c (G.Γ j (C.b₁ j))∈pts₀∧_c (G.Γ j (C.b_mid j+(G.kL j:ℝ)*G.h j))∈pts₀ ∧
    _c (G.Γ j (C.b_mid j+(G.kR j:ℝ)*G.h j))∈pts₀∧_c (G.Γ j (_a G.hw_pos C.a₁ j))∈pts₀) ∧
   (∀ j,(_c (G.Γ j (C.b₁ j)),_c (G.Γ j (C.b_mid j+(G.kL j:ℝ)*G.h j)))∈segs₀ ∧(_c (G.Γ j (C.b_mid j+(G.kR j:ℝ)*G.h j)),_c (G.Γ j (_a G.hw_pos C.a₁ j)))∈segs₀) ∧
   (∀ e∈segs₀,(∃ j,e=(_c (G.Γ j (C.b₁ j)),_c (G.Γ j (C.b_mid j+(G.kL j:ℝ)*G.h j)))) ∨
    (∃ j,e=(_c (G.Γ j (C.b_mid j+(G.kR j:ℝ)*G.h j)),_c (G.Γ j (_a G.hw_pos C.a₁ j))))):=by
 classical
 rcases G with ⟨hw_pos,k,Γ,c3,h6,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h,_,h4,_,_,kL,kR,r,l⟩
 set S:=C.S;set tL:=C.b₁;set bm:=C.b_mid;set bb:=C.b_buf;set sb:=S.b;set sa:=_a hw_pos S.a;set ab:=_a hw_pos C.a_buf;set am:=_a hw_pos C.a_mid;set tR:=_a hw_pos C.a₁;set a3:Fin w→ℝ:=fun j=>bm j+(kL j:ℝ)*h j;set h9:Fin w→ℝ:=fun j=>bm j+(kR j:ℝ)*h j;set AL:Fin w→ℂ:=fun j=>_c (Γ j (tL j));set BL:Fin w→ℂ:=fun j=>_c (Γ j (a3 j));set AR:Fin w→ℂ:=fun j=>_c (Γ j (h9 j));set BR:Fin w→ℂ:=fun j=>_c (Γ j (tR j));have a1:∀ j,∀ t∈Icc (tL j) (sb j),(Γ j t).1=S.p j:=fun j t ht=>by
  rw[h6 j t ⟨ht.1,by linarith[ht.2,(k j).2.2.2.1,(k j).2.2.2.2.1,(k j).2.2.2.2.2.1,(k j).2.2.2.2.2.2]⟩];exact S.hstrand_const j t ⟨by linarith[(C.hchain j).1,(C.hchain j).2.1,(C.hchain j).2.2.1,(C.hchain j).2.2.2.1,ht.1],ht.2⟩
 have a2:∀ j,∀ t∈Icc (sa j) (tR j),(Γ j t).1=S.p (_N hw_pos j):=fun j t ht=>by
  rw[h6 j t ⟨by linarith[(k j).1,(k j).2.1,(k j).2.2.1,(k j).2.2.2.1,ht.1],ht.2⟩];dsimp[sa,tR,_a,_N] at ht ⊢;split_ifs at ht ⊢ with hj
  ·exact S.hstrand_const ⟨j.val+1,hj⟩ t
    ⟨ht.1,le_trans ht.2 (by linarith[(C.hchain ⟨j.val+1,hj⟩).2.2.2.1,(C.hchain ⟨j.val+1,hj⟩).2.2.2.2.1,(C.hchain ⟨j.val+1,hj⟩).2.2.2.2.2.1,(C.hchain ⟨j.val+1,hj⟩).2.2.2.2.2.2])⟩
  ·have c0:lift S.L t=lift S.L (t-2*π):=by
    simpa[sub_add_cancel] using (show lift S.L ((t-2*π)+2*π)=lift S.L (t-2*π) by
     simp[lift])
   rw[c0];exact S.hstrand_const ⟨0,hw_pos⟩ (t-2*π) ⟨by linarith[ht.1],by linarith[ht.2,(C.hchain ⟨0,hw_pos⟩).2.2.2.1,(C.hchain ⟨0,hw_pos⟩).2.2.2.2.1,(C.hchain ⟨0,hw_pos⟩).2.2.2.2.2.1,(C.hchain ⟨0,hw_pos⟩).2.2.2.2.2.2]⟩
 have h3:∀ j,∀ z∈_i (AL j) (BL j),
   z.im=(S.p j).re∧z.re∈(fun t=>_d (lift S.L t).2) '' Icc (tL j) (sb j):=by
  intro j z hz;obtain⟨s,hs,rfl⟩:=hz;have c7:(AL j).im=(S.p j).re:=by rw[_a6,a1 j (tL j) ⟨le_rfl,by linarith[(k j).1,(k j).2.1,(k j).2.2.1]⟩]
  have c6:(BL j).im=(S.p j).re:=by rw[_a6,a1 j (a3 j) ⟨by linarith[(k j).1,(k j).2.1,(r j).2.1,h4 j],(r j).2.2⟩]
  constructor
  ·simp[add_im,mul_im,sub_im,c7,c6]
  ·have b2:(AL j+(s:ℂ)*(BL j-AL j)).re=(1-s)*(Γ j (tL j)).2+s*(Γ j (a3 j)).2:=by
    simp[AL,BL,add_re,mul_re,_a1];ring
   rw[b2];have a6:ContinuousOn (fun t=>(Γ j t).2) (Icc (tL j) (a3 j)) :=(contDiff_snd.comp (c3 j)).continuous.continuousOn;have b9:tL j≤a3 j:=(by linarith[(k j).1,(k j).2.1,(r j).2.1,h4 j]);have a0:∃ t∈Icc (tL j) (a3 j),(Γ j t).2=(1-s)*(Γ j (tL j)).2+s*(Γ j (a3 j)).2:=by
    rcases le_total ((Γ j (tL j)).2) ((Γ j (a3 j)).2) with h1 | h2
    ·exact intermediate_value_Icc b9 a6
      ⟨by nlinarith[hs.1,hs.2],by nlinarith[hs.1,hs.2]⟩
    ·exact intermediate_value_Icc' b9 a6
      ⟨by nlinarith[hs.1,hs.2],by nlinarith[hs.1,hs.2]⟩
   obtain⟨t,ht,c1⟩:=a0;refine⟨t,⟨ht.1,le_trans ht.2 (r j).2.2⟩,?_⟩
   have hI:t∈Icc (tL j) (tR j) :=⟨ht.1,le_trans (le_trans ht.2 (r j).2.2) (by linarith[(k j).2.2.2.1,(k j).2.2.2.2.1,(k j).2.2.2.2.2.1,(k j).2.2.2.2.2.2])⟩;have c8:(Γ j t).2=_d (lift S.L t).2:=congrArg Prod.snd (h6 j t hI);exact c8.symm.trans c1
 have h0:∀ j,∀ z∈_i (AR j) (BR j),z.im=(S.p (_N hw_pos j)).re ∧
   z.re∈(fun t=>_d (lift S.L t).2) '' Icc (S.a (_N hw_pos j)) (C.a₁ (_N hw_pos j)):=by
  intro j z hz;obtain⟨s,hs,rfl⟩:=hz;have c5:(AR j).im=(S.p (_N hw_pos j)).re:=by rw[_a6,a2 j (h9 j) ⟨(l j).1.le,by linarith[(l j).2.1,(k j).2.2.2.2.2.1,(k j).2.2.2.2.2.2,h4 j]⟩]
  have c4:(BR j).im=(S.p (_N hw_pos j)).re:=by rw[_a6,a2 j (tR j) ⟨by linarith[(k j).2.2.2.2.1,(k j).2.2.2.2.2.1,(k j).2.2.2.2.2.2],le_rfl⟩]
  constructor
  ·simp[add_im,mul_im,sub_im,c5,c4]
  ·have b2:(AR j+(s:ℂ)*(BR j-AR j)).re=(1-s)*(Γ j (h9 j)).2+s*(Γ j (tR j)).2:=by
    simp[AR,BR,add_re,mul_re,_a1];ring
   rw[b2];have a6:ContinuousOn (fun t=>(Γ j t).2) (Icc (h9 j) (tR j)) :=(contDiff_snd.comp (c3 j)).continuous.continuousOn;have b9:h9 j≤tR j:=(by linarith[(l j).2.1,(k j).2.2.2.2.2.1,(k j).2.2.2.2.2.2,h4 j]);have a0:∃ t∈Icc (h9 j) (tR j),(Γ j t).2=(1-s)*(Γ j (h9 j)).2+s*(Γ j (tR j)).2:=by
    rcases le_total ((Γ j (h9 j)).2) ((Γ j (tR j)).2) with h1 | h2
    ·exact intermediate_value_Icc b9 a6
      ⟨by nlinarith[hs.1,hs.2],by nlinarith[hs.1,hs.2]⟩
    ·exact intermediate_value_Icc' b9 a6
      ⟨by nlinarith[hs.1,hs.2],by nlinarith[hs.1,hs.2]⟩
   obtain⟨t,ht,c1⟩:=a0;have hI:t∈Icc (tL j) (tR j) :=⟨by linarith[(k j).1,(k j).2.1,(k j).2.2.1,(k j).2.2.2.1,(l j).1,ht.1],ht.2⟩;have c8:(Γ j t).2=_d (lift S.L t).2:=congrArg Prod.snd (h6 j t hI);have hteq':_d (lift S.L t).2=(1-s)*(Γ j (h9 j)).2+s*(Γ j (tR j)).2 :=c8.symm.trans c1;dsimp[_N];split_ifs with hj
   ·refine⟨t,⟨?_,?_⟩,hteq'⟩
    ·have e0:sa j=S.a ⟨j.val+1,hj⟩:=by dsimp[sa,_a];rw[dif_pos hj]
     linarith[(l j).1,ht.1]
    ·have htR':tR j=C.a₁ ⟨j.val+1,hj⟩:=by dsimp[tR,_a];rw[dif_pos hj]
     linarith[ht.2]
   ·refine⟨t-2*π,⟨?_,?_⟩,?_⟩
    ·have e0:sa j=S.a ⟨0,hw_pos⟩+2*π:=by dsimp[sa,_a];rw[dif_neg hj]
     linarith[(l j).1,ht.1]
    ·have htR':tR j=C.a₁ ⟨0,hw_pos⟩+2*π:=by dsimp[tR,_a];rw[dif_neg hj]
     linarith[ht.2]
    ·have b8:exp (t-2*π)=exp t:=by
      rw[sub_eq_add_neg,Circle.exp_add,Circle.exp_neg,exp_two_pi,inv_one,mul_one]
     have c0:lift S.L (t-2*π)=lift S.L t:=(by simp only[lift,b8]);dsimp only;rw[c0];exact hteq'
 have a8:Function.Injective (_N hw_pos):=by
  intro i j b1;dsimp[_N] at b1;split_ifs at b1 with hi hj
  ·exact Fin.ext (by have:=congrArg Fin.val b1;dsimp at this;omega)
  ·have:=congrArg Fin.val b1;dsimp at this;omega
  ·have:=congrArg Fin.val b1;dsimp at this;omega
  ·exact Fin.ext (by have:=i.isLt;have:=j.isLt;omega)
 have a4:∀ j,AL j≠BL j:=fun j b1=>by
  have b6:(Γ j (tL j)).2=(Γ j (a3 j)).2:=by simpa[AL,BL,_a1] using congrArg Complex.re b1
  have d1:tL j∈Icc (tL j) (tR j):=⟨le_rfl,by linarith[(k j).1,(k j).2.1,(k j).2.2.1,(k j).2.2.2.1,(k j).2.2.2.2.1,(k j).2.2.2.2.2.1,(k j).2.2.2.2.2.2]⟩;have c9:a3 j∈Icc (tL j) (tR j):=⟨by linarith[(k j).1,(k j).2.1,(r j).2.1,h4 j],by linarith[(r j).2.2,(k j).2.2.2.1,(k j).2.2.2.2.1,(k j).2.2.2.2.2.1,(k j).2.2.2.2.2.2]⟩;rw[congrArg Prod.snd (h6 j (tL j) d1),congrArg Prod.snd (h6 j (a3 j) c9)] at b6;have b0:tL j<a3 j:=by linarith[(k j).1,(k j).2.1,(r j).2.1,h4 j]
  rcases C.hcolL_mono j with hm | ha
  ·exact (hm ⟨le_rfl,by linarith[(k j).1,(k j).2.1,(k j).2.2.1]⟩ ⟨b0.le,(r j).2.2⟩ b0).ne b6
  ·exact (ha ⟨le_rfl,by linarith[(k j).1,(k j).2.1,(k j).2.2.1]⟩ ⟨b0.le,(r j).2.2⟩ b0).ne' b6
 have a5:∀ j,AR j≠BR j:=fun j b1=>by
  have b6:(Γ j (h9 j)).2=(Γ j (tR j)).2:=by simpa[AR,BR,_a1] using congrArg Complex.re b1
  have d1:h9 j∈Icc (tL j) (tR j):=⟨by linarith[(k j).1,(k j).2.1,(k j).2.2.1,(k j).2.2.2.1,(l j).1],by linarith[(l j).2.1,(k j).2.2.2.2.2.1,(k j).2.2.2.2.2.2,h4 j]⟩;have c9:tR j∈Icc (tL j) (tR j):=⟨by linarith[(k j).1,(k j).2.1,(k j).2.2.1,(k j).2.2.2.1,(k j).2.2.2.2.1,(k j).2.2.2.2.2.1,(k j).2.2.2.2.2.2],le_rfl⟩;rw[congrArg Prod.snd (h6 j (h9 j) d1),congrArg Prod.snd (h6 j (tR j) c9)] at b6;have b0:h9 j<tR j:=by linarith[(l j).2.1,(k j).2.2.2.2.2.1,(k j).2.2.2.2.2.2,h4 j]
  rcases C.hcolR_mono j with hm | ha
  ·exact (hm ⟨(l j).1.le,b0.le⟩ ⟨by linarith[(k j).2.2.2.2.1,(k j).2.2.2.2.2.1,(k j).2.2.2.2.2.2],le_rfl⟩ b0).ne b6
  ·exact (ha ⟨(l j).1.le,b0.le⟩ ⟨by linarith[(k j).2.2.2.2.1,(k j).2.2.2.2.2.1,(k j).2.2.2.2.2.2],le_rfl⟩ b0).ne' b6
 have h7:∀ i j,i≠j → Disjoint (_i (AL i) (BL i)) (_i (AL j) (BL j)):=by
  intro i j d2;rw[disjoint_left];intro z h1 h2;exact S.hp_re i j d2 ((h3 i z h1).1.symm.trans (h3 j z h2).1)
 have h8:∀ i j,i≠j → Disjoint (_i (AR i) (BR i)) (_i (AR j) (BR j)):=by
  intro i j d2;rw[disjoint_left];intro z h1 h2;exact S.hp_re _ _ (fun h=>d2 (a8 h)) ((h0 i z h1).1.symm.trans (h0 j z h2).1)
 have h5:∀ i j,Disjoint (_i (AL i) (BL i)) (_i (AR j) (BR j)):=by
  intro i j;rw[disjoint_left];intro z h1 h2;by_cases d9 : i=_N hw_pos j
  ·have d7:=(h0 j z h2).2;rw[← d9] at d7
   exact disjoint_left.mp (C.hcol_same_strand_disj i) d7 (h3 i z h1).2
  ·exact S.hp_re i (_N hw_pos j) d9 ((h3 i z h1).1.symm.trans (h0 j z h2).1)
 let d3:Finset (ℂ × ℂ):=Finset.univ.image (fun j:Fin w=>(AL j,BL j));let d0:Finset (ℂ × ℂ):=Finset.univ.image (fun j:Fin w=>(AR j,BR j));let segs₀:Finset (ℂ × ℂ):=d3∪d0;let pts₀:Finset ℂ :=Finset.univ.image AL∪Finset.univ.image BL∪Finset.univ.image AR∪Finset.univ.image BR;have u:∀ e₁∈segs₀,∀ e₂∈segs₀,e₁≠e₂ →
   Disjoint (_i e₁.1 e₁.2) (_i e₂.1 e₂.2):=by
  intro e₁ he₁ e₂ he₂ a9;rcases mem_union.mp he₁ with h1L | h1R
  ·obtain⟨i,-,rfl⟩:=mem_image.mp h1L
   rcases mem_union.mp he₂ with h2L | h2R
   ·obtain⟨j,-,rfl⟩:=mem_image.mp h2L
    exact h7 i j (fun h=>a9 (by rw[h]))
   ·obtain⟨j,-,rfl⟩:=mem_image.mp h2R
    exact h5 i j
  ·obtain⟨i,-,rfl⟩:=mem_image.mp h1R
   rcases mem_union.mp he₂ with h2L | h2R
   ·obtain⟨j,-,rfl⟩:=mem_image.mp h2L
    exact (h5 j i).symm
   ·obtain⟨j,-,rfl⟩:=mem_image.mp h2R
    exact h8 i j (fun h=>a9 (by rw[h]))
 have o:∀ a b:ℂ,a∈_i a b:=fun a b=>⟨0,⟨le_rfl,zero_le_one⟩,by simp⟩;have q:∀ a b:ℂ,b∈_i a b:=fun a b=>⟨1,⟨zero_le_one,le_rfl⟩,by simp⟩;have b4:∀ v∈pts₀,∃ e∈segs₀,v=e.1∨v=e.2:=by
  intro v hv;simp only[pts₀,mem_union,mem_image,mem_univ,true_and] at hv
  rcases hv with (((⟨j,rfl⟩ | ⟨j,rfl⟩) | ⟨j,rfl⟩) | ⟨j,rfl⟩)
  ·exact⟨(AL j,BL j),mem_union_left _ (mem_image_of_mem _ (mem_univ j)),Or.inl rfl⟩
  ·exact⟨(AL j,BL j),mem_union_left _ (mem_image_of_mem _ (mem_univ j)),Or.inr rfl⟩
  ·exact⟨(AR j,BR j),mem_union_right _ (mem_image_of_mem _ (mem_univ j)),Or.inl rfl⟩
  ·exact⟨(AR j,BR j),mem_union_right _ (mem_image_of_mem _ (mem_univ j)),Or.inr rfl⟩
 have d8:_b5 pts₀ segs₀:=by
  refine⟨?_,?_,?_,?_,?_⟩
  ·intro e he
   rcases mem_union.mp he with hL | hR
   ·obtain⟨j,-,rfl⟩:=mem_image.mp hL
    refine⟨a4 j,?_,?_⟩ <;> simp[pts₀]
   ·obtain⟨j,-,rfl⟩:=mem_image.mp hR
    refine⟨a5 j,?_,?_⟩ <;> simp[pts₀]
  ·intro v hv e he d5 d6 hmem
   obtain⟨e',e1,c2⟩:=b4 v hv;have a9:e'≠e:=by rintro rfl;rcases c2 with rfl | rfl <;> contradiction
   have hv_in':v∈_i e'.1 e'.2:=by
    rcases c2 with rfl | rfl;exact o _ _;exact q _ _
   exact disjoint_left.mp (u e' e1 e he a9) hv_in' hmem
  ·intro e₁ he₁ e₂ he₂ a9 hinc
   exfalso
   have b3:=u e₁ he₁ e₂ he₂ a9;rcases hinc with h | h | h | h
   ·exact disjoint_left.mp b3 (o _ _) (h▸o _ _)
   ·exact disjoint_left.mp b3 (o _ _) (h▸q _ _)
   ·exact disjoint_left.mp b3 (q _ _) (h▸o _ _)
   ·exact disjoint_left.mp b3 (q _ _) (h▸q _ _)
  ·intro e₁ he₁ e₂ he₂ a9;exact Or.inl (u e₁ he₁ e₂ he₂ a9)
  ·intro e₁ he₁ e₂ he₂ _ _ h12 _ _ x ⟨hx1,hx2,_⟩
   exact disjoint_left.mp (u e₁ he₁ e₂ he₂ h12) hx1 hx2
 have d4:∀ v∈pts₀,_F segs₀ v:=by
  intro v _ e₁ he₁ e₂ he₂ a9 d5 d6;have h1:v∈_i e₁.1 e₁.2:=by rcases d5 with rfl | rfl;exact o _ _;exact q _ _
  have h2:v∈_i e₂.1 e₂.2:=by rcases d6 with rfl | rfl;exact o _ _;exact q _ _
  exact disjoint_left.mp (u e₁ he₁ e₂ he₂ a9) h1 h2
 have b7:∀ j,AL j∈pts₀∧BL j∈pts₀∧AR j∈pts₀∧BR j∈pts₀:=fun j =>
  ⟨mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_image_of_mem AL (mem_univ j)))),mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_image_of_mem BL (mem_univ j)))),mem_union_left _ (mem_union_right _ (mem_image_of_mem AR (mem_univ j))),mem_union_right _ (mem_image_of_mem BR (mem_univ j))⟩
 have b5:∀ j,(AL j,BL j)∈segs₀∧(AR j,BR j)∈segs₀:=fun j =>
  ⟨mem_union_left _ (mem_image_of_mem _ (mem_univ j)),mem_union_right _ (mem_image_of_mem _ (mem_univ j))⟩
 have a7:∀ e∈segs₀,(∃ j,e=(AL j,BL j))∨(∃ j,e=(AR j,BR j)):=fun e he=>by
  rcases mem_union.mp he with hL | hR
  ·obtain⟨j,-,rfl⟩:=mem_image.mp hL;exact Or.inl ⟨j,rfl⟩
  ·obtain⟨j,-,rfl⟩:=mem_image.mp hR;exact Or.inr ⟨j,rfl⟩
 exact⟨pts₀,segs₀,a1,a2,a4,a5,h7,h8,h5,d8,d4,b7,b5,a7⟩
lemma _ec {K:Knot} {w:ℕ} {C:_P K w} {δ_target:ℝ} (G:_d9 C δ_target) (hΓ_fst_L:∀ j,∀ t∈Icc (C.b₁ j) (C.S.b j),(G.Γ j t).1=C.S.p j) (hΓ_fst_R:∀ j,∀ t∈Icc (_a G.hw_pos C.S.a j) (_a G.hw_pos C.a₁ j),(G.Γ j t).1=C.S.p (_N G.hw_pos j)) (V:(j:Fin w) → Fin (G.M j+2)→ℂ × ℝ) (hV_close:∀ j (k:Fin (G.M j+2)),‖V j k-G.Γ j (C.b_mid j+(k.val:ℝ)*G.h j)‖≤G.δ_v j) (hV_unpert:∀ j (k:Fin (G.M j+2)),(k.val≤G.kL j∨G.kR j≤k.val) →V j k=G.Γ j (C.b_mid j+(k.val:ℝ)*G.h j)) (ρ:ℝ) (hρ_pos:0<ρ) (hρ_le_h4:∀ j,ρ≤G.h j/4) :
  ∃ Q:Fin w→ℝ→ℂ × ℝ,(∀ j,ContDiff ℝ ∞ (Q j)) ∧(∀ j,∀ t≤C.b_mid j,Q j t=G.Γ j t) ∧(∀ j,∀ t,_a G.hw_pos C.a_mid j≤t → Q j t=G.Γ j t) ∧(∀ j,∀ t∈Icc (C.b₁ j) (_a G.hw_pos C.a₁ j),‖Q j t-G.Γ j t‖<δ_target∧‖deriv (Q j) t-deriv (G.Γ j) t‖<δ_target) ∧(∀ j,∀ t∈Icc (C.b_mid j) (_a G.hw_pos C.a_mid j),(Q j t).2∈Ioo (C.S.η / 2) (2*π - C.S.η / 2)) ∧(∀ j,∀ t∈Icc (C.b_buf j) (_a G.hw_pos C.a_buf j),Q j t=_r (G.M j) (C.b_mid j) (G.h j) ρ (V j) t) ∧
   (∀ j,∀ t∈Icc (C.b₁ j) (_a G.hw_pos C.a₁ j),
    |deriv (fun r=>(Q j r).2) t-deriv (fun r=>(G.Γ j r).2) t| < G.m_col j/2) ∧
   (∀ j,∀ t∈Icc (C.b₁ j) (C.b_mid j+(G.kL j:ℝ)*G.h j - ρ),(Q j t).1=C.S.p j) ∧
   (∀ j,∀ t∈Icc (C.b_mid j+(G.kR j:ℝ)*G.h j+ρ) (_a G.hw_pos C.a₁ j),
    (Q j t).1=C.S.p (_N G.hw_pos j)):=by
 let P:Fin w→ℝ→ℂ × ℝ:=fun j t=>_r (G.M j) (C.b_mid j) (G.h j) ρ (V j) t;let Q:Fin w→ℝ→ℂ × ℝ:=fun j t=>(1-G.α j t)•G.Γ j t+G.α j t•P j t;have e:∀ j,ContDiff ℝ ∞ (Q j) ∧(∀ t≤C.b_mid j,Q j t=G.Γ j t) ∧(∀ t,_a G.hw_pos C.a_mid j≤t → Q j t=G.Γ j t) ∧
   (∀ t∈Icc (C.b₁ j) (_a G.hw_pos C.a₁ j),‖Q j t-G.Γ j t‖<G.ε_arc j ∧
    ‖deriv (Q j) t-deriv (G.Γ j) t‖<(G.K_α j+1)*G.ε_arc j):=fun j =>
  _c5 (G.hΓ_cd j) (_df _ _ _ _ _) (G.hα_cd j)
   (G.hK_nn j) (G.hε_pos j) (G.hα_rng j) (G.hα_zeroL j) (G.hα_zeroR j) (G.hK_le j)
   (G.happrox j (V j) (hV_close j) ρ hρ_pos (hρ_le_h4 j))
 have v:∀ j,∀ t∈Icc (C.b_buf j) (_a G.hw_pos C.a_buf j),Q j t=P j t:=fun j t o=>by
  simp[Q,G.hα_one j t o]
 have s:∀ j,∀ t∈Icc (C.b₁ j) (C.b_mid j+(G.kL j:ℝ)*G.h j - ρ),(Q j t).1=C.S.p j:=by
  intro j t o;by_cases a1 : t≤C.b_mid j
  ·rw[(e j).2.1 t a1]
   exact hΓ_fst_L j t ⟨o.1,le_trans a1 (by linarith[(G.hord j).2.1,(G.hord j).2.2.1])⟩
  ·have h9:(G.Γ j t).1=C.S.p j :=hΓ_fst_L j t ⟨o.1,by linarith[o.2,(G.hkL_bounds j).2.2,hρ_pos]⟩
   have a0:(P j t).1=C.S.p j :=
    _cu (LinearMap.fst ℝ ℂ ℝ) (by have:=(G.hkL_bounds j).1;omega)
     hρ_pos (G.hh_pos j) (V j) (C.S.p j)
     (fun k hk=>by
      rw[hV_unpert j k (Or.inl hk)];have h6:(k.val:ℝ)≤(G.kL j:ℝ):=(by exact_mod_cast hk);have a7:=mul_le_mul_of_nonneg_right h6 (G.hh_pos j).le;exact hΓ_fst_L j _ ⟨by linarith[(G.hord j).1,mul_nonneg (Nat.cast_nonneg k.val) (G.hh_pos j).le],
       by linarith[(G.hkL_bounds j).2.2]⟩)
     o.2
   simp[Q,h9,a0,sub_smul,one_smul]
 have q:∀ j,∀ t∈Icc (C.b_mid j+(G.kR j:ℝ)*G.h j+ρ) (_a G.hw_pos C.a₁ j),
   (Q j t).1=C.S.p (_N G.hw_pos j):=by
  intro j t o;by_cases a2 : _a G.hw_pos C.a_mid j≤t
  ·rw[(e j).2.2.1 t a2]
   exact hΓ_fst_R j t ⟨by linarith[(G.hord j).2.2.2.2.1,(G.hord j).2.2.2.2.2.1,a2],o.2⟩
  ·have h9:(G.Γ j t).1=C.S.p (_N G.hw_pos j) :=hΓ_fst_R j t ⟨by linarith[(G.hkR_bounds j).1,o.1,hρ_pos],o.2⟩
   have a0:(P j t).1=C.S.p (_N G.hw_pos j) :=
    _cn (LinearMap.fst ℝ ℂ ℝ) (by have:=(G.hkR_bounds j).2.2.2;omega)
     hρ_pos (G.hh_pos j) (V j) (C.S.p (_N G.hw_pos j))
     (fun k hk=>by
      rw[hV_unpert j k (Or.inr hk)];have h6:(G.kR j:ℝ)≤(k.val:ℝ):=(by exact_mod_cast hk);have hm_mul:((G.M j+1:ℕ):ℝ)*G.h j=_a G.hw_pos C.a_mid j-C.b_mid j:=G.hm_mul j;have h8:(k.val:ℝ)≤((G.M j+1:ℕ):ℝ):=by exact_mod_cast (show k.val≤G.M j+1 by have:=k.isLt;omega)
      have a5:=mul_le_mul_of_nonneg_right h6 (G.hh_pos j).le;have a6:=mul_le_mul_of_nonneg_right h8 (G.hh_pos j).le;exact hΓ_fst_R j _ ⟨by linarith[(G.hkR_bounds j).1],by linarith[(G.hord j).2.2.2.2.2.2]⟩)
     o.1
   simp[Q,h9,a0,sub_smul,one_smul]
 have i:∀ j,∀ t∈Icc (C.b₁ j) (_a G.hw_pos C.a₁ j),
   |deriv (fun r=>(Q j r).2) t-deriv (fun r=>(G.Γ j r).2) t| < G.m_col j/2:=fun j t o=>by
  have hε_mcol:(G.K_α j+1)*G.ε_arc j<G.m_col j/2:=by
   have h1:G.ε_arc j≤G.m_col j/(2*(G.K_α j+2)):=G.hε_mcol j;have h2:=(le_div_iff₀ (show 0<2*(G.K_α j+2) by linarith[G.hK_nn j])).mp h1;have h3:G.ε_arc j*(2*(G.K_α j+2))=2*((G.K_α j+1)*G.ε_arc j)+2*G.ε_arc j:=(by ring);linarith[G.hε_pos j]
  have hb:=((e j).2.2.2 t o).2;have h7:|(deriv (Q j) t-deriv (G.Γ j) t).2|≤‖deriv (Q j) t-deriv (G.Γ j) t‖:=by simpa[norm_eq_abs] using norm_snd_le (deriv (Q j) t-deriv (G.Γ j) t)
  have a4:(deriv (Q j) t).2=deriv (fun r=>(Q j r).2) t :=
   ((ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt t
    (((e j).1).differentiable (by decide) t).hasDerivAt).deriv.symm
  have a3:(deriv (G.Γ j) t).2=deriv (fun r=>(G.Γ j r).2) t :=
   ((ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt t
    ((G.hΓ_cd j).differentiable (by decide) t).hasDerivAt).deriv.symm
  rw[snd_sub,a4,a3] at h7;linarith
 have u:∀ j,∀ t∈Icc (C.b₁ j) (_a G.hw_pos C.a₁ j),
   ‖Q j t-G.Γ j t‖<δ_target∧‖deriv (Q j) t-deriv (G.Γ j) t‖<δ_target:=fun j t o=>by
  obtain⟨h0,h1⟩:=(e j).2.2.2 t o;have h2:=(le_div_iff₀ (show 0<G.K_α j+2 by linarith[G.hK_nn j])).mp (G.hε_target j);have h3:G.ε_arc j*(G.K_α j+2)=(G.K_α j+1)*G.ε_arc j+G.ε_arc j:=by ring
  have h4:0≤G.K_α j*G.ε_arc j:=mul_nonneg (G.hK_nn j) (G.hε_pos j).le;have h5:(G.K_α j+1)*G.ε_arc j=G.K_α j*G.ε_arc j+G.ε_arc j:=by ring
  exact⟨by linarith[G.hε_pos j],by linarith[G.hε_pos j]⟩
 have l:∀ j,∀ t∈Icc (C.b_mid j) (_a G.hw_pos C.a_mid j),
   (Q j t).2∈Ioo (C.S.η / 2) (2*π - C.S.η / 2):=fun j t hmid=>by
  obtain⟨a8,a9⟩:=G.hμ_bound j t hmid;have hI:t∈Icc (C.b₁ j) (_a G.hw_pos C.a₁ j) :=⟨by linarith[(G.hord j).1,hmid.1],by linarith[hmid.2,(G.hord j).2.2.2.2.2.2]⟩;have h0:=((e j).2.2.2 t hI).1;have h7:|(Q j t).2-(G.Γ j t).2| < G.ε_arc j:=by have:=norm_snd_le (Q j t-G.Γ j t);rw[snd_sub,norm_eq_abs] at this;linarith
  have hε_μ:G.ε_arc j≤G.μ_ang j/2:=G.hε_μ j;rw[abs_lt] at h7;exact⟨by linarith[G.hμ_pos j],by linarith[G.hμ_pos j]⟩
 exact⟨Q,fun j=>(e j).1,fun j=>(e j).2.1,fun j=>(e j).2.2.1,u,l,v,i,s,q⟩
lemma _cs {K:Knot} {w:ℕ} (C:_P K w) {δ_target:ℝ} (hδ_target:0<δ_target) :
  Nonempty (_bl C δ_target):=by
 classical
 obtain⟨G⟩:=_dk C hδ_target;obtain⟨pts₀,segs₀,hΓ_fst_L,hΓ_fst_R,hAL_ne_BL,hAR_ne_BR,hcol_disj_LL,hcol_disj_RR,hcol_disj_LR,
   a5,h8,hpts₀_mem,hsegs₀_mem,hsegs₀_class⟩:=_e2 G
 have e:∀ a b:ℂ,a∈_i a b:=fun a b=>⟨0,⟨le_rfl,zero_le_one⟩,by simp⟩;have l:∀ a b:ℂ,b∈_i a b:=fun a b=>⟨1,⟨zero_le_one,le_rfl⟩,by simp⟩;obtain⟨r_gp,s,h7⟩ :=
  _L (⟨⟨0,G.hw_pos⟩,mem_univ _⟩:(Finset.univ:Finset (Fin w)).Nonempty) G.δ_v (fun j _=>G.hδ_v_pos j)
 obtain⟨n_int,hn_int_eq⟩:∃ n_int:Fin w→ℕ,∀ j,G.kL j+(n_int j+2)=G.kR j :=
  ⟨fun j=>G.kR j-G.kL j-2,fun j=>by dsimp only;have:=(G.hkR_bounds j).2.2.1;omega⟩
 obtain⟨pts',segs',Qch,hpts_sub,hsegs_sub,hGP',hQch0,hQch_last,r,hQch_segs,
   hQch_inj,hQch_disj,hQch_fresh,hsegs'_class⟩ :=
  _di w a5 n_int
   (fun j=>_c (G.Γ j (C.b_mid j+(G.kL j:ℝ)*G.h j)))
   (fun j=>_c (G.Γ j (C.b_mid j+(G.kR j:ℝ)*G.h j)))
   (fun j=>⟨(hpts₀_mem j).2.1,(hpts₀_mem j).2.2.1,h8 _ (hpts₀_mem j).2.1,h8 _ (hpts₀_mem j).2.2.1⟩)
   (fun j hEq=>disjoint_left.mp (hcol_disj_LR j j) (l _ _) (hEq▸e _ _))
   (fun i j hij=>⟨fun h=>disjoint_left.mp (hcol_disj_LL i j hij) (l _ _) (h▸l _ _),fun h=>disjoint_left.mp (hcol_disj_RR i j hij) (e _ _) (h▸e _ _),fun h=>disjoint_left.mp (hcol_disj_LR i j) (l _ _) (h▸e _ _)⟩)
   (fun j i=>_c (G.Γ j (C.b_mid j+((G.kL j+i.val+1:ℕ):ℝ)*G.h j)))
   s
 obtain⟨V,h6,hV_unpert,hV2_chain⟩ :
   ∃ V:(j:Fin w) → Fin (G.M j+2)→ℂ × ℝ,(∀ j (k:Fin (G.M j+2)),‖V j k-G.Γ j (C.b_mid j+(k.val:ℝ)*G.h j)‖≤G.δ_v j) ∧(∀ j (k:Fin (G.M j+2)),(k.val≤G.kL j∨G.kR j≤k.val) →V j k=G.Γ j (C.b_mid j+(k.val:ℝ)*G.h j)) ∧
    (∀ j (i:Fin (n_int j+3)),
     _c (V j ⟨G.kL j+i.val,by have:=hn_int_eq j;have:=(G.hkR_bounds j).2.2.2;have:=i.isLt;omega⟩) =
      Qch j i):=by
  let V:(j:Fin w) → Fin (G.M j+2)→ℂ × ℝ:=fun j k =>
   if hk:G.kL j<k.val∧k.val<G.kR j then
    let h5:Fin (n_int j+1):=⟨k.val-G.kL j-1,by have:=hn_int_eq j;omega⟩
    _cz (G.Γ j (C.b_mid j+(k.val:ℝ)*G.h j)) (Qch j h5.castSucc.succ)
   else
    G.Γ j (C.b_mid j+(k.val:ℝ)*G.h j)
  refine⟨V,?_,fun j k hk=>by dsimp only[V];rw[dif_neg (by omega)],?_⟩
  ·intro j k
   dsimp only[V];split_ifs with hk
   ·let h5:Fin (n_int j+1):=⟨k.val-G.kL j-1,by have:=hn_int_eq j;omega⟩
    have h1:=_dl (G.Γ j (C.b_mid j+(k.val:ℝ)*G.h j)) (Qch j h5.castSucc.succ);have h2:=r j h5;have a2:G.kL j+h5.val+1=k.val:=by dsimp[h5];omega
    have o:((G.kL j+h5.val+1:ℕ):ℝ)=(k.val:ℝ):=(by exact_mod_cast a2);rw[o] at h2;exact le_trans h1 (le_trans h2.le (h7 j (mem_univ j)))
   ·simp[(G.hδ_v_pos j).le]
  ·intro j i
   dsimp only[V];by_cases h0 : i.val=0
   ·have b0:i=0:=Fin.ext h0
    rw[dif_neg (by omega),b0,hQch0 j];simp
   ·by_cases a3 : i.val=n_int j+2
    ·have a7:i=Fin.last (n_int j+2):=Fin.ext a3
     have a0:G.kL j+i.val=G.kR j:=by have:=hn_int_eq j;omega
     have o:((G.kL j+i.val:ℕ):ℝ)=(G.kR j:ℝ):=(by exact_mod_cast a0);rw[dif_neg (by omega)];change _c (G.Γ j (C.b_mid j+((G.kL j+i.val:ℕ):ℝ)*G.h j))=Qch j i;rw[o,a7,hQch_last j]
    ·have a4:G.kL j<G.kL j+i.val∧G.kL j+i.val<G.kR j:=by
      have:=hn_int_eq j;have:=i.isLt;omega
     rw[dif_pos a4,_e9];congr 1;apply Fin.ext;dsimp;omega
 obtain⟨d_sep,hd_sep_pos,h4,u⟩ :=
  _ed hGP' (hpts_sub (hpts₀_mem ⟨0,G.hw_pos⟩).1) (hpts_sub (hpts₀_mem ⟨0,G.hw_pos⟩).2.1) (hAL_ne_BL ⟨0,G.hw_pos⟩)
 obtain⟨U_max,a6,hU_le⟩:∃ U:ℝ,1≤U∧∀ j (k:Fin (G.M j+1)),
   ‖(G.h j)⁻¹•(_c (V j k.succ)-_c (V j k.castSucc))‖≤U:=by
  have h9:∀ j:Fin w,∃ Uj:ℝ,1≤Uj∧∀ k:Fin (G.M j+1),
    ‖(G.h j)⁻¹•(_c (V j k.succ)-_c (V j k.castSucc))‖≤Uj:=fun j=>by
   obtain⟨k₀,-,a9⟩:=Finset.exists_max_image Finset.univ (fun k:Fin (G.M j+1)=>‖(G.h j)⁻¹•(_c (V j k.succ)-_c (V j k.castSucc))‖) ⟨0,mem_univ 0⟩;exact⟨max 1 ‖(G.h j)⁻¹•(_c (V j k₀.succ)-_c (V j k₀.castSucc))‖,le_max_left _ _,fun k=>le_trans (a9 k (mem_univ k)) (le_max_right _ _)⟩
  choose Uj hUj1 hUj_le using h9;obtain⟨j₀,-,a8⟩:=Finset.exists_max_image (Finset.univ:Finset (Fin w)) Uj ⟨⟨0,G.hw_pos⟩,mem_univ _⟩;exact⟨Uj j₀,hUj1 j₀,fun j k=>le_trans (hUj_le j k) (a8 j (mem_univ j))⟩
 obtain⟨ρ,hρ_pos,hρ_le_h4,hρ_ball⟩:∃ ρ:ℝ,0<ρ∧(∀ j,ρ≤G.h j/4)∧4*ρ*U_max<d_sep/4:=by
  obtain⟨q,a1,v⟩ :=
   _L (⟨⟨0,G.hw_pos⟩,mem_univ _⟩:(Finset.univ:Finset (Fin w)).Nonempty) G.h (fun j _=>G.hh_pos j)
  refine⟨min (q/4) (d_sep/(20*U_max)),lt_min (by positivity) (by positivity),fun j=>le_trans (min_le_left _ _) (div_le_div_of_nonneg_right (v j (mem_univ j)) (by norm_num)),?_⟩
  have h1:min (q/4) (d_sep/(20*U_max))≤d_sep/(20*U_max):=min_le_right _ _;have h2:min (q/4) (d_sep/(20*U_max))*(20*U_max)≤d_sep:=(le_div_iff₀ (by positivity)).mp h1;have h3:4*min (q/4) (d_sep/(20*U_max))*U_max =
    (min (q/4) (d_sep/(20*U_max))*(20*U_max))/5:=by ring
  linarith[hd_sep_pos]
 obtain⟨Q,hQ_cd,hQ_eq_L,hQ_eq_R,hQ_close,hQ_ang_mid,hQ_eq_P,hcol_der_diff,hQ_fst_L,hQ_fst_R⟩ :=
  _ec G hΓ_fst_L hΓ_fst_R V h6 hV_unpert ρ hρ_pos hρ_le_h4
 exact⟨{
  hw_pos:=G.hw_pos
  Γ:=G.Γ,Q:=Q
  hΓ_cd:=G.hΓ_cd,hQ_cd:=hQ_cd
  hΓ_eq:=G.hΓ_eq
  hQ_eq_L:=hQ_eq_L,hQ_eq_R:=hQ_eq_R
  hQ_close:=hQ_close,hQ_ang_mid:=hQ_ang_mid
  M:=G.M,h:=G.h,hh_pos:=G.hh_pos
  kL:=G.kL,kR:=G.kR,n_int:=n_int,hn_int_eq:=hn_int_eq
  hkL_bounds:=G.hkL_bounds,hkR_bounds:=G.hkR_bounds
  V:=V,ρ:=ρ,hρ_pos:=hρ_pos,hρ_le_h4:=hρ_le_h4
  hQ_eq_P:=hQ_eq_P,hV_unpert:=hV_unpert
  pts₀:=pts₀,segs₀:=segs₀,pts':=pts',segs':=segs',Qch:=Qch
  hpts_sub:=hpts_sub,hsegs_sub:=hsegs_sub,hGP':=hGP'
  hQch0:=hQch0,hQch_last:=hQch_last,hQch_segs:=hQch_segs
  hQch_inj:=hQch_inj,hQch_disj:=hQch_disj,hQch_fresh:=hQch_fresh
  hsegs'_class:=hsegs'_class,hV2_chain:=hV2_chain
  hpts₀_mem:=hpts₀_mem,hsegs₀_mem:=hsegs₀_mem,hsegs₀_class:=hsegs₀_class
  hcol_disj_LL:=hcol_disj_LL,hcol_disj_RR:=hcol_disj_RR,hcol_disj_LR:=hcol_disj_LR
  hAL_ne_BL:=hAL_ne_BL,hAR_ne_BR:=hAR_ne_BR
  d_sep:=d_sep,hd_sep_pos:=hd_sep_pos
  hd_vv:=h4,hd_vs:=u
  U_max:=U_max,hU_le:=hU_le,hρ_ball:=hρ_ball
  hord:=G.hord,hΓ_fst_L:=hΓ_fst_L,hΓ_fst_R:=hΓ_fst_R
  m_col:=G.m_col,hm_colL:=G.hm_colL,hm_colR:=G.hm_colR
  hcol_der_diff:=hcol_der_diff,hQ_fst_L:=hQ_fst_L,hQ_fst_R:=hQ_fst_R
 }⟩
lemma _b4 {K:Knot} {w:ℕ} {C:_P K w} {δ_target:ℝ} (D:_bl C δ_target) :
  (∀ j,
   (∀ t∈Icc (C.b₁ j) (C.b_mid j+(D.kL j:ℝ)*D.h j-D.ρ),
    _c (D.Q j t)∈_i (_c (D.Γ j (C.b₁ j))) (_c (D.Γ j (C.b_mid j+(D.kL j:ℝ)*D.h j))) ∧
    ∃ c:ℝ,0<c∧deriv (fun r=>_c (D.Q j r)) t=c•(_c (D.Γ j (C.b_mid j+(D.kL j:ℝ)*D.h j))-_c (D.Γ j (C.b₁ j)))) ∧
   InjOn (fun r=>_c (D.Q j r)) (Icc (C.b₁ j) (C.b_mid j+(D.kL j:ℝ)*D.h j-D.ρ))) ∧
  (∀ j,
   (∀ t∈Icc (C.b_mid j+(D.kR j:ℝ)*D.h j+D.ρ) (_a D.hw_pos C.a₁ j),
    _c (D.Q j t)∈_i (_c (D.Γ j (C.b_mid j+(D.kR j:ℝ)*D.h j))) (_c (D.Γ j (_a D.hw_pos C.a₁ j))) ∧
    ∃ c:ℝ,0<c∧deriv (fun r=>_c (D.Q j r)) t=c•(_c (D.Γ j (_a D.hw_pos C.a₁ j))-_c (D.Γ j (C.b_mid j+(D.kR j:ℝ)*D.h j)))) ∧
   InjOn (fun r=>_c (D.Q j r)) (Icc (C.b_mid j+(D.kR j:ℝ)*D.h j+D.ρ) (_a D.hw_pos C.a₁ j))):=by
 rcases D with ⟨hw_pos,Γ,Q,b6,b9,b3,b4,b8,_,_,M,h,o,kL,kR,d0,c8,e,i,V,ρ,k,u,b0,h8,
  _,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,
  l,a2,a3,c9,c0,c1,h9,a7,a5⟩
 set S:=C.S;set tL:=C.b₁;set bm:=C.b_mid;set bb:=C.b_buf;set sb:=S.b;set sa:=_a hw_pos S.a;set ab:=_a hw_pos C.a_buf;set am:=_a hw_pos C.a_mid;set tR:=_a hw_pos C.a₁;let P:Fin w→ℝ→ℂ × ℝ:=fun j t=>_r (M j) (bm j) (h j) ρ (V j) t;set h6:Fin w→ℝ:=fun j=>bm j+(kL j:ℝ)*h j;set h3:Fin w→ℝ:=fun j=>bm j+(kR j:ℝ)*h j;set AL:Fin w→ℂ:=fun j=>_c (Γ j (tL j));set BL:Fin w→ℂ:=fun j=>_c (Γ j (h6 j));set AR:Fin w→ℂ:=fun j=>_c (Γ j (h3 j));set BR:Fin w→ℂ:=fun j=>_c (Γ j (tR j));change ∀ j,4≤kL j∧bb j+3*h j<h6 j∧h6 j ≤ sb j at e;change ∀ j,sa j<h3 j∧h3 j<ab j-3*h j∧kL j+4≤kR j∧kR j+3≤M j+1 at i;change ∀ j,∀ t∈Icc (tL j) (h6 j - ρ),(Q j t).1=S.p j at a7;change ∀ j,∀ t∈Icc (h3 j+ρ) (tR j),(Q j t).1=S.p (_N hw_pos j) at a5;have a8:∀ j,
   (∀ t∈Icc (tL j) (h6 j - ρ),
    _c (Q j t)∈_i (AL j) (BL j) ∧
    ∃ c:ℝ,0<c∧deriv (fun r=>_c (Q j r)) t=c•(BL j-AL j)) ∧
   InjOn (fun r=>_c (Q j r)) (Icc (tL j) (h6 j - ρ)):=by
  intro j;have c3:AL j=(((Γ j (tL j)).2:ℂ)+((S.p j).re:ℂ)*I):=by rw[show AL j=_c (Γ j (tL j)) from rfl,_a9,a2 j (tL j) ⟨le_rfl,by linarith[(l j).1,(l j).2.1,(l j).2.2.1]⟩]
  have c5:BL j=(((Γ j (h6 j)).2:ℂ)+((S.p j).re:ℂ)*I):=by rw[show BL j=_c (Γ j (h6 j)) from rfl,_a9,a2 j (h6 j) ⟨by linarith[(l j).1,(l j).2.1,(e j).2.1,o j],(e j).2.2⟩]
  have a4:(Q j (h6 j - ρ)).2 =
    (Γ j (bm j+((kL j-1:ℕ):ℝ)*h j)).2 +
     ((h j - ρ)/h j)*((Γ j (h6 j)).2-(Γ j (bm j+((kL j-1:ℕ):ℝ)*h j)).2):=by
   rw[b0 j _ ⟨by linarith[(e j).2.1,u j,o j],
    by linarith[(e j).2.2,(l j).2.2.2.1,(l j).2.2.2.2.1,k]⟩]
   let k₀:Fin (M j+1):=⟨kL j-1,by have:=(e j).1;have:=(i j).2.2.1;have:=(i j).2.2.2;omega⟩
   have a6:((k₀.val+1:ℕ):ℝ)=(kL j:ℝ):=by have:=(e j).1;dsimp[k₀];exact_mod_cast (show kL j-1+1=kL j by omega)
   have h1:(kL j:ℝ)=((kL j-1:ℕ):ℝ)+1:=by have:=(e j).1;exact_mod_cast (show kL j=(kL j-1)+1 by omega)
   have a1:=(_U (t₀:=bm j) (o j) k (by linarith[u j]) (V j) k₀ (t:=h6 j - ρ) (Or.inr (by dsimp[k₀,h6];nlinarith[u j,o j])) (Or.inr (by rw[a6]))).1
   have b5:V j k₀.castSucc=Γ j (bm j+((kL j-1:ℕ):ℝ)*h j) :=h8 j k₀.castSucc (Or.inl (by dsimp[k₀];omega))
   have b7:V j k₀.succ=Γ j (h6 j):=by rw[h8 j k₀.succ (Or.inl (by dsimp[k₀];have:=(e j).1;omega))];congr 1;simp[h6,a6]
   dsimp only at a1;rw[a1,b5,b7];simp only[snd_add,smul_snd,snd_sub,smul_eq_mul]
   have c6:h6 j - ρ - (bm j+((k₀.val:ℝ)*h j))=h j - ρ:=by dsimp[k₀,h6];rw[h1];ring
   rw[c6];field_simp[(o j).ne']
  have q:∀ t∈Icc (tL j) (sb j),(Γ j t).2=_d (lift S.L t).2:=fun t ht =>
   congrArg Prod.snd (b3 j t ⟨ht.1,by linarith[ht.2,(l j).2.2.2.1,(l j).2.2.2.2.1,(l j).2.2.2.2.2.1,(l j).2.2.2.2.2.2]⟩)
  have h7:tL j<h6 j - ρ:=by linarith[(l j).1,(l j).2.1,(e j).2.1,u j,o j]
  have h0:bm j+((kL j-1:ℕ):ℝ)*h j<h6 j:=by
   dsimp[h6];have:=(e j).1
   have h1:(kL j:ℝ)=((kL j-1:ℕ):ℝ)+1:=(by exact_mod_cast (show kL j=(kL j-1)+1 by omega));nlinarith[o j]
  have h5:bm j+((kL j-1:ℕ):ℝ)*h j∈Icc (tL j) (sb j) :=⟨by linarith[(l j).1,mul_nonneg (Nat.cast_nonneg (kL j-1)) (o j).le],le_trans h0.le (e j).2.2⟩;have b1:(Q j (tL j)).2=(Γ j (tL j)).2:=congrArg Prod.snd ((b4 j) (tL j) (l j).1.le);have c7:(h j - ρ)/h j≤1:=by rw[div_le_one (o j)];linarith[k]
  rw[c3,c5];refine _bk (b9 j) (b6 j) h7 (a7 j) (fun t ht=>c0 j t ⟨ht.1,by linarith[ht.2,(e j).2.2,k]⟩) (fun t ht=>h9 j t ⟨ht.1,by linarith[ht.2,(e j).2.2,(l j).2.2.2.1,(l j).2.2.2.2.1,(l j).2.2.2.2.2.1,(l j).2.2.2.2.2.2,k]⟩) ?_
  rcases C.hcolL_mono j with hm | ha
  ·left
   have h1:(Γ j (bm j+((kL j-1:ℕ):ℝ)*h j)).2<(Γ j (h6 j)).2:=by
    rw[q _ h5,q _ ⟨le_trans h5.1 h0.le,(e j).2.2⟩];exact hm h5 ⟨le_trans h5.1 h0.le,(e j).2.2⟩ h0
   have h2:(Γ j (tL j)).2<(Γ j (h6 j)).2:=by
    rw[q _ ⟨le_rfl,by linarith[(l j).1,(l j).2.1,(l j).2.2.1]⟩,q _ ⟨by linarith[h7,k],(e j).2.2⟩];exact hm ⟨le_rfl,by linarith[(l j).1,(l j).2.1,(l j).2.2.1]⟩ ⟨by linarith[h7,k],(e j).2.2⟩ (by linarith[h7,k])
   exact⟨fun x hx y hy hxy=>by
    dsimp only;rw[q x ⟨hx.1,by linarith[hx.2,(e j).2.2,k]⟩,q y ⟨hy.1,by linarith[hy.2,(e j).2.2,k]⟩];exact hm ⟨hx.1,by linarith[hx.2,(e j).2.2,k]⟩ ⟨hy.1,by linarith[hy.2,(e j).2.2,k]⟩ hxy,
    by linarith[b1],by rw[a4];nlinarith,h2⟩
  ·right
   have h1:(Γ j (h6 j)).2<(Γ j (bm j+((kL j-1:ℕ):ℝ)*h j)).2:=by
    rw[q _ h5,q _ ⟨le_trans h5.1 h0.le,(e j).2.2⟩];exact ha h5 ⟨le_trans h5.1 h0.le,(e j).2.2⟩ h0
   have h2:(Γ j (h6 j)).2<(Γ j (tL j)).2:=by
    rw[q _ ⟨le_rfl,by linarith[(l j).1,(l j).2.1,(l j).2.2.1]⟩,q _ ⟨by linarith[h7,k],(e j).2.2⟩];exact ha ⟨le_rfl,by linarith[(l j).1,(l j).2.1,(l j).2.2.1]⟩ ⟨by linarith[h7,k],(e j).2.2⟩ (by linarith[h7,k])
   exact⟨fun x hx y hy hxy=>by
    dsimp only;rw[q x ⟨hx.1,by linarith[hx.2,(e j).2.2,k]⟩,q y ⟨hy.1,by linarith[hy.2,(e j).2.2,k]⟩];exact ha ⟨hx.1,by linarith[hx.2,(e j).2.2,k]⟩ ⟨hy.1,by linarith[hy.2,(e j).2.2,k]⟩ hxy,
    by rw[a4];nlinarith,by linarith[b1],h2⟩
 have a9:∀ j,
   (∀ t∈Icc (h3 j+ρ) (tR j),
    _c (Q j t)∈_i (AR j) (BR j) ∧
    ∃ c:ℝ,0<c∧deriv (fun r=>_c (Q j r)) t=c•(BR j-AR j)) ∧
   InjOn (fun r=>_c (Q j r)) (Icc (h3 j+ρ) (tR j)):=by
  intro j;have c2:AR j=(((Γ j (h3 j)).2:ℂ)+((S.p (_N hw_pos j)).re:ℂ)*I):=by rw[show AR j=_c (Γ j (h3 j)) from rfl,_a9,a3 j (h3 j) ⟨(i j).1.le,by linarith[(i j).2.1,(l j).2.2.2.2.2.1,(l j).2.2.2.2.2.2,o j]⟩]
  have c4:BR j=(((Γ j (tR j)).2:ℂ)+((S.p (_N hw_pos j)).re:ℂ)*I):=by rw[show BR j=_c (Γ j (tR j)) from rfl,_a9,a3 j (tR j) ⟨by linarith[(l j).2.2.2.2.1,(l j).2.2.2.2.2.1,(l j).2.2.2.2.2.2],le_rfl⟩]
  have a0:(Q j (h3 j+ρ)).2 =
    (Γ j (h3 j)).2+(ρ / h j)*((Γ j (bm j+((kR j+1:ℕ):ℝ)*h j)).2-(Γ j (h3 j)).2):=by
   rw[b0 j _ ⟨by linarith[(l j).2.2.1,(l j).2.2.2.1,(i j).1,k],
    by linarith[(i j).2.1,u j,o j]⟩]
   let k₀:Fin (M j+1):=⟨kR j,by have:=(i j).2.2.2;omega⟩
   have a1:=(_U (t₀:=bm j) (o j) k (by linarith[u j]) (V j) k₀ (t:=h3 j+ρ) (Or.inr (by dsimp[k₀,h3];linarith)) (Or.inr (by dsimp[k₀,h3];push_cast;nlinarith[u j,o j]))).1
   have b5:V j k₀.castSucc=Γ j (h3 j) :=h8 j k₀.castSucc (Or.inr (by dsimp[k₀];omega))
   have b7:V j k₀.succ=Γ j (bm j+((kR j+1:ℕ):ℝ)*h j) :=h8 j k₀.succ (Or.inr (by dsimp[k₀];omega))
   dsimp only at a1;rw[a1,b5,b7];simp only[snd_add,smul_snd,snd_sub,smul_eq_mul]
   have c6:h3 j+ρ - (bm j+((k₀.val:ℝ)*h j))=ρ:=by dsimp[k₀,h3];ring
   rw[c6];field_simp[(o j).ne']
  have s:∀ t∈Icc (sa j) (tR j),(Γ j t).2=_d (lift S.L t).2:=fun t ht =>
   congrArg Prod.snd (b3 j t ⟨by linarith[(l j).1,(l j).2.1,(l j).2.2.1,(l j).2.2.2.1,ht.1],ht.2⟩)
  have h7:h3 j+ρ<tR j:=by linarith[(i j).2.1,(l j).2.2.2.2.2.1,(l j).2.2.2.2.2.2,u j,o j]
  have v:h3 j<bm j+((kR j+1:ℕ):ℝ)*h j:=by dsimp[h3];push_cast;nlinarith[o j]
  have h4:bm j+((kR j+1:ℕ):ℝ)*h j∈Icc (sa j) (tR j) :=⟨le_trans (i j).1.le v.le,by dsimp[h3] at v;push_cast;linarith[(i j).2.1,(l j).2.2.2.2.2.1,(l j).2.2.2.2.2.2,o j]⟩
  have b2:(Q j (tR j)).2=(Γ j (tR j)).2:=congrArg Prod.snd ((b8 j) (tR j) (l j).2.2.2.2.2.2.le);have c7:0≤ρ / h j:=div_nonneg k.le (o j).le;rw[c2,c4];refine _bk (b9 j) (b6 j) h7 (a5 j) (fun t ht=>c1 j t ⟨by linarith[(i j).1,ht.1,k],ht.2⟩) (fun t ht=>h9 j t ⟨by linarith[(l j).1,(l j).2.1,(l j).2.2.1,(l j).2.2.2.1,(i j).1,ht.1,k],ht.2⟩) ?_
  rcases C.hcolR_mono j with hm | ha
  ·left
   have h1:(Γ j (h3 j)).2<(Γ j (bm j+((kR j+1:ℕ):ℝ)*h j)).2:=by
    rw[s _ ⟨(i j).1.le,le_trans v.le h4.2⟩,s _ h4];exact hm ⟨(i j).1.le,le_trans v.le h4.2⟩ h4 v
   have h2:(Γ j (h3 j)).2<(Γ j (tR j)).2:=by
    rw[s _ ⟨(i j).1.le,by linarith[h7,k]⟩,s _ ⟨by linarith[(l j).2.2.2.2.1,(l j).2.2.2.2.2.1,(l j).2.2.2.2.2.2],le_rfl⟩];exact hm ⟨(i j).1.le,by linarith[h7,k]⟩ ⟨by linarith[(l j).2.2.2.2.1,(l j).2.2.2.2.2.1,(l j).2.2.2.2.2.2],le_rfl⟩ (by linarith[h7,k])
   exact⟨fun x hx y hy hxy=>by
    dsimp only;rw[s x ⟨by linarith[(i j).1,hx.1,k],hx.2⟩,s y ⟨by linarith[(i j).1,hy.1,k],hy.2⟩];exact hm ⟨by linarith[(i j).1,hx.1,k],hx.2⟩ ⟨by linarith[(i j).1,hy.1,k],hy.2⟩ hxy,
    by rw[a0];nlinarith,by linarith[b2],h2⟩
  ·right
   have h1:(Γ j (bm j+((kR j+1:ℕ):ℝ)*h j)).2<(Γ j (h3 j)).2:=by
    rw[s _ ⟨(i j).1.le,le_trans v.le h4.2⟩,s _ h4];exact ha ⟨(i j).1.le,le_trans v.le h4.2⟩ h4 v
   have h2:(Γ j (tR j)).2<(Γ j (h3 j)).2:=by
    rw[s _ ⟨(i j).1.le,by linarith[h7,k]⟩,s _ ⟨by linarith[(l j).2.2.2.2.1,(l j).2.2.2.2.2.1,(l j).2.2.2.2.2.2],le_rfl⟩];exact ha ⟨(i j).1.le,by linarith[h7,k]⟩ ⟨by linarith[(l j).2.2.2.2.1,(l j).2.2.2.2.2.1,(l j).2.2.2.2.2.2],le_rfl⟩ (by linarith[h7,k])
   exact⟨fun x hx y hy hxy=>by
    dsimp only;rw[s x ⟨by linarith[(i j).1,hx.1,k],hx.2⟩,s y ⟨by linarith[(i j).1,hy.1,k],hy.2⟩];exact ha ⟨by linarith[(i j).1,hx.1,k],hx.2⟩ ⟨by linarith[(i j).1,hy.1,k],hy.2⟩ hxy,
    by linarith[b2],by rw[a0];nlinarith,h2⟩
 exact⟨a8,a9⟩
lemma _cl {K:Knot} {w:ℕ} {C:_P K w} {δ_target:ℝ} (D:_bl C δ_target) :
  ∀ j (i:Fin (D.n_int j+3)),
   let tc:=C.b_mid j+((D.kL j+i.val:ℕ):ℝ)*D.h j;let t_lo:=if i.val=0 then C.b₁ j else tc-D.h j+D.ρ;let t_hi:=if i.val=D.n_int j+2 then _a D.hw_pos C.a₁ j else tc+D.h j-D.ρ;(∀ t∈Icc (tc-D.ρ) (tc+D.ρ),‖_c (D.Q j t)-D.Qch j i‖<D.d_sep/4) ∧
   (∀ t∈Icc t_lo t_hi,deriv (fun r=>_c (D.Q j r)) t≠0) ∧
   InjOn (fun r=>_c (D.Q j r)) (Icc t_lo t_hi):=by
 obtain⟨c4,c3⟩:=_b4 D;rcases D with ⟨hw_pos,Γ,Q,l2,i3,f2,j9,k0,_,_,M,h,q,kL,kR,n_int,v,l,o,V,ρ,a0,a4,g1,b5,l4,e8,l5,segs',Qch,j5,c1,g0,d5,a5,d6,d9,d1,_,b7,b9,_,a7,a8,b6,b8,a9,c8,d3,d_sep,_,_,_,U_max,f5,g2,u,b2,b3,l0,k4,k1,f6,j6,j7⟩
 set S:=C.S;set tL:=C.b₁;set bm:=C.b_mid;set bb:=C.b_buf;set sb:=S.b;set sa:=_a hw_pos S.a;set ab:=_a hw_pos C.a_buf;set am:=_a hw_pos C.a_mid;set tR:=_a hw_pos C.a₁;let P:Fin w→ℝ→ℂ × ℝ:=fun j t=>_r (M j) (bm j) (h j) ρ (V j) t;set h9:Fin w→ℝ:=fun j=>bm j+(kL j:ℝ)*h j;set h5:Fin w→ℝ:=fun j=>bm j+(kR j:ℝ)*h j;set AL:Fin w→ℂ:=fun j=>_c (Γ j (tL j));set BL:Fin w→ℂ:=fun j=>_c (Γ j (h9 j));set AR:Fin w→ℂ:=fun j=>_c (Γ j (h5 j));set BR:Fin w→ℂ:=fun j=>_c (Γ j (tR j));change ∀ j,4≤kL j∧bb j+3*h j<h9 j∧h9 j ≤ sb j at l;change ∀ j,sa j<h5 j∧h5 j<ab j-3*h j∧kL j+4≤kR j∧kR j+3≤M j+1 at o;change ∀ j,Qch j 0=BL j at d5;change ∀ j,Qch j (Fin.last (n_int j+2))=AR j at a5;change ∀ j,(AL j,BL j)∈e8∧(AR j,BR j)∈e8 at a7;change ∀ e∈e8,(∃ j,e=(AL j,BL j))∨(∃ j,e=(AR j,BR j)) at a8;change ∀ i j,i≠j → Disjoint (_i (AL i) (BL i)) (_i (AL j) (BL j)) at b6;change ∀ i j,i≠j → Disjoint (_i (AR i) (BR i)) (_i (AR j) (BR j)) at b8;change ∀ i j,Disjoint (_i (AL i) (BL i)) (_i (AR j) (BR j)) at a9;change ∀ j,AL j≠BL j at c8;change ∀ j,AR j≠BR j at d3
 change ∀ j,(∀ t∈Icc (tL j) (h9 j - ρ),_c (Q j t)∈_i (AL j) (BL j) ∧∃ c:ℝ,0<c∧deriv (fun r=>_c (Q j r)) t=c•(BL j-AL j)) ∧InjOn (fun r=>_c (Q j r)) (Icc (tL j) (h9 j - ρ)) at c4;change ∀ j,(∀ t∈Icc (h5 j+ρ) (tR j),_c (Q j t)∈_i (AR j) (BR j) ∧∃ c:ℝ,0<c∧deriv (fun r=>_c (Q j r)) t=c•(BR j-AR j)) ∧InjOn (fun r=>_c (Q j r)) (Icc (h5 j+ρ) (tR j)) at c3;have h3:∀ a b:ℂ,a∈_i a b:=fun a b=>⟨0,⟨le_rfl,zero_le_one⟩,by simp⟩;have h4:∀ a b:ℂ,b∈_i a b:=fun a b=>⟨1,⟨zero_le_one,le_rfl⟩,by simp⟩;let V2:(j:Fin w) → Fin (M j+2)→ℂ:=fun j k=>_c (V j k);have g6:∀ j t,_c (P j t)=_r (M j) (bm j) (h j) ρ (V2 j) t:=fun j t =>
  _ba _c.toLinearMap (M j) (bm j) (h j) ρ (V j) t
 have c6:∀ j,∀ t∈Icc (bb j) (ab j),
   _c (Q j t)=_r (M j) (bm j) (h j) ρ (V2 j) t:=fun j t ht=>by
  rw[g1 j t ht];exact g6 j t
 have a6:∀ j,∀ t∈Ioo (bb j) (ab j),
   deriv (fun r=>_c (Q j r)) t=deriv (_r (M j) (bm j) (h j) ρ (V2 j)) t:=fun j t ht=>by
  have k9:(fun r=>_c (Q j r)) =ᶠ[nhds t] _r (M j) (bm j) (h j) ρ (V2 j):=by
   filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs;exact c6 j s ⟨hs.1.le,hs.2.le⟩
  exact k9.deriv_eq
 have d2:∀ j (i:Fin (n_int j+3)),
   let tc:=bm j+((kL j+i.val:ℕ):ℝ)*h j;let t_lo:=if i.val=0 then tL j else tc-h j+ρ;let t_hi:=if i.val=n_int j+2 then tR j else tc+h j - ρ;(∀ t∈Icc (tc - ρ) (tc+ρ),‖_c (Q j t)-Qch j i‖<d_sep/4) ∧
   (∀ t∈Icc t_lo t_hi,deriv (fun r=>_c (Q j r)) t≠0) ∧
   InjOn (fun r=>_c (Q j r)) (Icc t_lo t_hi):=by
  intro j i;set tc:=bm j+((kL j+i.val:ℕ):ℝ)*h j;set t_lo:=if i.val=0 then tL j else tc-h j+ρ;set t_hi:=if i.val=n_int j+2 then tR j else tc+h j - ρ;let k₀:Fin (M j):=⟨kL j+i.val-1,by have:=(l j).1;have:=v j;have:=(o j).2.2.2;have:=i.isLt;omega⟩
  have c2:bm j+((k₀.val+1:ℕ):ℝ)*h j=tc:=by have:=(l j).1;dsimp[k₀,tc];congr 2;exact_mod_cast (show kL j+i.val-1+1=kL j+i.val by omega)
  have e9:Icc (tc - ρ) (tc+ρ)⊆Ioo (bb j) (ab j):=fun t ht=>by
   have f1:h9 j≤tc:=by dsimp[h9,tc];push_cast;nlinarith[(Nat.cast_nonneg i.val:(0:ℝ)≤_),q j]
   have f4:tc≤h5 j:=by
    dsimp[h5,tc];have:=v j;have:=i.isLt
    have k2:((kL j+i.val:ℕ):ℝ)≤(kR j:ℝ):=(by exact_mod_cast (show kL j+i.val≤kR j by omega));nlinarith[q j]
   exact⟨by
    linarith[(l j).2.1,f1,ht.1,a4 j,q j],
    by linarith[(o j).2.1,f4,ht.2,a4 j,q j]⟩
  have e6:V2 j k₀.castSucc.succ=Qch j i:=by
   have h1:=b9 j i;have e3:k₀.castSucc.succ=⟨kL j+i.val,by have:=v j;have:=(o j).2.2.2;have:=i.isLt;omega⟩:=by
    apply Fin.ext;dsimp[k₀];have:=(l j).1;omega
   simpa[V2,e3] using h1
  set c7:ℂ:=(h j)⁻¹•(V2 j k₀.castSucc.succ-V2 j k₀.castSucc.castSucc);set c0:ℂ:=(h j)⁻¹•(V2 j k₀.succ.succ-V2 j k₀.succ.castSucc);have i6:∀ t∈Icc (tc - ρ) (tc+ρ),‖_c (Q j t)-Qch j i‖<d_sep/4:=by
   intro t ht;have f0:=e9 ht;rw[c6 j t ⟨f0.1.le,f0.2.le⟩];have hc:=(_ab (t₀:=bm j) (q j) a0 (by linarith[a4 j]) (V2 j) k₀ (t:=t) (by rw[c2];exact ht)).1
   dsimp only at hc;change ‖_r (M j) (bm j) (h j) ρ (V2 j) t-V2 j k₀.castSucc.succ‖≤ρ*(‖c7‖+‖c0‖) at hc;rw[e6] at hc;have l1:‖c7‖≤U_max:=f5 j k₀.castSucc;have l6:‖c0‖≤U_max:=f5 j k₀.succ;have i1:ρ*(‖c7‖+‖c0‖)≤2*ρ*U_max:=(by nlinarith[a0]);have i5:0≤U_max:=le_trans (norm_nonneg _) l1;nlinarith[a0,g2,hc,i1,i5]
  have e7:∃(e₁:ℂ × ℂ) (c₁:ℝ),e₁∈segs'∧(Qch j i=e₁.2)∧0<c₁∧c7=c₁•(e₁.2-e₁.1):=by
   by_cases h0 : i.val=0
   ·refine⟨(AL j,BL j),((Γ j (h9 j)).2-(Γ j (bm j+((kL j-1:ℕ):ℝ)*h j)).2)/(h j*((Γ j (h9 j)).2-(Γ j (tL j)).2)),c1 (a7 j).1,
     by have j3:i=0:=Fin.ext h0;rw[j3,d5 j],?_,?_⟩
    ·have c5:bm j+((kL j-1:ℕ):ℝ)*h j<h9 j:=by
      dsimp[h9];have:=(l j).1
      have h1:(kL j:ℝ)=((kL j-1:ℕ):ℝ)+1:=(by exact_mod_cast (show kL j=(kL j-1)+1 by omega));nlinarith[q j]
     have b1:bm j+((kL j-1:ℕ):ℝ)*h j∈Icc (tL j) (sb j) :=⟨by linarith[(u j).1,mul_nonneg (Nat.cast_nonneg (kL j-1)) (q j).le],le_trans c5.le (l j).2.2⟩;have h7:∀ t∈Icc (tL j) (sb j),(Γ j t).2=_d (lift S.L t).2:=fun t ht =>
      congrArg Prod.snd (f2 j t ⟨ht.1,by linarith[ht.2,(u j).2.2.2.1,(u j).2.2.2.2.1,(u j).2.2.2.2.2.1,(u j).2.2.2.2.2.2]⟩)
     have a1:tL j<h9 j:=(by linarith[(u j).1,(u j).2.1,(l j).2.1,q j]);rcases C.hcolL_mono j with hm | ha
     ·have h1:(Γ j (bm j+((kL j-1:ℕ):ℝ)*h j)).2<(Γ j (h9 j)).2:=by
       rw[h7 _ b1,h7 _ ⟨a1.le,(l j).2.2⟩];exact hm b1 ⟨a1.le,(l j).2.2⟩ c5
      have h2:(Γ j (tL j)).2<(Γ j (h9 j)).2:=by
       rw[h7 _ ⟨le_rfl,by linarith[(u j).1,(u j).2.1,(u j).2.2.1]⟩,h7 _ ⟨a1.le,(l j).2.2⟩];exact hm ⟨le_rfl,by linarith[(u j).1,(u j).2.1,(u j).2.2.1]⟩ ⟨a1.le,(l j).2.2⟩ a1
      exact div_pos (by linarith) (mul_pos (q j) (by linarith))
     ·have h1:(Γ j (h9 j)).2<(Γ j (bm j+((kL j-1:ℕ):ℝ)*h j)).2:=by
       rw[h7 _ b1,h7 _ ⟨a1.le,(l j).2.2⟩];exact ha b1 ⟨a1.le,(l j).2.2⟩ c5
      have h2:(Γ j (h9 j)).2<(Γ j (tL j)).2:=by
       rw[h7 _ ⟨le_rfl,by linarith[(u j).1,(u j).2.1,(u j).2.2.1]⟩,h7 _ ⟨a1.le,(l j).2.2⟩];exact ha ⟨le_rfl,by linarith[(u j).1,(u j).2.1,(u j).2.2.1]⟩ ⟨a1.le,(l j).2.2⟩ a1
      exact div_pos_of_neg_of_neg (by linarith) (mul_neg_of_pos_of_neg (q j) (by linarith))
    ·have f7:V j k₀.castSucc.castSucc=Γ j (bm j+((kL j-1:ℕ):ℝ)*h j):=by
      rw[b5 j k₀.castSucc.castSucc (Or.inl (by dsimp[k₀];omega))]
      congr 1;dsimp[k₀];rw[show ((kL j+i.val-1:ℕ):ℝ)=((kL j-1:ℕ):ℝ) by exact_mod_cast (show kL j+i.val-1=kL j-1 by omega)]
     have d4:V j k₀.castSucc.succ=Γ j (h9 j):=by
      rw[b5 j k₀.castSucc.succ (Or.inl (by dsimp[k₀];have:=(l j).1;omega))]
      congr 1;dsimp[k₀,h9];rw[show ((kL j+i.val-1+1:ℕ):ℝ)=(kL j:ℝ) by exact_mod_cast (show kL j+i.val-1+1=kL j by have:=(l j).1;omega)]
     have d8:(Γ j (h9 j)).2-(Γ j (tL j)).2≠0:=by
      intro h0';apply c8 j;apply Complex.ext
      ·simp[AL,BL,_a1];linarith
      ·simp[AL,BL,_a6,b2 j (tL j) ⟨le_rfl,by linarith[(u j).1,(u j).2.1,(u j).2.2.1]⟩,b2 j (h9 j) ⟨by linarith[(u j).1,(u j).2.1,(l j).2.1,q j],(l j).2.2⟩]
     have b1:bm j+((kL j-1:ℕ):ℝ)*h j∈Icc (tL j) (sb j):=by
      have:=(l j).1
      have h1:(kL j:ℝ)=((kL j-1:ℕ):ℝ)+1:=(by exact_mod_cast (show kL j=(kL j-1)+1 by omega));exact⟨by
       linarith[(u j).1,mul_nonneg (Nat.cast_nonneg (kL j-1)) (q j).le],
       by nlinarith[(l j).2.2,q j]⟩
     dsimp only[c7,V2];rw[f7,d4];apply Complex.ext
     ·simp only[real_smul,mul_re,ofReal_re,ofReal_im,sub_re,
       _a1,AL,BL,zero_mul,sub_zero]
      field_simp[(q j).ne',d8]
     ·simp only[real_smul,mul_im,ofReal_re,ofReal_im,sub_im,
       _a6,AL,BL,zero_mul,add_zero,
       b2 j _ b1,
       b2 j (h9 j) ⟨by linarith[(u j).1,(u j).2.1,(l j).2.1,q j],(l j).2.2⟩,
       b2 j (tL j) ⟨le_rfl,by linarith[(u j).1,(u j).2.1,(u j).2.2.1]⟩,sub_self,mul_zero]
   ·let a2:Fin (n_int j+2):=⟨i.val-1,by have:=i.isLt;omega⟩
    have e4:a2.succ=i:=Fin.ext (by dsimp[a2];omega)
    have h1:V2 j k₀.castSucc.castSucc=Qch j a2.castSucc:=by
     have i7:=b9 j a2.castSucc;have e3:k₀.castSucc.castSucc=⟨kL j+a2.castSucc.val,by have:=v j;have:=(o j).2.2.2;have:=a2.isLt;omega⟩:=by
      apply Fin.ext;dsimp[k₀,a2];have:=(l j).1;omega
     simpa[V2,e3] using i7
    refine⟨(Qch j a2.castSucc,Qch j a2.succ),(h j)⁻¹,d6 j a2,by rw[e4],inv_pos.mpr (q j),?_⟩
    dsimp only[c7];rw[h1,e6,e4]
  have e2:∃(e₂:ℂ × ℂ) (c₂:ℝ),e₂∈segs'∧(Qch j i=e₂.1)∧0<c₂∧c0=c₂•(e₂.2-e₂.1):=by
   by_cases d7 : i.val=n_int j+2
   ·refine⟨(AR j,BR j),((Γ j (bm j+((kR j+1:ℕ):ℝ)*h j)).2-(Γ j (h5 j)).2)/(h j*((Γ j (tR j)).2-(Γ j (h5 j)).2)),c1 (a7 j).2,
     by have i8:i=Fin.last (n_int j+2):=Fin.ext d7;rw[i8,a5 j],?_,?_⟩
    ·have h8:h5 j<bm j+((kR j+1:ℕ):ℝ)*h j:=by dsimp[h5];push_cast;nlinarith[q j]
     have b0:bm j+((kR j+1:ℕ):ℝ)*h j∈Icc (sa j) (tR j) :=⟨le_trans (o j).1.le h8.le,by dsimp[h5] at h8;push_cast;linarith[(o j).2.1,(u j).2.2.2.2.2.1,(u j).2.2.2.2.2.2,q j]⟩
     have h6:∀ t∈Icc (sa j) (tR j),(Γ j t).2=_d (lift S.L t).2:=fun t ht =>
      congrArg Prod.snd (f2 j t ⟨by linarith[(u j).1,(u j).2.1,(u j).2.2.1,(u j).2.2.2.1,ht.1],ht.2⟩)
     have a3:h5 j<tR j:=(by linarith[(o j).2.1,(u j).2.2.2.2.2.1,(u j).2.2.2.2.2.2,q j]);rcases C.hcolR_mono j with hm | ha
     ·have h1:(Γ j (h5 j)).2<(Γ j (bm j+((kR j+1:ℕ):ℝ)*h j)).2:=by
       rw[h6 _ ⟨(o j).1.le,a3.le⟩,h6 _ b0];exact hm ⟨(o j).1.le,a3.le⟩ b0 h8
      have h2:(Γ j (h5 j)).2<(Γ j (tR j)).2:=by
       rw[h6 _ ⟨(o j).1.le,a3.le⟩,h6 _ ⟨by linarith[(u j).2.2.2.2.1,(u j).2.2.2.2.2.1,(u j).2.2.2.2.2.2],le_rfl⟩];exact hm ⟨(o j).1.le,a3.le⟩ ⟨by linarith[(u j).2.2.2.2.1,(u j).2.2.2.2.2.1,(u j).2.2.2.2.2.2],le_rfl⟩ a3
      exact div_pos (by linarith) (mul_pos (q j) (by linarith))
     ·have h1:(Γ j (bm j+((kR j+1:ℕ):ℝ)*h j)).2<(Γ j (h5 j)).2:=by
       rw[h6 _ ⟨(o j).1.le,a3.le⟩,h6 _ b0];exact ha ⟨(o j).1.le,a3.le⟩ b0 h8
      have h2:(Γ j (tR j)).2<(Γ j (h5 j)).2:=by
       rw[h6 _ ⟨(o j).1.le,a3.le⟩,h6 _ ⟨by linarith[(u j).2.2.2.2.1,(u j).2.2.2.2.2.1,(u j).2.2.2.2.2.2],le_rfl⟩];exact ha ⟨(o j).1.le,a3.le⟩ ⟨by linarith[(u j).2.2.2.2.1,(u j).2.2.2.2.2.1,(u j).2.2.2.2.2.2],le_rfl⟩ a3
      exact div_pos_of_neg_of_neg (by linarith) (mul_neg_of_pos_of_neg (q j) (by linarith))
    ·have k8:kL j+i.val=kR j:=by have:=v j;omega
     have d4:V j k₀.succ.castSucc=Γ j (h5 j):=by
      rw[b5 j k₀.succ.castSucc (Or.inr (by dsimp[k₀];have:=(l j).1;omega))]
      congr 1;dsimp[k₀,h5];rw[show ((kL j+i.val-1+1:ℕ):ℝ)=(kR j:ℝ) by exact_mod_cast (show kL j+i.val-1+1=kR j by have:=(l j).1;omega)]
     have f3:V j k₀.succ.succ=Γ j (bm j+((kR j+1:ℕ):ℝ)*h j):=by
      rw[b5 j k₀.succ.succ (Or.inr (by dsimp[k₀];have:=(l j).1;omega))]
      congr 1;dsimp[k₀];rw[show ((kL j+i.val-1+1+1:ℕ):ℝ)=((kR j+1:ℕ):ℝ) by exact_mod_cast (show kL j+i.val-1+1+1=kR j+1 by have:=(l j).1;omega)]
     have d8:(Γ j (tR j)).2-(Γ j (h5 j)).2≠0:=by
      intro h0';apply d3 j;apply Complex.ext
      ·simp[AR,BR,_a1];linarith
      ·simp[AR,BR,_a6,b3 j (h5 j) ⟨(o j).1.le,by linarith[(o j).2.1,(u j).2.2.2.2.2.1,(u j).2.2.2.2.2.2,q j]⟩,b3 j (tR j) ⟨by linarith[(u j).2.2.2.2.1,(u j).2.2.2.2.2.1,(u j).2.2.2.2.2.2],le_rfl⟩]
     have b0:bm j+((kR j+1:ℕ):ℝ)*h j∈Icc (sa j) (tR j):=by
      have h8:h5 j<bm j+((kR j+1:ℕ):ℝ)*h j:=by dsimp[h5];push_cast;nlinarith[q j]
      exact⟨le_trans (o j).1.le h8.le,by dsimp[h5] at h8;push_cast;linarith[(o j).2.1,(u j).2.2.2.2.2.1,(u j).2.2.2.2.2.2,q j]⟩
     dsimp only[c0,V2];rw[d4,f3];apply Complex.ext
     ·simp only[real_smul,mul_re,ofReal_re,ofReal_im,sub_re,
       _a1,AR,BR,zero_mul,sub_zero]
      field_simp[(q j).ne',d8]
     ·simp only[real_smul,mul_im,ofReal_re,ofReal_im,sub_im,
       _a6,AR,BR,zero_mul,add_zero,
       b3 j _ b0,
       b3 j (h5 j) ⟨(o j).1.le,by linarith[(o j).2.1,(u j).2.2.2.2.2.1,(u j).2.2.2.2.2.2,q j]⟩,
       b3 j (tR j) ⟨by linarith[(u j).2.2.2.2.1,(u j).2.2.2.2.2.1,(u j).2.2.2.2.2.2],le_rfl⟩,sub_self,mul_zero]
   ·let b4:Fin (n_int j+2):=⟨i.val,by have:=i.isLt;omega⟩
    have g3:b4.castSucc=i:=Fin.ext rfl;have h2:V2 j k₀.succ.succ=Qch j b4.succ:=by
     have i7:=b9 j b4.succ;have e3:k₀.succ.succ=⟨kL j+b4.succ.val,by have:=v j;have:=(o j).2.2.2;have:=b4.isLt;omega⟩:=by
      apply Fin.ext;dsimp[k₀,b4];have:=(l j).1;omega
     simpa[V2,e3] using i7
    refine⟨(Qch j b4.castSucc,Qch j b4.succ),(h j)⁻¹,d6 j b4,by rw[g3],inv_pos.mpr (q j),?_⟩
    have g4:V2 j k₀.succ.castSucc=Qch j i:=e6;dsimp only[c0];rw[h2,g4,g3]
  obtain⟨e₁,c₁,g8,i4,j1,e1⟩:=e7;obtain⟨e₂,c₂,k6,j4,i9,e0⟩:=e2;have k3:e₁≠e₂:=by
   intro l3;subst l3;exact (g0.hsegs e₁ g8).1 (j4.symm.trans i4)
  have g7:_t c7 c0≠0:=by
   rw[e1,e0];have hc:_t (c₁•(e₁.2-e₁.1)) (c₂•(e₂.2-e₂.1)) =
     c₁*c₂*_t (e₁.2-e₁.1) (e₂.2-e₂.1):=by
    unfold _t;simp only[real_smul,mul_re,mul_im,ofReal_re,ofReal_im];ring
   rw[hc];exact mul_ne_zero (mul_ne_zero j1.ne' i9.ne') (g0.hinc_nonpar e₁ g8 e₂ k6 k3 (Or.inr (Or.inr (Or.inl (i4.symm.trans j4)))))
  have f8:=_dg (f:=fun r=>_c (Q j r)) (_c.contDiff.comp (i3 j)) (t_lo:=t_lo) (t_c:=tc) (t_hi:=t_hi) (ρ:=ρ) g7
   (fun t ht=>by
    by_cases h0 : i.val=0
    ·have j2:tc=h9 j:=by dsimp[tc,h9];simp[h0]
     simp only[t_lo,if_pos h0,j2] at ht
     obtain⟨c,hc,f9⟩:=((c4 j).1 t ht).2;have g5:e₁=(AL j,BL j):=by
      have i0:(AL j,BL j)∈segs':=c1 (a7 j).1;by_contra k7
      have hq1':BL j=e₁.2:=by have j3:i=0:=Fin.ext h0;rw[← d5 j,← j3];exact i4
      have hdet':=g0.hinc_nonpar (AL j,BL j) i0 e₁ g8 (Ne.symm k7) (Or.inr (Or.inr (Or.inr hq1')));exact hdet' (by
       have:e₁=(AL j,BL j):=by
        rcases b7 e₁ g8 with he0 | ⟨j',m',hm'⟩
        ·rcases a8 e₁ he0 with ⟨j',rfl⟩ | ⟨j',rfl⟩
         ·by_cases d0 : j'=j; · subst d0;rfl
          ·exact (disjoint_left.mp (b6 j j' (Ne.symm d0)) (h4 _ _) (hq1'.symm▸h4 _ _)).elim
         ·exact (disjoint_left.mp (a9 j j') (h4 _ _) (hq1'.symm▸h4 _ _)).elim
        ·rw[hm'] at hq1'
         by_cases d0 : j'=j
         ·subst d0
          have i2:Qch j' 0=Qch j' m'.succ:=(d5 j').trans hq1';exact absurd (d9 j' i2) (Fin.succ_ne_zero m').symm
         ·exact absurd ((d5 j).trans hq1') (d1 j j' (Ne.symm d0) 0 m'.succ)
       exact absurd this k7)
     rw[g5] at e1;refine⟨c/c₁,div_pos hc j1,?_⟩
     rw[f9,e1,smul_smul,div_mul_cancel₀ _ j1.ne']
    ·simp only[t_lo,if_neg h0] at ht
     have c9:t∈Ioo (bb j) (ab j):=by
      have f1:h9 j≤tc-h j:=by
       dsimp[h9,tc];have h1:(kL j:ℝ)+1≤((kL j+i.val:ℕ):ℝ):=(by exact_mod_cast (show kL j+1≤kL j+i.val by omega));nlinarith[q j]
      have f4:tc≤h5 j:=by
       dsimp[h5,tc];have:=v j;have:=i.isLt
       have k2:((kL j+i.val:ℕ):ℝ)≤(kR j:ℝ):=(by exact_mod_cast (show kL j+i.val≤kR j by omega));nlinarith[q j]
      exact⟨by
       linarith[(l j).2.1,f1,ht.1,a0,q j],
       by linarith[(o j).2.1,f4,ht.2,a0,q j]⟩
     rw[a6 j t c9];have e5:=(_U (t₀:=bm j) (q j) a0 (by linarith[a4 j]) (V2 j) k₀.castSucc (t:=t)
      (Or.inr (by
       dsimp only[Fin.val_castSucc,k₀,tc] at ht ⊢;have:=(l j).1
       have h1:((kL j+i.val:ℕ):ℝ)=((kL j+i.val-1:ℕ):ℝ)+1:=(by exact_mod_cast (show kL j+i.val=(kL j+i.val-1)+1 by omega));rw[h1] at ht;linarith[ht.1]))
      (Or.inr (by rw[show bm j+((k₀.castSucc.val+1:ℕ):ℝ)*h j=tc from c2];exact ht.2))).2
     exact⟨1,zero_lt_one,by rw[one_smul];exact e5⟩)
   (fun t ht=>by
    have c9:=e9 ht;rw[a6 j t c9];have hc:=(_ab (t₀:=bm j) (q j) a0 (by linarith[a4 j]) (V2 j) k₀ (t:=t) (by rw[c2];exact ht)).2
    rw[c2] at hc;exact⟨_w ((t-tc+ρ)/(2*ρ)),_G _,hc⟩)
   (fun t ht=>by
    by_cases d7 : i.val=n_int j+2
    ·have j2:tc=h5 j:=by dsimp[tc,h5];have:=v j;simp[show kL j+i.val=kR j by omega]
     simp only[t_hi,if_pos d7,j2] at ht
     obtain⟨c,hc,f9⟩:=((c3 j).1 t ht).2;have g9:e₂=(AR j,BR j):=by
      have hq2':AR j=e₂.1:=by have i8:i=Fin.last (n_int j+2):=Fin.ext d7;rw[← a5 j,← i8];exact j4
      rcases b7 e₂ k6 with he0 | ⟨j',m',hm'⟩
      ·rcases a8 e₂ he0 with ⟨j',rfl⟩ | ⟨j',rfl⟩
       ·exact (disjoint_left.mp (a9 j' j) (h3 _ _) (hq2'▸h3 _ _)).elim
       ·by_cases d0 : j'=j; · subst d0;rfl
        ·exact (disjoint_left.mp (b8 j j' (Ne.symm d0)) (h3 _ _) (hq2'.symm▸h3 _ _)).elim
      ·rw[hm'] at hq2'
       by_cases d0 : j'=j
       ·subst d0
        have j0:Qch j' (Fin.last (n_int j'+2))=Qch j' m'.castSucc:=(a5 j').trans hq2';have k5:=d9 j' j0;have j8:=congrArg Fin.val k5;dsimp at j8;have:=m'.isLt;omega
       ·exact absurd ((a5 j).trans hq2') (d1 j j' (Ne.symm d0) (Fin.last (n_int j+2)) m'.castSucc)
     rw[g9] at e0;refine⟨c/c₂,div_pos hc i9,?_⟩
     rw[f9,e0,smul_smul,div_mul_cancel₀ _ i9.ne']
    ·simp only[t_hi,if_neg d7] at ht
     have c9:t∈Ioo (bb j) (ab j):=by
      have f1:h9 j≤tc:=by dsimp[h9,tc];push_cast;nlinarith[(Nat.cast_nonneg i.val:(0:ℝ)≤_),q j]
      have f4:tc+h j≤h5 j:=by
       dsimp[h5,tc];have:=v j;have:=i.isLt
       have k2:((kL j+i.val:ℕ):ℝ)+1≤(kR j:ℝ):=(by exact_mod_cast (show kL j+i.val+1≤kR j by omega));nlinarith[q j]
      exact⟨by
       linarith[(l j).2.1,f1,ht.1,a0,q j],
       by linarith[(o j).2.1,f4,ht.2,a0,q j]⟩
     rw[a6 j t c9];have e5:=(_U (t₀:=bm j) (q j) a0 (by linarith[a4 j]) (V2 j) k₀.succ (t:=t) (Or.inr (by rw[show bm j+(k₀.succ.val:ℝ)*h j=tc from c2];exact ht.1))
      (Or.inr (by
       dsimp only[Fin.val_succ,k₀,tc] at ht ⊢;have:=(l j).1
       have h1:((kL j+i.val-1+1+1:ℕ):ℝ)=((kL j+i.val:ℕ):ℝ)+1:=(by exact_mod_cast (show kL j+i.val-1+1+1=kL j+i.val+1 by omega));rw[h1];linarith[ht.2]))).2
     exact⟨1,zero_lt_one,by rw[one_smul];exact e5⟩)
  exact⟨i6,f8.1,f8.2⟩
 exact d2
lemma _cc {K:Knot} {w:ℕ} (C:_P K w) {δ_target:ℝ} (hδ_target:0<δ_target) :
  let hw_pos:0<w:=by have:=C.hw;omega
  let S:=C.S;∃(Γ Q:Fin w→ℝ→ℂ × ℝ),(∀ j,ContDiff ℝ ∞ (Γ j)∧ContDiff ℝ ∞ (Q j)) ∧(∀ j,∀ t∈Icc (C.b₁ j) (_a hw_pos C.a₁ j),Γ j t=((lift S.L t).1,_d (lift S.L t).2)) ∧(∀ j,∀ t∈Icc (C.b₁ j) (C.b_mid j),Q j t=Γ j t) ∧(∀ j,∀ t∈Icc (_a hw_pos C.a_mid j) (_a hw_pos C.a₁ j),Q j t=Γ j t) ∧(∀ j,∀ t∈Icc (C.b₁ j) (_a hw_pos C.a₁ j),‖Q j t - Γ j t‖<δ_target∧‖deriv (Q j) t-deriv (Γ j) t‖<δ_target) ∧(∀ j,∀ t∈Ioo (C.b₁ j) (_a hw_pos C.a₁ j),(Q j t).2∈Ioo (S.η / 2) (2*π - S.η / 2)) ∧(∀ j,∀ t∈Icc (C.b₁ j) (_a hw_pos C.a₁ j),deriv (fun r=>_c (Q j r)) t≠0) ∧
   (∀ j₁ t₁ j₂ t₂,t₁∈Icc (C.b₁ j₁) (_a hw_pos C.a₁ j₁) →t₂∈Icc (C.b₁ j₂) (_a hw_pos C.a₁ j₂) →(j₁,t₁)≠(j₂,t₂) →
    _c (Q j₁ t₁)=_c (Q j₂ t₂) →
    _t (deriv (fun r=>_c (Q j₁ r)) t₁) (deriv (fun r=>_c (Q j₂ r)) t₂)≠0) ∧
   (∀ j₁ t₁ j₂ t₂ j₃ t₃,t₁∈Icc (C.b₁ j₁) (_a hw_pos C.a₁ j₁) →t₂∈Icc (C.b₁ j₂) (_a hw_pos C.a₁ j₂) →t₃∈Icc (C.b₁ j₃) (_a hw_pos C.a₁ j₃) →
    _c (Q j₁ t₁)=_c (Q j₂ t₂) →
    _c (Q j₁ t₁)=_c (Q j₃ t₃) →
    (j₁,t₁)=(j₂,t₂)∨(j₁,t₁)=(j₃,t₃)∨(j₂,t₂)=(j₃,t₃)) ∧
   ({y:ℂ | ∃ j₁ t₁ j₂ t₂,
    t₁∈Icc (C.b₁ j₁) (_a hw_pos C.a₁ j₁) ∧
    t₂∈Icc (C.b₁ j₂) (_a hw_pos C.a₁ j₂) ∧
    (j₁,t₁)≠(j₂,t₂) ∧
    _c (Q j₁ t₁)=y∧_c (Q j₂ t₂)=y}).Finite:=by
 classical
 obtain⟨D⟩:=_cs C hδ_target;obtain⟨a2,a0⟩:=_b4 D;have v:=_cl D;rcases D with ⟨hw_pos,Γ,Q,hΓ_cd,hQ_cd,hΓ_eq,hQ_eq_L,hQ_eq_R,hQ_close,hQ_ang_mid,M,h,hh_pos,kL,kR,n_int,hn_int_eq,hkL_bounds,hkR_bounds,V,ρ,hρ_pos,hρ_le_h4,hQ_eq_P,hV_unpert,pts₀,segs₀,pts',segs',Qch,hpts_sub,hsegs_sub,hGP',hQch0,hQch_last,hQch_segs,hQch_inj,hQch_disj,hQch_fresh,_,hV2_chain,hpts₀_mem,hsegs₀_mem,_,hcol_disj_LL,hcol_disj_RR,hcol_disj_LR,hAL_ne_BL,hAR_ne_BR,d_sep,_,hd_vv,hd_vs,_,_,_,hord,_,_,_,_,_,_,_,_⟩
 set S:=C.S;set tL:=C.b₁;set u:=C.b_mid;set bb:=C.b_buf;set sb:=S.b;set sa:=_a hw_pos S.a;set ab:=_a hw_pos C.a_buf;set am:=_a hw_pos C.a_mid;set tR:=_a hw_pos C.a₁;let P:Fin w→ℝ→ℂ × ℝ:=fun j t=>_r (M j) (u j) (h j) ρ (V j) t;set h6:Fin w→ℝ:=fun j=>u j+(kL j:ℝ)*h j;set h8:Fin w→ℝ:=fun j=>u j+(kR j:ℝ)*h j;set AL:Fin w→ℂ:=fun j=>_c (Γ j (tL j));set BL:Fin w→ℂ:=fun j=>_c (Γ j (h6 j));set AR:Fin w→ℂ:=fun j=>_c (Γ j (h8 j));set BR:Fin w→ℂ:=fun j=>_c (Γ j (tR j));change ∀ j,4≤kL j∧bb j+3*h j<h6 j∧h6 j ≤ sb j at hkL_bounds;change ∀ j,sa j<h8 j∧h8 j<ab j-3*h j∧kL j+4≤kR j∧kR j+3≤M j+1 at hkR_bounds;change ∀ j,Qch j 0=BL j at hQch0;change ∀ j,Qch j (Fin.last (n_int j+2))=AR j at hQch_last;change ∀ j,AL j∈pts₀∧BL j∈pts₀∧AR j∈pts₀∧BR j∈pts₀ at hpts₀_mem;change ∀ j,(AL j,BL j)∈segs₀∧(AR j,BR j)∈segs₀ at hsegs₀_mem;change ∀ i j,i≠j → Disjoint (_i (AL i) (BL i)) (_i (AL j) (BL j)) at hcol_disj_LL;change ∀ i j,i≠j → Disjoint (_i (AR i) (BR i)) (_i (AR j) (BR j)) at hcol_disj_RR;change ∀ i j,Disjoint (_i (AL i) (BL i)) (_i (AR j) (BR j)) at hcol_disj_LR;change ∀ j,AL j≠BL j at hAL_ne_BL;change ∀ j,AR j≠BR j at hAR_ne_BR
 change ∀ j,(∀ t∈Icc (tL j) (h6 j - ρ),_c (Q j t)∈_i (AL j) (BL j) ∧∃ c:ℝ,0<c∧deriv (fun r=>_c (Q j r)) t=c•(BL j-AL j)) ∧InjOn (fun r=>_c (Q j r)) (Icc (tL j) (h6 j - ρ)) at a2;change ∀ j,(∀ t∈Icc (h8 j+ρ) (tR j),_c (Q j t)∈_i (AR j) (BR j) ∧∃ c:ℝ,0<c∧deriv (fun r=>_c (Q j r)) t=c•(BR j-AR j)) ∧InjOn (fun r=>_c (Q j r)) (Icc (h8 j+ρ) (tR j)) at a0;let V2:(j:Fin w) → Fin (M j+2)→ℂ:=fun j k=>_c (V j k);have f1:∀ j t,_c (P j t)=_r (M j) (u j) (h j) ρ (V2 j) t:=fun j t =>
  _ba _c.toLinearMap (M j) (u j) (h j) ρ (V j) t
 have a1:∀ j,∀ t∈Icc (bb j) (ab j),
   _c (Q j t)=_r (M j) (u j) (h j) ρ (V2 j) t:=fun j t ht=>by
  rw[hQ_eq_P j t ht];exact f1 j t
 have b4:∀ j,∀ t∈Ioo (bb j) (ab j),
   deriv (fun r=>_c (Q j r)) t=deriv (_r (M j) (u j) (h j) ρ (V2 j)) t:=fun j t ht=>by
  have l0:(fun r=>_c (Q j r)) =ᶠ[nhds t] _r (M j) (u j) (h j) ρ (V2 j):=by
   filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs;exact a1 j s ⟨hs.1.le,hs.2.le⟩
  exact l0.deriv_eq
 have l:∀ a b:ℂ,a∈_i a b:=fun a b=>⟨0,⟨le_rfl,zero_le_one⟩,by simp⟩;have h5:∀ a b:ℂ,b∈_i a b:=fun a b=>⟨1,⟨zero_le_one,le_rfl⟩,by simp⟩;have b6:∀ j,∀ t∈Icc (tL j) (tR j),(∃ i:Fin (n_int j+3),t∈Ioo (u j+((kL j+i.val:ℕ):ℝ)*h j - ρ) (u j+((kL j+i.val:ℕ):ℝ)*h j+ρ)) ∨(t∈Icc (tL j) (h6 j - ρ)) ∨(t∈Icc (h8 j+ρ) (tR j)) ∨
   (∃ m:Fin (n_int j+2),t∈Icc (u j+((kL j+m.val:ℕ):ℝ)*h j+ρ) (u j+((kL j+m.val+1:ℕ):ℝ)*h j - ρ)):=by
  intro j t ht;by_cases hL : t≤h6 j - ρ
  ·exact Or.inr (Or.inl ⟨ht.1,hL⟩)
  ·by_cases hR : h8 j+ρ≤t
   ·exact Or.inr (Or.inr (Or.inl ⟨hR,ht.2⟩))
   ·push Not at hL hR
    by_cases hc : ∃ i:Fin (n_int j+3),t∈Ioo (u j+((kL j+i.val:ℕ):ℝ)*h j - ρ) (u j+((kL j+i.val:ℕ):ℝ)*h j+ρ)
    ·exact Or.inl hc
    ·simp only[Set.mem_Ioo] at hc;push Not at hc
     have l6:h6 j+ρ≤t:=by
      have h1:=hc 0;have h0:u j+((kL j+(0:Fin (n_int j+3)).val:ℕ):ℝ)*h j=h6 j:=(by simp[h6]);rw[h0] at h1;exact h1 hL
     have i6:t≤h8 j - ρ:=by
      have h1:=hc (Fin.last (n_int j+2));have hl:u j+((kL j+(Fin.last (n_int j+2)).val:ℕ):ℝ)*h j=h8 j:=(by simp[h8,hn_int_eq j]);rw[hl] at h1;by_contra d8;push Not at d8
      exact absurd (h1 d8) (not_le.mpr hR)
     set a3:ℕ:=Nat.floor ((t-h6 j)/h j);have i0:0≤(t-h6 j)/h j:=div_nonneg (by linarith[hρ_pos]) (hh_pos j).le;have g2:(a3:ℝ)*h j≤t-h6 j:=(le_div_iff₀ (hh_pos j)).mp (Nat.floor_le i0);have c7:t-h6 j<((a3:ℝ)+1)*h j:=(div_lt_iff₀ (hh_pos j)).mp (Nat.lt_floor_add_one _);have d2:a3<n_int j+2:=by
      have h1:(a3:ℝ)*h j<((n_int j+2:ℕ):ℝ)*h j:=by
       have e7:h8 j-h6 j=((n_int j+2:ℕ):ℝ)*h j:=by
        dsimp[h6,h8];have:=hn_int_eq j
        have a6:(kR j:ℝ)=(kL j:ℝ)+((n_int j+2:ℕ):ℝ):=(by exact_mod_cast this.symm);rw[a6];ring
       linarith[hρ_pos]
      exact_mod_cast lt_of_mul_lt_mul_right h1 (hh_pos j).le
     let m:Fin (n_int j+2):=⟨a3,d2⟩;have g5:u j+((kL j+m.val:ℕ):ℝ)*h j+ρ≤t:=by
      have h1:=hc m.castSucc;have c8:u j+((kL j+m.castSucc.val:ℕ):ℝ)*h j=h6 j+(a3:ℝ)*h j:=by dsimp[m,h6];push_cast;ring
      have e4:u j+((kL j+m.val:ℕ):ℝ)*h j=h6 j+(a3:ℝ)*h j:=c8;rw[c8] at h1;rw[e4];exact h1 (by linarith[g2,hρ_pos])
     have g9:t≤u j+((kL j+m.val+1:ℕ):ℝ)*h j - ρ:=by
      have h1:=hc m.succ;have c8:u j+((kL j+m.succ.val:ℕ):ℝ)*h j=h6 j+((a3:ℝ)+1)*h j:=by dsimp[m,h6];push_cast;ring
      have e4:u j+((kL j+m.val+1:ℕ):ℝ)*h j=h6 j+((a3:ℝ)+1)*h j:=c8;rw[c8] at h1;rw[e4];by_contra d8;push Not at d8
      have hle':=h1 d8;linarith[c7,hρ_pos]
     exact Or.inr (Or.inr (Or.inr ⟨m,g5,g9⟩))
 have a8:∀ j (m:Fin (n_int j+2)),
   let j1:=u j+((kL j+m.val:ℕ):ℝ)*h j+ρ;let i7:=u j+((kL j+m.val+1:ℕ):ℝ)*h j - ρ;(∀ t∈Icc j1 i7,
    _c (Q j t)∈_i (Qch j m.castSucc) (Qch j m.succ) ∧
    deriv (fun r=>_c (Q j r)) t=(h j)⁻¹•(Qch j m.succ-Qch j m.castSucc)) ∧
   InjOn (fun r=>_c (Q j r)) (Icc j1 i7):=by
  intro j m;let k₀:Fin (M j+1):=⟨kL j+m.val,by have:=hn_int_eq j;have:=(hkR_bounds j).2.2.2;have:=m.isLt;omega⟩
  have f7:V2 j k₀.castSucc=Qch j m.castSucc:=by have h1:=hV2_chain j m.castSucc;simpa[V2,k₀] using h1
  have f9:V2 j k₀.succ=Qch j m.succ:=by
   have h1:=hV2_chain j m.succ;have i9:k₀.succ=⟨kL j+m.succ.val,by have:=hn_int_eq j;have:=(hkR_bounds j).2.2.2;have:=m.isLt;omega⟩:=by
    apply Fin.ext;dsimp[k₀];omega
   simpa[V2,i9] using h1
  have a9:Icc (u j+((kL j+m.val:ℕ):ℝ)*h j+ρ)
    (u j+((kL j+m.val+1:ℕ):ℝ)*h j - ρ)⊆Ioo (bb j) (ab j):=fun t ht=>by
   have h1:h6 j≤u j+((kL j+m.val:ℕ):ℝ)*h j:=by dsimp[h6];push_cast;nlinarith[(Nat.cast_nonneg m.val:(0:ℝ)≤_),hh_pos j]
   have h2:u j+((kL j+m.val+1:ℕ):ℝ)*h j≤h8 j:=by
    dsimp[h8];have:=hn_int_eq j;have:=m.isLt
    have l9:((kL j+m.val+1:ℕ):ℝ)≤(kR j:ℝ):=(by exact_mod_cast (show kL j+m.val+1≤kR j by omega));nlinarith[hh_pos j]
   exact⟨by
    linarith[(hkL_bounds j).2.1,h1,ht.1,hρ_pos,hh_pos j],
    by linarith[(hkR_bounds j).2.1,h2,ht.2,hρ_pos,hh_pos j]⟩
  constructor
  ·intro t ht
   have c0:=a9 ht;rw[a1 j t ⟨c0.1.le,c0.2.le⟩,b4 j t c0];have b1:=_bg (t₀:=u j) (hh_pos j) hρ_pos (by linarith[hρ_le_h4 j]) (V2 j) k₀ (t:=t) (by dsimp[k₀];linarith[ht.1,hρ_pos]) (by dsimp[k₀];linarith[ht.2,hρ_pos]) (Or.inr (by dsimp[k₀];exact ht.1)) (Or.inr (by dsimp[k₀];exact ht.2))
   have a5:=(_U (t₀:=u j) (hh_pos j) hρ_pos (by linarith[hρ_le_h4 j]) (V2 j) k₀ (t:=t) (Or.inr (by dsimp[k₀];exact ht.1)) (Or.inr (by dsimp[k₀];exact ht.2))).2
   dsimp only at a5;rw[f7,f9] at b1 a5;exact⟨b1,a5⟩
  ·intro x hx y hy hxy
   have i8:=a9 hx;have j2:=a9 hy;dsimp only at hxy;rw[a1 j x ⟨i8.1.le,i8.2.le⟩,a1 j y ⟨j2.1.le,j2.2.le⟩] at hxy;have j6:=(_U (t₀:=u j) (hh_pos j) hρ_pos (by linarith[hρ_le_h4 j]) (V2 j) k₀ (t:=x) (Or.inr (by dsimp[k₀];exact hx.1)) (Or.inr (by dsimp[k₀];exact hx.2))).1
   have j8:=(_U (t₀:=u j) (hh_pos j) hρ_pos (by linarith[hρ_le_h4 j]) (V2 j) k₀ (t:=y) (Or.inr (by dsimp[k₀];exact hy.1)) (Or.inr (by dsimp[k₀];exact hy.2))).1
   dsimp only at j6 j8;rw[j6,j8,f7,f9] at hxy;have j4:(x-y)•((h j)⁻¹•(Qch j m.succ-Qch j m.castSucc))=0:=by
    have h1:(x-(u j+(k₀.val:ℝ)*h j))•((h j)⁻¹•(Qch j m.succ-Qch j m.castSucc)) =
      (y-(u j+(k₀.val:ℝ)*h j))•((h j)⁻¹•(Qch j m.succ-Qch j m.castSucc)):=by
     exact add_left_cancel hxy
    rw[← sub_eq_zero,← sub_smul] at h1;simpa[sub_sub_sub_cancel_right] using h1
   have g3:(h j)⁻¹•(Qch j m.succ-Qch j m.castSucc)≠0:=by
    intro h0;have h1:=smul_eq_zero.mp h0;rcases h1 with hinv | e7
    ·exact (inv_pos.mpr (hh_pos j)).ne' hinv
    ·exact (hGP'.hsegs _ (hQch_segs j m)).1 (sub_eq_zero.mp e7).symm
   rcases smul_eq_zero.mp j4 with hxy0 | h0
   ·linarith
   ·exact absurd h0 g3
 have o:∀ j t,t∈Icc (tL j) (tR j) →(¬ ∃ i:Fin (n_int j+3),t∈Ioo (u j+((kL j+i.val:ℕ):ℝ)*h j - ρ) (u j+((kL j+i.val:ℕ):ℝ)*h j+ρ)) →
   ∃ e∈segs',_c (Q j t)∈_i e.1 e.2 ∧(∃ c:ℝ,0<c∧deriv (fun r=>_c (Q j r)) t=c•(e.2-e.1)) ∧
    (e=(AL j,BL j)∧t∈Icc (tL j) (h6 j - ρ) ∨e=(AR j,BR j)∧t∈Icc (h8 j+ρ) (tR j) ∨
     ∃ m:Fin (n_int j+2),e=(Qch j m.castSucc,Qch j m.succ) ∧
      t∈Icc (u j+((kL j+m.val:ℕ):ℝ)*h j+ρ) (u j+((kL j+m.val+1:ℕ):ℝ)*h j - ρ)):=by
  intro j t ht l4;rcases b6 j t ht with hc | hL | hR | ⟨m,hm⟩
  ·exact absurd hc l4
  ·obtain⟨b1,a5⟩:=(a2 j).1 t hL
   exact⟨(AL j,BL j),hsegs_sub (hsegs₀_mem j).1,b1,a5,Or.inl ⟨rfl,hL⟩⟩
  ·obtain⟨b1,a5⟩:=(a0 j).1 t hR
   exact⟨(AR j,BR j),hsegs_sub (hsegs₀_mem j).2,b1,a5,Or.inr (Or.inl ⟨rfl,hR⟩)⟩
  ·obtain⟨b1,a5⟩:=(a8 j m).1 t hm
   exact⟨(Qch j m.castSucc,Qch j m.succ),hQch_segs j m,b1,⟨(h j)⁻¹,inv_pos.mpr (hh_pos j),a5⟩,Or.inr (Or.inr ⟨m,rfl,hm⟩)⟩
 have q:∀ j₁ t₁ j₂ t₂,t₁∈Icc (tL j₁) (tR j₁) → t₂∈Icc (tL j₂) (tR j₂) →(∃ i₁:Fin (n_int j₁+3),t₁∈Ioo (u j₁+((kL j₁+i₁.val:ℕ):ℝ)*h j₁ - ρ) (u j₁+((kL j₁+i₁.val:ℕ):ℝ)*h j₁+ρ)) →
   _c (Q j₁ t₁)=_c (Q j₂ t₂)→(j₁,t₁)=(j₂,t₂):=by
  intro j₁ t₁ j₂ t₂ ht₁ ht₂ ⟨i₁,hi₁⟩ h9;have c2:Qch j₁ i₁∈pts':=by
   by_cases h0 : i₁=0
   ·subst h0;rw[hQch0 j₁];exact hpts_sub (hpts₀_mem j₁).2.1
   ·by_cases h3 : i₁=Fin.last (n_int j₁+2)
    ·subst h3;rw[hQch_last j₁];exact hpts_sub (hpts₀_mem j₁).2.2.1
    ·have d5:i₁.val<n_int j₁+2:=by have:=i₁.isLt;have:i₁.val≠n_int j₁+2:=fun h=>h3 (Fin.ext h);omega
     exact (hGP'.hsegs _ (hQch_segs j₁ ⟨i₁.val,d5⟩)).2.1
  have k2:‖_c (Q j₁ t₁)-Qch j₁ i₁‖<d_sep/4 :=(v j₁ i₁).1 t₁ ⟨hi₁.1.le,hi₁.2.le⟩;by_cases c9 : ∃ i₂:Fin (n_int j₂+3),t₂∈Ioo (u j₂+((kL j₂+i₂.val:ℕ):ℝ)*h j₂ - ρ) (u j₂+((kL j₂+i₂.val:ℕ):ℝ)*h j₂+ρ)
  ·obtain⟨i₂,f3⟩:=c9
   have k1:‖_c (Q j₂ t₂)-Qch j₂ i₂‖<d_sep/4 :=(v j₂ i₂).1 t₂ ⟨f3.1.le,f3.2.le⟩;have e0:Qch j₂ i₂∈pts':=by
    by_cases h0 : i₂=0
    ·subst h0;rw[hQch0 j₂];exact hpts_sub (hpts₀_mem j₂).2.1
    ·by_cases h3 : i₂=Fin.last (n_int j₂+2)
     ·subst h3;rw[hQch_last j₂];exact hpts_sub (hpts₀_mem j₂).2.2.1
     ·have d5:i₂.val<n_int j₂+2:=by have:=i₂.isLt;have:i₂.val≠n_int j₂+2:=fun h=>h3 (Fin.ext h);omega
      exact (hGP'.hsegs _ (hQch_segs j₂ ⟨i₂.val,d5⟩)).2.1
   have e2:Qch j₁ i₁=Qch j₂ i₂:=by
    by_contra h7
    have l8:d_sep≤‖Qch j₁ i₁ - Qch j₂ i₂‖:=hd_vv _ c2 _ e0 h7;have l7:‖Qch j₁ i₁ - Qch j₂ i₂‖≤‖_c (Q j₁ t₁)-Qch j₁ i₁‖+‖_c (Q j₂ t₂)-Qch j₂ i₂‖:=by
     calc ‖Qch j₁ i₁ - Qch j₂ i₂‖
           = ‖-(_c (Q j₁ t₁)-Qch j₁ i₁)+(_c (Q j₂ t₂)-Qch j₂ i₂)‖:=by rw[h9];abel_nf
      _ ≤ ‖-(_c (Q j₁ t₁)-Qch j₁ i₁)‖+‖_c (Q j₂ t₂)-Qch j₂ i₂‖:=norm_add_le _ _
      _ = _:=by rw[norm_neg]
    linarith
   have i3:j₁=j₂:=by by_contra h7;exact hQch_disj j₁ j₂ h7 i₁ i₂ e2
   subst i3;have i1:i₁=i₂:=hQch_inj j₁ e2;subst i1;have f8:(if i₁.val=0 then tL j₁ else u j₁+((kL j₁+i₁.val:ℕ):ℝ)*h j₁ - h j₁+ρ) ≤
     u j₁+((kL j₁+i₁.val:ℕ):ℝ)*h j₁ - ρ:=by
    split_ifs with h0
    ·simp[h0,show u j₁+(kL j₁:ℝ)*h j₁=h6 j₁ from rfl]
     linarith[(hord j₁).1,(hord j₁).2.1,(hkL_bounds j₁).2.1,hρ_le_h4 j₁,hh_pos j₁]
    ·linarith[hρ_le_h4 j₁,hh_pos j₁]
   have g1:u j₁+((kL j₁+i₁.val:ℕ):ℝ)*h j₁+ρ ≤
     (if i₁.val=n_int j₁+2 then tR j₁ else u j₁+((kL j₁+i₁.val:ℕ):ℝ)*h j₁+h j₁ - ρ):=by
    split_ifs with h3
    ·have c8:u j₁+((kL j₁+i₁.val:ℕ):ℝ)*h j₁=h8 j₁:=by
      dsimp[h8];have:=hn_int_eq j₁;simp[show kL j₁+i₁.val=kR j₁ by omega]
     rw[c8];linarith[(hkR_bounds j₁).2.1,(hord j₁).2.2.2.2.2.1,(hord j₁).2.2.2.2.2.2,hρ_le_h4 j₁,hh_pos j₁]
    ·linarith[hρ_le_h4 j₁,hh_pos j₁]
   have g6:=(v j₁ i₁).2.2 ⟨le_trans f8 hi₁.1.le,le_trans hi₁.2.le g1⟩ ⟨le_trans f8 f3.1.le,le_trans f3.2.le g1⟩ h9;exact Prod.ext rfl g6
  ·obtain⟨e₂,c5,a4,-,d6⟩:=o j₂ t₂ ht₂ c9
   have e5:Qch j₁ i₁=e₂.1∨Qch j₁ i₁=e₂.2:=by
    by_contra b7;push Not at b7
    have g7:=hd_vs (Qch j₁ i₁) c2 e₂ c5 b7.1 b7.2 (_c (Q j₂ t₂)) a4;rw[← h9,norm_sub_rev] at g7;linarith
   set t_lo:=if i₁.val=0 then tL j₁ else u j₁+((kL j₁+i₁.val:ℕ):ℝ)*h j₁ - h j₁+ρ;set t_hi:=if i₁.val=n_int j₁+2 then tR j₁ else u j₁+((kL j₁+i₁.val:ℕ):ℝ)*h j₁+h j₁ - ρ;have d1:t₁∈Icc t_lo t_hi:=by
    constructor
    ·dsimp[t_lo];split_ifs with h0
     ·exact ht₁.1
     ·linarith[hi₁.1,hρ_le_h4 j₁,hh_pos j₁]
    ·dsimp[t_hi];split_ifs with h3
     ·exact ht₁.2
     ·linarith[hi₁.2,hρ_le_h4 j₁,hh_pos j₁]
   have d0:j₁=j₂∧t₂∈Icc t_lo t_hi:=by
    rcases d6 with ⟨rfl,ht₂L⟩ | ⟨rfl,ht₂R⟩ | ⟨m,rfl,ht₂m⟩
    ·
     have e1:Qch j₁ i₁≠AL j₂:=by
      intro hA;by_cases h0 : i₁=0
      ·subst h0;rw[hQch0 j₁] at hA
       by_cases hj : j₁=j₂
       ·subst hj;exact hAL_ne_BL j₁ hA.symm
       ·exact disjoint_left.mp (hcol_disj_LL j₁ j₂ hj) (h5 _ _) (hA▸l _ _)
      ·by_cases h3 : i₁=Fin.last (n_int j₁+2)
       ·subst h3;rw[hQch_last j₁] at hA
        exact disjoint_left.mp (hcol_disj_LR j₂ j₁) (hA▸l _ _) (l _ _)
       ·have hi':∃ k:Fin (n_int j₁+1),i₁=k.castSucc.succ:=by
         refine⟨⟨i₁.val-1,by have:=i₁.isLt;have:i₁.val≠0:=fun h=>h0 (Fin.ext h);have:i₁.val≠n_int j₁+2:=fun h=>h3 (Fin.ext h);omega⟩,?_⟩
         ext;dsimp;have:i₁.val≠0:=fun h=>h0 (Fin.ext h);omega
        obtain⟨k,rfl⟩:=hi';exact hQch_fresh j₁ k (hA▸(hpts₀_mem j₂).1)
     have k5:Qch j₁ i₁=BL j₂:=e5.resolve_left e1;have d7:Qch j₁ i₁=Qch j₂ 0:=k5.trans (hQch0 j₂).symm;have hj:j₁=j₂:=by by_contra h7;exact hQch_disj j₁ j₂ h7 i₁ 0 d7
     subst hj;have k0:i₁=0:=hQch_inj j₁ d7;refine⟨rfl,?_,?_⟩
     ·dsimp[t_lo];rw[if_pos (by rw[k0];rfl)];exact ht₂L.1
     ·dsimp[t_hi];split_ifs with h3
      ·exact ht₂.2
      ·have l5:u j₁+((kL j₁+i₁.val:ℕ):ℝ)*h j₁=h6 j₁:=by simp[k0,h6]
       linarith[ht₂L.2,hρ_le_h4 j₁,hh_pos j₁]
    ·
     have e8:Qch j₁ i₁≠BR j₂:=by
      intro hB;by_cases h0 : i₁=0
      ·subst h0;rw[hQch0 j₁] at hB
       exact disjoint_left.mp (hcol_disj_LR j₁ j₂) (h5 _ _) (hB▸h5 _ _)
      ·by_cases h3 : i₁=Fin.last (n_int j₁+2)
       ·subst h3;rw[hQch_last j₁] at hB
        by_cases hj : j₁=j₂
        ·subst hj;exact hAR_ne_BR j₁ hB
        ·exact disjoint_left.mp (hcol_disj_RR j₁ j₂ hj) (l _ _) (hB▸h5 _ _)
       ·have hi':∃ k:Fin (n_int j₁+1),i₁=k.castSucc.succ:=by
         refine⟨⟨i₁.val-1,by have:=i₁.isLt;have:i₁.val≠0:=fun h=>h0 (Fin.ext h);have:i₁.val≠n_int j₁+2:=fun h=>h3 (Fin.ext h);omega⟩,?_⟩
         ext;dsimp;have:i₁.val≠0:=fun h=>h0 (Fin.ext h);omega
        obtain⟨k,rfl⟩:=hi';exact hQch_fresh j₁ k (hB▸(hpts₀_mem j₂).2.2.2)
     have k6:Qch j₁ i₁=AR j₂:=e5.resolve_right e8;have e6:Qch j₁ i₁=Qch j₂ (Fin.last (n_int j₂+2)):=k6.trans (hQch_last j₂).symm;have hj:j₁=j₂:=by by_contra h7;exact hQch_disj j₁ j₂ h7 i₁ (Fin.last (n_int j₂+2)) e6
     subst hj;have j3:i₁=Fin.last (n_int j₁+2):=hQch_inj j₁ e6;refine⟨rfl,?_,?_⟩
     ·dsimp[t_lo];split_ifs with h0
      ·exact ht₂.1
      ·have l5:u j₁+((kL j₁+i₁.val:ℕ):ℝ)*h j₁=h8 j₁:=by
        dsimp[h8];rw[j3];simp[hn_int_eq j₁]
       linarith[ht₂R.1,hρ_le_h4 j₁,hh_pos j₁]
     ·dsimp[t_hi];rw[if_pos (by rw[j3];rfl)];exact ht₂R.2
    ·
     rcases e5 with h1 | h2
     ·have hj:j₁=j₂:=by by_contra h7;exact hQch_disj j₁ j₂ h7 i₁ m.castSucc h1
      subst hj;have hi:i₁=m.castSucc:=hQch_inj j₁ h1;have c7:i₁.val≠n_int j₁+2:=by rw[hi];dsimp;have:=m.isLt;omega
      refine⟨rfl,?_,?_⟩
      ·dsimp[t_lo];split_ifs with h0
       ·exact ht₂.1
       ·rw[hi];dsimp;linarith[ht₂m.1,hρ_le_h4 j₁,hh_pos j₁]
      ·dsimp[t_hi];rw[if_neg c7,hi];dsimp
       have a6:((kL j₁+m.val+1:ℕ):ℝ)=((kL j₁+m.val:ℕ):ℝ)+1:=by push_cast;ring
       have h2':=ht₂m.2;rw[a6] at h2';linarith
     ·have hj:j₁=j₂:=by by_contra h7;exact hQch_disj j₁ j₂ h7 i₁ m.succ h2
      subst hj;have hi:i₁=m.succ:=hQch_inj j₁ h2;have i5:i₁.val≠0:=by rw[hi];exact Nat.succ_ne_zero m.val
      refine⟨rfl,?_,?_⟩
      ·dsimp[t_lo];rw[if_neg i5,hi];dsimp
       have a6:((kL j₁+(m.val+1):ℕ):ℝ)=((kL j₁+m.val:ℕ):ℝ)+1:=by push_cast;ring
       rw[a6];linarith[ht₂m.1]
      ·dsimp[t_hi];split_ifs with h3
       ·exact ht₂.2
       ·rw[hi];dsimp
        have a6:((kL j₁+(m.val+1):ℕ):ℝ)=((kL j₁+m.val+1:ℕ):ℝ):=by push_cast;ring
        rw[a6];linarith[ht₂m.2,hρ_le_h4 j₁,hh_pos j₁]
   rcases d0 with ⟨rfl,ht₂_span⟩
   exact Prod.ext rfl ((v j₁ i₁).2.2 d1 ht₂_span h9)
 have h4:∀ j₁ t₁ j₂ t₂ e,t₁∈Icc (tL j₁) (tR j₁) → t₂∈Icc (tL j₂) (tR j₂) →(e=(AL j₁,BL j₁)∧t₁∈Icc (tL j₁) (h6 j₁ - ρ) ∨e=(AR j₁,BR j₁)∧t₁∈Icc (h8 j₁+ρ) (tR j₁) ∨∃ m₁:Fin (n_int j₁+2),e=(Qch j₁ m₁.castSucc,Qch j₁ m₁.succ) ∧t₁∈Icc (u j₁+((kL j₁+m₁.val:ℕ):ℝ)*h j₁+ρ) (u j₁+((kL j₁+m₁.val+1:ℕ):ℝ)*h j₁ - ρ)) →(e=(AL j₂,BL j₂)∧t₂∈Icc (tL j₂) (h6 j₂ - ρ) ∨e=(AR j₂,BR j₂)∧t₂∈Icc (h8 j₂+ρ) (tR j₂) ∨∃ m₂:Fin (n_int j₂+2),e=(Qch j₂ m₂.castSucc,Qch j₂ m₂.succ) ∧t₂∈Icc (u j₂+((kL j₂+m₂.val:ℕ):ℝ)*h j₂+ρ) (u j₂+((kL j₂+m₂.val+1:ℕ):ℝ)*h j₂ - ρ)) →
   _c (Q j₁ t₁)=_c (Q j₂ t₂)→(j₁,t₁)=(j₂,t₂):=by
  intro j₁ t₁ j₂ t₂ e _ _ k8 c9 h9;have b2:∀ j j' (m':Fin (n_int j'+2)),(AL j,BL j)≠(Qch j' m'.castSucc,Qch j' m'.succ):=by
   intro j j' m' h;have h2:BL j=Qch j' m'.succ:=congrArg Prod.snd h;have h0:Qch j 0=Qch j' m'.succ:=(hQch0 j).trans h2;by_cases hj : j=j'
   ·subst hj;exact (Fin.succ_ne_zero m').symm (hQch_inj j h0)
   ·exact hQch_disj j j' hj 0 m'.succ h0
  have b5:∀ j j' (m':Fin (n_int j'+2)),(AR j,BR j)≠(Qch j' m'.castSucc,Qch j' m'.succ):=by
   intro j j' m' h;have h1:AR j=Qch j' m'.castSucc:=congrArg Prod.fst h;have hl:Qch j (Fin.last (n_int j+2))=Qch j' m'.castSucc:=(hQch_last j).trans h1;by_cases hj : j=j'
   ·subst hj;have j9:=hQch_inj j hl;have:=congrArg Fin.val j9;dsimp at this;have:=m'.isLt;omega
   ·exact hQch_disj j j' hj (Fin.last (n_int j+2)) m'.castSucc hl
  rcases k8 with ⟨rfl,ht1L⟩ | ⟨rfl,ht1R⟩ | ⟨m₁,rfl,ht1m⟩
  ·rcases c9 with ⟨hE,ht2L⟩ | ⟨hE,_⟩ | ⟨m₂,hE,_⟩
   ·have hj:j₁=j₂:=by
     by_contra h7
     have hA:AL j₁=AL j₂:=congrArg Prod.fst hE;exact disjoint_left.mp (hcol_disj_LL j₁ j₂ h7) (l _ _) (by rw[hA];exact l _ _)
    subst hj;exact Prod.ext rfl ((a2 j₁).2 ht1L ht2L h9)
   ·have hA:AL j₁=AR j₂:=congrArg Prod.fst hE
    exact (disjoint_left.mp (hcol_disj_LR j₁ j₂) (l _ _) (by rw[hA];exact l _ _)).elim
   ·exact (b2 j₁ j₂ m₂ hE).elim
  ·rcases c9 with ⟨hE,_⟩ | ⟨hE,ht2R⟩ | ⟨m₂,hE,_⟩
   ·have hA:AR j₁=AL j₂:=congrArg Prod.fst hE
    exact (disjoint_left.mp (hcol_disj_LR j₂ j₁) (l _ _) (by rw[← hA];exact l _ _)).elim
   ·have hj:j₁=j₂:=by
     by_contra h7
     have hA:AR j₁=AR j₂:=congrArg Prod.fst hE;exact disjoint_left.mp (hcol_disj_RR j₁ j₂ h7) (l _ _) (by rw[hA];exact l _ _)
    subst hj;exact Prod.ext rfl ((a0 j₁).2 ht1R ht2R h9)
   ·exact (b5 j₁ j₂ m₂ hE).elim
  ·rcases c9 with ⟨hE,_⟩ | ⟨hE,_⟩ | ⟨m₂,hE,ht2m⟩
   ·exact (b2 j₂ j₁ m₁ hE.symm).elim
   ·exact (b5 j₂ j₁ m₁ hE.symm).elim
   ·have h1:Qch j₁ m₁.castSucc=Qch j₂ m₂.castSucc:=congrArg Prod.fst hE
    have hj:j₁=j₂:=by by_contra h7;exact hQch_disj j₁ j₂ h7 m₁.castSucc m₂.castSucc h1
    subst hj;have hm:m₁=m₂:=Fin.ext (by have:=congrArg Fin.val (hQch_inj j₁ h1);dsimp at this;exact this)
    subst hm;exact Prod.ext rfl ((a8 j₁ m₁).2 ht1m ht2m h9)
 refine⟨Γ,Q,fun j=>⟨hΓ_cd j,hQ_cd j⟩,hΓ_eq,fun j t ht=>hQ_eq_L j t ht.2,fun j t ht=>hQ_eq_R j t ht.1,hQ_close,?_,?_,?_,?_,?_⟩
 ·
  intro j t ht;by_cases g0 : t∈Icc (u j) (am j)
  ·exact hQ_ang_mid j t g0
  ·have d9:Q j t=Γ j t:=by
    rcases lt_or_ge t (u j) with d5 | hge
    ·exact hQ_eq_L j t d5.le
    ·exact hQ_eq_R j t (by by_contra hlt';exact g0 ⟨hge,le_of_not_ge hlt'⟩)
   have k4:(Γ j t).2=_d (lift S.L t).2:=congrArg Prod.snd (hΓ_eq j t ⟨ht.1.le,ht.2.le⟩);rw[d9,k4];have h7:(lift S.L t).2≠0:=S.inAxis (exp t);have d4:exp t∉⋃ i:Fin w,exp '' Icc (C.a₁ i) (C.b₁ i) :=
    _af C j ht
   have a7:S.η / 2 < |Complex.arg (lift S.L t).2|:=C.hout_arg₁ (exp t) d4;rcases lt_or_gt_of_ne (show Complex.arg (lift S.L t).2≠0 by
     intro h0;rw[h0,abs_zero] at a7;linarith[S.hη_pos]) with f6 | f5
   ·rw[_y h7 f6]
    rw[abs_of_neg f6] at a7;exact⟨by linarith[neg_pi_lt_arg (lift S.L t).2,S.hη_lt,pi_pos],by linarith⟩
   ·rw[_D h7 f5]
    rw[abs_of_pos f5] at a7;exact⟨a7,by linarith[arg_le_pi (lift S.L t).2,S.hη_lt,pi_pos]⟩
 ·
  intro j t ht;by_cases hc : ∃ i:Fin (n_int j+3),t∈Ioo (u j+((kL j+i.val:ℕ):ℝ)*h j - ρ) (u j+((kL j+i.val:ℕ):ℝ)*h j+ρ)
  ·obtain⟨i,hi⟩:=hc
   have k3:(if i.val=0 then tL j else u j+((kL j+i.val:ℕ):ℝ)*h j-h j+ρ)≤t:=by
    split_ifs with h0
    ·exact ht.1
    ·linarith[hi.1,hρ_le_h4 j,hh_pos j]
   have k7:t≤(if i.val=n_int j+2 then tR j else u j+((kL j+i.val:ℕ):ℝ)*h j+h j - ρ):=by
    split_ifs with h3
    ·exact ht.2
    ·linarith[hi.2,hρ_le_h4 j,hh_pos j]
   exact (v j i).2.1 t ⟨k3,k7⟩
  ·obtain⟨e,he,-,⟨c,f0,a5⟩,-⟩:=o j t ht hc
   rw[a5];intro h0;rcases smul_eq_zero.mp h0 with h1 | h2
   ·exact f0.ne' h1
   ·exact (hGP'.hsegs e he).1 (sub_eq_zero.mp h2).symm
 ·
  intro j₁ t₁ j₂ t₂ ht₁ ht₂ h7 h9;have c1:¬ ∃ i:Fin (n_int j₁+3),t₁∈Ioo (u j₁+((kL j₁+i.val:ℕ):ℝ)*h j₁ - ρ) (u j₁+((kL j₁+i.val:ℕ):ℝ)*h j₁+ρ) :=fun hc=>h7 (q j₁ t₁ j₂ t₂ ht₁ ht₂ hc h9);have c3:¬ ∃ i:Fin (n_int j₂+3),t₂∈Ioo (u j₂+((kL j₂+i.val:ℕ):ℝ)*h j₂ - ρ) (u j₂+((kL j₂+i.val:ℕ):ℝ)*h j₂+ρ) :=fun hc=>h7 (q j₂ t₂ j₁ t₁ ht₂ ht₁ hc h9.symm).symm;obtain⟨e₁,d3,b0,⟨c₁,l3,g4⟩,b8⟩:=o j₁ t₁ ht₁ c1;obtain⟨e₂,c5,a4,⟨c₂,l1,g8⟩,b9⟩:=o j₂ t₂ ht₂ c3;have c4:e₁≠e₂:=by intro h0;subst h0;exact h7 (h4 j₁ t₁ j₂ t₂ e₁ ht₁ ht₂ b8 b9 h9)
  have b3:_t (e₁.2-e₁.1) (e₂.2-e₂.1)≠0:=by
   rcases hGP'.hinter_nonpar e₁ d3 e₂ c5 c4 with hdisj | b3
   ·exact (disjoint_left.mp hdisj b0 (h9▸a4)).elim
   ·exact b3
  rw[g4,g8];have hc:_t (c₁•(e₁.2-e₁.1)) (c₂•(e₂.2-e₂.1))=c₁*c₂*_t (e₁.2-e₁.1) (e₂.2-e₂.1):=by unfold _t;simp only[real_smul,mul_re,mul_im,ofReal_re,ofReal_im];ring
  rw[hc];exact mul_ne_zero (mul_ne_zero l3.ne' l1.ne') b3
 ·
  intro j₁ t₁ j₂ t₂ j₃ t₃ ht₁ ht₂ ht₃ e9 f2;by_contra b7;push Not at b7
  obtain⟨c6,e3,i2⟩:=b7;have k9:_c (Q j₂ t₂)=_c (Q j₃ t₃):=e9.symm.trans f2;have c1:¬ ∃ i:Fin (n_int j₁+3),t₁∈Ioo (u j₁+((kL j₁+i.val:ℕ):ℝ)*h j₁ - ρ) (u j₁+((kL j₁+i.val:ℕ):ℝ)*h j₁+ρ) :=fun hc=>c6 (q j₁ t₁ j₂ t₂ ht₁ ht₂ hc e9);have c3:¬ ∃ i:Fin (n_int j₂+3),t₂∈Ioo (u j₂+((kL j₂+i.val:ℕ):ℝ)*h j₂ - ρ) (u j₂+((kL j₂+i.val:ℕ):ℝ)*h j₂+ρ) :=fun hc=>c6 (q j₂ t₂ j₁ t₁ ht₂ ht₁ hc e9.symm).symm;have j5:¬ ∃ i:Fin (n_int j₃+3),t₃∈Ioo (u j₃+((kL j₃+i.val:ℕ):ℝ)*h j₃ - ρ) (u j₃+((kL j₃+i.val:ℕ):ℝ)*h j₃+ρ) :=fun hc=>e3 (q j₃ t₃ j₁ t₁ ht₃ ht₁ hc f2.symm).symm;obtain⟨e₁,d3,b0,-,b8⟩:=o j₁ t₁ ht₁ c1;obtain⟨e₂,c5,a4,-,b9⟩:=o j₂ t₂ ht₂ c3;obtain⟨e₃,l2,i4,-,f4⟩:=o j₃ t₃ ht₃ j5;have c4:e₁≠e₂:=fun h0=>c6 (h4 j₁ t₁ j₂ t₂ e₁ ht₁ ht₂ b8 (h0▸b9) e9);have j0:e₁≠e₃:=fun h0=>e3 (h4 j₁ t₁ j₃ t₃ e₁ ht₁ ht₃ b8 (h0▸f4) f2);have j7:e₂≠e₃:=fun h0=>i2 (h4 j₂ t₂ j₃ t₃ e₂ ht₂ ht₃ b9 (h0▸f4) k9);exact hGP'.hno_triple e₁ d3 e₂ c5 e₃ l2 c4 j0 j7 (_c (Q j₁ t₁)) ⟨b0,e9▸a4,f2▸i4⟩
 ·
  refine (((segs' ×ˢ segs').image (fun p=>_J p.1 p.2)).finite_toSet).subset ?_
  rintro y ⟨j₁,t₁,j₂,t₂,ht₁,ht₂,h7,rfl,h9⟩
  have c1:¬ ∃ i:Fin (n_int j₁+3),t₁∈Ioo (u j₁+((kL j₁+i.val:ℕ):ℝ)*h j₁ - ρ) (u j₁+((kL j₁+i.val:ℕ):ℝ)*h j₁+ρ) :=fun hc=>h7 (q j₁ t₁ j₂ t₂ ht₁ ht₂ hc h9.symm);have c3:¬ ∃ i:Fin (n_int j₂+3),t₂∈Ioo (u j₂+((kL j₂+i.val:ℕ):ℝ)*h j₂ - ρ) (u j₂+((kL j₂+i.val:ℕ):ℝ)*h j₂+ρ) :=fun hc=>h7 (q j₂ t₂ j₁ t₁ ht₂ ht₁ hc h9).symm;obtain⟨e₁,d3,b0,-,b8⟩:=o j₁ t₁ ht₁ c1;obtain⟨e₂,c5,a4,-,b9⟩:=o j₂ t₂ ht₂ c3;have c4:e₁≠e₂:=fun h0=>h7 (h4 j₁ t₁ j₂ t₂ e₁ ht₁ ht₂ b8 (h0▸b9) h9.symm);have b3:_t (e₁.2-e₁.1) (e₂.2-e₂.1)≠0:=by
   rcases hGP'.hinter_nonpar e₁ d3 e₂ c5 c4 with hdisj | b3
   ·exact (disjoint_left.mp hdisj b0 (h9.symm▸a4)).elim
   ·exact b3
  have hy:_c (Q j₁ t₁)=_J e₁ e₂ :=Set.mem_singleton_iff.mp (_ax b3 ⟨b0,h9.symm▸a4⟩);exact mem_coe.mpr (mem_image.mpr ⟨(e₁,e₂),mem_product.mpr ⟨d3,c5⟩,hy.symm⟩)
lemma _aa {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g:ℝ → E} {a b t:ℝ} (hab:a<b) (ht:t∈Icc a b) (hf:DifferentiableAt ℝ f t) (hg:DifferentiableAt ℝ g t)
  (heq:∀ r∈Icc a b,f r=g r):deriv f t=deriv g t:=by
 have e:=uniqueDiffOn_Icc hab t ht;rw[← hf.hasDerivAt.hasDerivWithinAt.derivWithin e,← hg.hasDerivAt.hasDerivWithinAt.derivWithin e];exact derivWithin_congr (fun r hr=>heq r hr) (heq t ht)
lemma _q (t:ℝ) (m:ℤ) :
  exp (t+(m:ℝ)*(2*π))=exp t :=
 exp_eq_exp.mpr ⟨m,by ring⟩
lemma _O {a b t₀:ℝ} (hz:exp t₀∈exp '' Ioo a b) :
  ∃ m:ℤ,t₀+(m:ℝ)*(2*π)∈Ioo a b:=by
 obtain⟨u,i,e⟩:=hz;obtain⟨k,hk⟩:=exp_eq_exp.mp e;refine⟨k,?_⟩
 have:t₀+(k:ℝ)*(2*π)=u:=by linarith
 rw[this];exact i
lemma _ao {a b:ℝ} (hlt:b-a<2*π) :
  InjOn exp (Icc a b):=by
 intro x e y i j;obtain⟨k,u⟩:=exp_eq_exp.mp j;have h1:(k:ℝ)*(2*π)<2*π:=by linarith[e.1,e.2,i.1,i.2]
 have h2:-(2*π)<(k:ℝ)*(2*π):=by linarith[e.1,e.2,i.1,i.2]
 have o:(k:ℝ)<1:=by nlinarith[pi_pos]
 have q:(-1:ℝ)<(k:ℝ):=by nlinarith[pi_pos]
 have s:k<1:=by exact_mod_cast o
 have r:-1<k:=by exact_mod_cast q
 have l:k=0:=by omega
 simp[l] at u;linarith
lemma _c3 {w:ℂ} {η θ:ℝ} (hw:‖w‖<1) (hη:0<η)
  (hθ:θ∈Ioo η (2*π - η)):η < |Complex.arg (_H w θ).2|:=by
 have r:0 < sqrt (1-‖w‖^2):=sqrt_pos.mpr (by nlinarith[norm_nonneg w]);have hz:(_H w θ).2≠0:=_bx hw θ;have l:_d (_H w θ).2=θ :=
  _br r ⟨by linarith[hθ.1],by linarith[hθ.2]⟩
 have e:Complex.arg (_H w θ).2≠0:=by
  intro h0;have i:‖(_H w θ).2‖=sqrt (1-‖w‖^2):=by simp only[_H,norm_mul,norm_real,norm_eq_abs,abs_of_pos r,mul_comm I,norm_exp_ofReal_mul_I,mul_one]
  have o:=norm_mul_exp_arg_mul_I (_H w θ).2;rw[h0,Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one,i] at o;dsimp only[_H] at o;have j:Complex.exp (I*(θ:ℂ))=1 :=mul_left_cancel₀ (ofReal_ne_zero.mpr r.ne') (by simpa using o.symm);obtain⟨k,hk⟩:=Complex.exp_eq_one_iff.mp j;have h2:θ=k*(2*π):=by
   have hc:(θ:ℂ)*I=((k*(2*π):ℝ):ℂ)*I:=by push_cast;linear_combination hk
   exact ofReal_injective (mul_right_cancel₀ I_ne_zero hc)
  have q:(0:ℝ)<(k:ℝ):=by nlinarith[hθ.1,pi_pos]
  have s:(k:ℝ)<1:=by nlinarith[hθ.2,pi_pos]
  have u:0<k:=by exact_mod_cast q
  have v:k<1:=by exact_mod_cast s
  omega
 rcases lt_or_gt_of_ne e with hneg | hpos
 ·rw[_y hz hneg] at l
  rw[abs_of_neg hneg];linarith[hθ.2]
 ·rw[_D hz hpos] at l
  rw[abs_of_pos hpos];linarith[hθ.1]
lemma _bw {K:Knot} {w:ℕ} (hw:2≤w) (S₀:_ad K w) :
  Nonempty (_A K w):=by
 classical
 have hw_pos:0<w:=by omega
 obtain⟨C⟩:=_cx hw S₀;set S:=C.S;have b8:∀ j,C.b₁ j<_a hw_pos C.a₁ j:=fun j=>by
  have h1:=C.hchain j;unfold _a;split_ifs with h8
  ·have h2:=C.hchain ⟨j.val+1,h8⟩
   have h3:=S.hordered j h8;linarith
  ·have h2:=C.hchain ⟨0,hw_pos⟩
   have h3:S.b j<S.a ⟨0,hw_pos⟩+2*π:=by
    have b7:j=⟨w-1,by omega⟩:=Fin.ext (by dsimp;have:=j.isLt;omega)
    rw[b7];exact S.hwrap hw_pos
   linarith
 have d9:∀ j,_a hw_pos C.a₁ j-C.b₁ j<2*π :=fun j=>_b7 C j;have f6:∀ j,InjOn exp (Icc (C.b₁ j) (_a hw_pos C.a₁ j)) :=fun j=>_ao (d9 j);obtain⟨ε_emb,a6,f7⟩:=_cq S.smooth;have c2:Continuous (fun t:ℝ=>‖(lift S.L t).1‖) :=(continuous_fst.comp S.smooth.2.1.continuous).norm;obtain⟨t_R,-,j0⟩:=isCompact_Icc.exists_isMaxOn (⟨0,by linarith[pi_pos],pi_pos.le⟩:(Icc (-π) π).Nonempty) c2.continuousOn;set R_max:ℝ:=‖(lift S.L t_R).1‖;have g9:0≤R_max:=norm_nonneg _;have d7:R_max<1:=by
  have b0:(lift S.L t_R).2≠0:=S.inAxis (exp t_R);have l5:‖(lift S.L t_R).1‖^2+‖(lift S.L t_R).2‖^2=1:=(S.L (exp t_R)).property;have h2:0<‖(lift S.L t_R).2‖^2:=sq_pos_of_pos (norm_pos_iff.mpr b0);dsimp only[R_max];nlinarith[norm_nonneg (lift S.L t_R).1]
 have d0:∀ t:ℝ,‖(lift S.L t).1‖≤R_max:=fun t=>by
  set s:=Complex.arg (exp t:ℂ);have hs:s∈Icc (-π) π:=⟨(neg_pi_lt_arg _).le,arg_le_pi _⟩;have v:exp t=exp s:=(exp_arg (exp t)).symm;have c8:lift S.L t=lift S.L s:=by simp[lift,v]
  rw[c8];exact j0 hs
 let a8:ℝ→ℂ × ℝ:=fun u=>((lift S.L u).1,_d (lift S.L u).2);have a9:∀ j,∀ t∈Icc (C.b₁ j) (_a hw_pos C.a₁ j),ContDiffAt ℝ ∞ a8 t:=fun j t l=>by
  have b0:(lift S.L t).2≠0:=S.inAxis (exp t);have b3:¬((lift S.L t).2.im=0∧0<(lift S.L t).2.re):=by
   rintro⟨e7,d1⟩
   have h0:Complex.arg (lift S.L t).2=0:=arg_eq_zero_iff.mpr ⟨d1.le,e7⟩;have f0:=C.hcomp_arg j t l;rw[h0,abs_zero] at f0;linarith[S.hη_pos]
  exact (contDiff_fst.comp S.smooth.2.1).contDiffAt.prodMk
   (ContDiffAt.comp (g:=_d) (f:=fun u=>(lift S.L u).2) t
    (_a8 b0 b3) (contDiff_snd.comp S.smooth.2.1).contDiffAt)
 have e1:∀ j,∃ M:ℝ,0≤M∧∀ t∈Icc (C.b₁ j) (_a hw_pos C.a₁ j),‖deriv a8 t‖≤M:=by
  intro j;have i5:ContinuousOn (fun t=>‖deriv a8 t‖) (Icc (C.b₁ j) (_a hw_pos C.a₁ j)):=fun t l =>
   (((a9 j t l).fderiv_right (m:=0) (by decide)).continuousAt.clm_apply continuousAt_const).norm.continuousWithinAt
  obtain⟨tm,-,l0⟩:=isCompact_Icc.exists_isMaxOn ⟨C.b₁ j,le_rfl,(b8 j).le⟩ i5;exact⟨‖deriv a8 tm‖,norm_nonneg _,fun t l=>l0 l⟩
 choose M_der hM_der_nn hM_der_le using e1;set C₁_max:ℝ:=Finset.univ.sup' ⟨⟨0,hw_pos⟩,mem_univ _⟩ M_der;have f4:0≤C₁_max:=le_trans (hM_der_nn ⟨0,hw_pos⟩) (Finset.le_sup' M_der (mem_univ _));have d3:∀ j,∀ t∈Icc (C.b₁ j) (_a hw_pos C.a₁ j),‖deriv a8 t‖≤C₁_max:=fun j t l =>
  le_trans (hM_der_le j t l) (Finset.le_sup' M_der (mem_univ j))
 obtain⟨δ_cyl,c5,e2,d4⟩:=_cm g9 d7 (show S.η / 2≤2*π - S.η / 2 by linarith[S.hη_lt,pi_pos]) f4 a6;obtain⟨Γ,Q,b4,hΓ_eq,g4,g1,hQ_close,d6,f5,d8,i7,f2⟩ :=
  _cc C c5
 let σ:ℝ→ℝ:=_w;have e6:ContDiff ℝ ∞ σ:=_K;let e:ℝ → Fin w→ℝ→ℂ × ℝ:=fun s j t=>(1 - σ s)•Γ j t+σ s•Q j t;have b6:∀ j,ContDiff ℝ ∞ (fun p:ℝ × ℝ=>e p.1 j p.2):=fun j =>
  (((contDiff_const.sub (e6.comp contDiff_fst)).smul ((b4 j).1.comp contDiff_snd)).add
   ((e6.comp contDiff_fst).smul ((b4 j).2.comp contDiff_snd)))
 have h6:∀ s j,∀ t∈Icc (C.b₁ j) (_a hw_pos C.a₁ j),
   ‖e s j t - Γ j t‖<δ_cyl∧‖deriv (e s j) t-deriv (Γ j) t‖<δ_cyl:=by
  intro s j t l;have f8:=_G s;have j6:=hQ_close j t l;have h1:e s j t - Γ j t=σ s•(Q j t - Γ j t):=by dsimp only[e];rw[sub_smul,one_smul,smul_sub];abel
  have hd:HasDerivAt (e s j) ((1 - σ s)•deriv (Γ j) t+σ s•deriv (Q j) t) t :=
   (((b4 j).1.differentiable (by decide) t).hasDerivAt.const_smul (1 - σ s)).add
    (((b4 j).2.differentiable (by decide) t).hasDerivAt.const_smul (σ s))
  have h2:deriv (e s j) t-deriv (Γ j) t=σ s•(deriv (Q j) t-deriv (Γ j) t):=by rw[hd.deriv,sub_smul,one_smul,smul_sub];abel
  constructor
  ·rw[h1,norm_smul,norm_eq_abs,abs_of_nonneg f8.1]
   exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) f8.2) j6.1
  ·rw[h2,norm_smul,norm_eq_abs,abs_of_nonneg f8.1]
   exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) f8.2) j6.2
 have a4:∀ s j,∀ t∈Icc (C.b₁ j) (_a hw_pos C.a₁ j),‖(e s j t).1‖<1:=by
  intro s j t l;have h1:‖(e s j t).1-(Γ j t).1‖<δ_cyl :=lt_of_le_of_lt (norm_fst_le (e s j t - Γ j t)) (h6 s j t l).1;have h2:‖(Γ j t).1‖≤R_max:=by rw[congrArg Prod.fst (hΓ_eq j t l)];exact d0 t
  have l4:‖(e s j t).1‖≤‖(e s j t).1-(Γ j t).1‖+‖(Γ j t).1‖:=by
   calc ‖(e s j t).1‖=‖((e s j t).1-(Γ j t).1)+(Γ j t).1‖:=by abel_nf
    _ ≤ _:=norm_add_le _ _
  linarith[e2,d7]
 have h5:∀ j,∀ t∈Icc (C.b₁ j) (_a hw_pos C.a₁ j),
   _H (Γ j t).1 (Γ j t).2=lift S.L t:=fun j t l=>by
  rw[hΓ_eq j t l];have b0:(lift S.L t).2≠0:=S.inAxis (exp t);have b3:¬((lift S.L t).2.im=0∧0<(lift S.L t).2.re):=by
   rintro⟨e7,d1⟩
   have h0:Complex.arg (lift S.L t).2=0:=arg_eq_zero_iff.mpr ⟨d1.le,e7⟩;have f0:=C.hcomp_arg j t l;rw[h0,abs_zero] at f0;linarith[S.hη_pos]
  exact _dn (z:=S.L (exp t)) b0 b3
 let H:ℝ → Knot:=fun s z =>
  if hz:∃ j:Fin w,z∈exp '' Icc (C.b₁ j) (_a hw_pos C.a₁ j) then
   let j:=hz.choose;let t:=hz.choose_spec.choose;⟨_H (e s j t).1 (e s j t).2,
    _e6 (a4 s j t hz.choose_spec.choose_spec.1) _⟩
  else S.L z
 have h4:∀ s j,∀ t∈Icc (C.b₁ j) (_a hw_pos C.a₁ j),
   (H s (exp t)).val=_H (e s j t).1 (e s j t).2:=by
  intro s j t l;have hz:∃ j':Fin w,exp t∈exp '' Icc (C.b₁ j') (_a hw_pos C.a₁ j') :=⟨j,t,l,rfl⟩;dsimp only[H];rw[dif_pos hz];set j':=hz.choose;set t':=hz.choose_spec.choose;have c6:t'∈Icc (C.b₁ j') (_a hw_pos C.a₁ j'):=hz.choose_spec.choose_spec.1;have c7:exp t'=exp t:=hz.choose_spec.choose_spec.2;have k3:j'=j:=by
   by_contra b0
   exact disjoint_left.mp (C.hcomp_disj j' j b0) ⟨t',c6,rfl⟩ ⟨t,l,c7.symm⟩
  subst k3;have l1:t'=t:=f6 j' c6 l c7;change _H (e s j' t').1 (e s j' t').2=_H (e s j' t).1 (e s j' t).2;rw[l1]
 have h7:∀ s j,∀ t∈Icc (C.a_mid j) (C.b_mid j),H s (exp t)=S.L (exp t):=by
  intro s j t l;by_cases h1 : t∈Ioo (C.a₁ j) (C.b₁ j)
  ·have b3:¬ ∃ j':Fin w,exp t∈exp '' Icc (C.b₁ j') (_a hw_pos C.a₁ j'):=by
    rw[← C.hcomp_cover];push Not;exact mem_iUnion.mpr ⟨j,t,h1,rfl⟩
   dsimp only[H];rw[dif_neg b3]
  ·by_cases h2 : C.b₁ j≤t
   ·apply Subtype.ext
    have htI':t∈Icc (C.b₁ j) (_a hw_pos C.a₁ j):=by
     refine⟨h2,le_trans l.2 ?_⟩
     have k7:=C.hchain j;unfold _a;split_ifs with h8
     ·have:=C.hchain ⟨j.val+1,h8⟩;have:=S.hordered j h8;linarith
     ·have:=C.hchain ⟨0,hw_pos⟩
      have b7:j=⟨w-1,by omega⟩:=Fin.ext (by dsimp;have:=j.isLt;omega)
      have hw':S.b j<S.a ⟨0,hw_pos⟩+2*π:=by rw[b7];exact S.hwrap hw_pos
      linarith
    rw[h4 s j t htI'];have hq:Q j t=Γ j t:=g4 j t ⟨h2,l.2⟩;have hm:e s j t=Γ j t:=by dsimp only[e];rw[hq,← add_smul,sub_add_cancel,one_smul]
    rw[hm,h5 j t htI'];rfl
   ·have g3:t≤C.a₁ j:=by
     by_contra e3;exact h1 ⟨lt_of_not_ge e3,lt_of_not_ge h2⟩
    let jp:Fin w:=if h0:0<j.val then ⟨j.val-1,by omega⟩ else ⟨w-1,by omega⟩;have g0:∃ u∈Icc (_a hw_pos C.a_mid jp) (_a hw_pos C.a₁ jp),exp u=exp t:=by
     by_cases h0 : 0<j.val
     ·have h8:jp.val+1<w:=by dsimp only[jp];rw[dif_pos h0];dsimp;have:=j.isLt;omega
      have j3:(⟨jp.val+1,h8⟩:Fin w)=j:=by ext;dsimp only[jp];rw[dif_pos h0];dsimp;omega
      refine⟨t,?_,rfl⟩
      unfold _a;rw[dif_pos h8,dif_pos h8,j3];exact⟨l.1,g3⟩
     ·have k1:j=⟨0,hw_pos⟩:=Fin.ext (by dsimp;omega)
      have h8:¬(jp.val+1<w):=by dsimp only[jp];rw[dif_neg h0];dsimp;omega
      refine⟨t+2*π,?_,by rw[Circle.exp_add,exp_two_pi,mul_one]⟩
      unfold _a;rw[dif_neg h8,dif_neg h8,← k1];exact⟨by linarith[l.1],by linarith[g3]⟩
    obtain⟨u,hu,f9⟩:=g0;have h9:u∈Icc (C.b₁ jp) (_a hw_pos C.a₁ jp):=by
     refine⟨le_trans ?_ hu.1,hu.2⟩
     have k7:=C.hchain jp;unfold _a;split_ifs with h8
     ·have:=C.hchain ⟨jp.val+1,h8⟩;have:=S.hordered jp h8;linarith
     ·have:=C.hchain ⟨0,hw_pos⟩
      have b7:jp=⟨w-1,by omega⟩:=Fin.ext (by dsimp;have:=jp.isLt;omega)
      have hw':S.b jp<S.a ⟨0,hw_pos⟩+2*π:=by rw[b7];exact S.hwrap hw_pos
      linarith
    apply Subtype.ext
    rw[← f9,h4 s jp u h9];have hq:Q jp u=Γ jp u:=g1 jp u hu;have hm:e s jp u=Γ jp u:=by dsimp only[e];rw[hq,← add_smul,sub_add_cancel,one_smul]
    rw[hm,h5 jp u h9];rfl
 have a3:∀ z:Circle,(∃ j:Fin w,z∈exp '' Ioo (C.a_mid j) (C.b_mid j)) ∨
   (∃ j:Fin w,z∈exp '' Ioo (C.b₁ j) (_a hw_pos C.a₁ j)):=by
  intro z;by_cases h1 : z∈⋃ j:Fin w,exp '' Ioo (C.a₁ j) (C.b₁ j)
  ·obtain⟨j,t,l,rfl⟩:=mem_iUnion.mp h1
   left;exact⟨j,t,⟨by linarith[(C.hchain j).2.2.1,l.1],by linarith[(C.hchain j).2.2.2.2.1,l.2]⟩,rfl⟩
  ·obtain⟨j,t,l,rfl⟩:=(C.hcomp_cover z).mp h1
   rcases eq_or_lt_of_le l.1 with rfl | e3
   ·left;exact⟨j,C.b₁ j,⟨by linarith[(C.hchain j).2.2.1,(C.hchain j).2.2.2.1],(C.hchain j).2.2.2.2.1⟩,rfl⟩
   ·rcases eq_or_lt_of_le l.2 with rfl | h8
    ·left;refine⟨_N hw_pos j,C.a₁ (_N hw_pos j),
      ⟨(C.hchain (_N hw_pos j)).2.2.1,
       by linarith[(C.hchain (_N hw_pos j)).2.2.2.1,(C.hchain (_N hw_pos j)).2.2.2.2.1]⟩,
      (_bq hw_pos C.a₁ j).symm⟩
    ·right;exact⟨j,t,⟨e3,h8⟩,rfl⟩
 have b5:ContDiff ℝ ∞ (fun p:ℝ × ℝ=>lift (H p.1) p.2):=by
  rw[contDiff_iff_contDiffAt];rintro⟨s₀,t₀⟩
  rcases a3 (exp t₀) with ⟨j,hz⟩ | ⟨j,hz⟩
  ·obtain⟨m,hm⟩:=_O hz
   refine (S.smooth.2.1.comp contDiff_snd).contDiffAt.congr_of_eventuallyEq ?_
   have a5:IsOpen {p:ℝ × ℝ | p.2+(m:ℝ)*(2*π)∈Ioo (C.a_mid j) (C.b_mid j)} :=isOpen_Ioo.preimage (continuous_snd.add continuous_const);filter_upwards [a5.mem_nhds hm] with p hp
   have v:=_q p.2 m;show (H p.1 (exp p.2)).val=(S.L (exp p.2)).val
   rw[← v,h7 p.1 j _ ⟨hp.1.le,hp.2.le⟩]
  ·obtain⟨m,hm⟩:=_O hz
   have e0:ContDiffAt ℝ ∞
     (fun p:ℝ × ℝ=>_H (e p.1 j (p.2+(m:ℝ)*(2*π))).1
      (e p.1 j (p.2+(m:ℝ)*(2*π))).2) (s₀,t₀) :=
    ContDiffAt.comp (g:=fun q:ℂ × ℝ=>_H q.1 q.2)
     (f:=fun p:ℝ × ℝ=>e p.1 j (p.2+(m:ℝ)*(2*π))) (s₀,t₀)
     (_ca (a4 s₀ j _ ⟨hm.1.le,hm.2.le⟩) _)
     ((b6 j).comp (contDiff_fst.prodMk (contDiff_snd.add contDiff_const))).contDiffAt
   refine e0.congr_of_eventuallyEq ?_
   have a5:IsOpen {p:ℝ × ℝ | p.2+(m:ℝ)*(2*π)∈Ioo (C.b₁ j) (_a hw_pos C.a₁ j)} :=isOpen_Ioo.preimage (continuous_snd.add continuous_const);filter_upwards [a5.mem_nhds hm] with p hp
   have v:=_q p.2 m;show (H p.1 (exp p.2)).val=_
   rw[← v,h4 p.1 j _ ⟨hp.1.le,hp.2.le⟩]
 have a7:∀ s z,H s z∈axisComplement:=by
  intro s z;by_cases hz : ∃ j:Fin w,z∈exp '' Icc (C.b₁ j) (_a hw_pos C.a₁ j)
  ·obtain⟨j,t,l,rfl⟩:=hz
   show (H s (exp t)).val.2≠0
   rw[h4 s j t l];exact _bx (a4 s j t l) _
  ·dsimp only[H];rw[dif_neg hz];exact S.inAxis z
 have c0:∀ s,IsSmoothKnot (H s):=by
  intro s;have g7:ContDiff ℝ ∞ (lift (H s)):=b5.comp (contDiff_const.prodMk contDiff_id);refine f7 (H s) g7 (fun t=>?_) (fun t=>?_)
  ·rcases a3 (exp t) with ⟨j,hz⟩ | ⟨j,hz⟩
   ·obtain⟨m,hm⟩:=_O hz
    have v:=_q t m;have c8:lift (H s) t=lift S.L t:=by
     show (H s (exp t)).val=(S.L (exp t)).val
     rw[← v,h7 s j _ ⟨hm.1.le,hm.2.le⟩]
    rw[c8,sub_self,norm_zero];exact a6
   ·obtain⟨m,hm⟩:=_O hz
    set u:=t+(m:ℝ)*(2*π);have v:exp u=exp t:=_q t m;have h9:u∈Icc (C.b₁ j) (_a hw_pos C.a₁ j):=⟨hm.1.le,hm.2.le⟩;have h1:lift (H s) t=_H (e s j u).1 (e s j u).2:=by show (H s (exp t)).val=_;rw[← v,h4 s j u h9]
    have h2:lift S.L t=_H (Γ j u).1 (Γ j u).2:=by
     have hl:lift S.L t=lift S.L u:=(by simp[lift,v]);rw[hl,h5 j u h9]
    rw[h1,h2];have b9:deriv (Γ j) u=deriv a8 u :=
     _aa (b8 j) h9 ((b4 j).1.differentiable (by decide) u)
      ((a9 j u h9).differentiableAt (by decide)) (hΓ_eq j)
    have c3:(Γ j u).2∈Icc (S.η / 2) (2*π - S.η / 2):=by
     rw[congrArg Prod.snd (hΓ_eq j u h9)];exact _3 (S.inAxis _) (by linarith[S.hη_pos]) (C.hcomp_arg j u h9)
    exact (d4 (Γ j) (e s j) u ((b4 j).1.differentiable (by decide) u) (((b6 j).comp (contDiff_const.prodMk contDiff_id)).differentiable (by decide) u) (by rw[congrArg Prod.fst (hΓ_eq j u h9)];exact d0 u) c3 (by rw[b9];exact d3 j u h9) (h6 s j u h9).1 (h6 s j u h9).2).1
  ·rcases a3 (exp t) with ⟨j,hz⟩ | ⟨j,hz⟩
   ·obtain⟨m,hm⟩:=_O hz
    have i3:lift (H s) =ᶠ[nhds t] lift S.L:=by
     have a5:IsOpen {r:ℝ | r+(m:ℝ)*(2*π)∈Ioo (C.a_mid j) (C.b_mid j)} :=isOpen_Ioo.preimage (continuous_id.add continuous_const);filter_upwards [a5.mem_nhds hm] with r hr
     have v:=_q r m;show (H s (exp r)).val=(S.L (exp r)).val
     rw[← v,h7 s j _ ⟨hr.1.le,hr.2.le⟩]
    rw[i3.deriv_eq,sub_self,norm_zero];exact a6
   ·obtain⟨m,hm⟩:=_O hz
    set c:=(m:ℝ)*(2*π);set u:=t+c;have h9:u∈Icc (C.b₁ j) (_a hw_pos C.a₁ j):=⟨hm.1.le,hm.2.le⟩;have a5:IsOpen {r:ℝ | r+c∈Ioo (C.b₁ j) (_a hw_pos C.a₁ j)} :=isOpen_Ioo.preimage (continuous_id.add continuous_const);have j2:lift (H s) =ᶠ[nhds t] (fun r=>_H (e s j (r+c)).1 (e s j (r+c)).2):=by
     filter_upwards [a5.mem_nhds hm] with r hr
     have v:exp (r+c)=exp r:=_q r m;show (H s (exp r)).val=_;rw[← v,h4 s j _ ⟨hr.1.le,hr.2.le⟩]
    have j5:lift S.L =ᶠ[nhds t] (fun r=>_H (Γ j (r+c)).1 (Γ j (r+c)).2):=by
     filter_upwards [a5.mem_nhds hm] with r hr
     have v:exp (r+c)=exp r:=_q r m;have hl:lift S.L r=lift S.L (r+c):=(by simp[lift,v]);rw[hl,h5 j _ ⟨hr.1.le,hr.2.le⟩]
    rw[j2.deriv_eq,j5.deriv_eq,deriv_comp_add_const (fun r=>_H (e s j r).1 (e s j r).2) c t,deriv_comp_add_const (fun r=>_H (Γ j r).1 (Γ j r).2) c t];have b9:deriv (Γ j) u=deriv a8 u :=
     _aa (b8 j) h9 ((b4 j).1.differentiable (by decide) u)
      ((a9 j u h9).differentiableAt (by decide)) (hΓ_eq j)
    have c3:(Γ j u).2∈Icc (S.η / 2) (2*π - S.η / 2):=by
     rw[congrArg Prod.snd (hΓ_eq j u h9)];exact _3 (S.inAxis _) (by linarith[S.hη_pos]) (C.hcomp_arg j u h9)
    exact (d4 (Γ j) (e s j) u ((b4 j).1.differentiable (by decide) u) (((b6 j).comp (contDiff_const.prodMk contDiff_id)).differentiable (by decide) u) (by rw[congrArg Prod.fst (hΓ_eq j u h9)];exact d0 u) c3 (by rw[b9];exact d3 j u h9) (h6 s j u h9).1 (h6 s j u h9).2).2
 have j8:H 0=S.L:=by
  funext z
  by_cases hz : ∃ j:Fin w,z∈exp '' Icc (C.b₁ j) (_a hw_pos C.a₁ j)
  ·obtain⟨j,t,l,rfl⟩:=hz
   apply Subtype.ext
   rw[h4 0 j t l];have k9:σ 0=0:=_2 le_rfl;have k5:e 0 j t=Γ j t:=by dsimp only[e];rw[k9];simp
   rw[k5,h5 j t l];rfl
  ·dsimp only[H];rw[dif_neg hz]
 set L₂:Knot:=H 1;have b1:∀ j,∀ t∈Icc (C.b₁ j) (_a hw_pos C.a₁ j),
   (L₂ (exp t)).val=_H (Q j t).1 (Q j t).2:=fun j t l=>by
  have g6:σ 1=1:=_W le_rfl;have i1:e 1 j t=Q j t:=by dsimp only[e];rw[g6];simp
  simpa[L₂,i1] using h4 1 j t l
 have b2:∀ j,∀ t∈Icc (C.b₁ j) (_a hw_pos C.a₁ j),(Q j t).2∈Ioo 0 (2*π):=by
  intro j t l;rcases eq_or_lt_of_le l.1 with rfl | e3
  ·rw[g4 j _ ⟨le_rfl,(C.hchain j).2.2.2.2.1.le⟩,congrArg Prod.snd (hΓ_eq j _ l)]
   exact _a7 _
  ·rcases eq_or_lt_of_le l.2 with rfl | h8
   ·have f3:_a hw_pos C.a_mid j≤_a hw_pos C.a₁ j:=by
     unfold _a;split_ifs with h
     ·exact (C.hchain ⟨j.val+1,h⟩).2.2.1.le
     ·linarith[(C.hchain ⟨0,hw_pos⟩).2.2.1]
    rw[g1 j _ ⟨f3,le_rfl⟩,congrArg Prod.snd (hΓ_eq j _ l)];exact _a7 _
   ·have h:=d6 j t ⟨e3,h8⟩
    exact⟨by linarith[h.1,S.hη_pos],by linarith[h.2,S.hη_pos]⟩
 have a2:∀ j,∀ t∈Icc (C.b₁ j) (_a hw_pos C.a₁ j),‖(Q j t).1‖<1:=fun j t l=>by
  have g6:σ 1=1:=_W le_rfl;have i1:e 1 j t=Q j t:=by dsimp only[e];rw[g6];simp
  rw[← i1];exact a4 1 j t l
 have i:∀ j,∀ t∈Icc (C.b₁ j) (_a hw_pos C.a₁ j),
   (_d (lift L₂ t).2,(lift L₂ t).1.re)=((_c (Q j t)).re,(_c (Q j t)).im):=by
  intro j t l;have d2:=b1 j t l;have i8:=a2 j t l;have d5:=b2 j t l;have hr:0 < sqrt (1-‖(Q j t).1‖^2):=sqrt_pos.mpr (by nlinarith[norm_nonneg (Q j t).1]);have k4:_d (lift L₂ t).2=(Q j t).2:=by
   show _d (L₂ (exp t)).val.2=(Q j t).2
   rw[d2];exact _br hr d5
  have d1:(lift L₂ t).1.re=(Q j t).1.re:=by
   show (L₂ (exp t)).val.1.re=(Q j t).1.re
   rw[d2];rfl
  rw[k4,d1,_a9];simp
 have a0:∀ j,∀ t∈Icc (C.b₁ j) (_a hw_pos C.a₁ j),deriv (fun u=>(_d (lift L₂ u).2,(lift L₂ u).1.re)) t =
   ((deriv (fun u=>_c (Q j u)) t).re,(deriv (fun u=>_c (Q j u)) t).im):=by
  intro j t l;have d2:=b1 j t l;have b0:(lift L₂ t).2≠0:=a7 1 (exp t);have b3:¬((lift L₂ t).2.im=0∧0<(lift L₂ t).2.re):=by
   rintro⟨e7,d1⟩
   have g2:phase (lift L₂ t).2=1:=(_bp b0).mpr ⟨e7,d1⟩;have i8:=a2 j t l;have hr:0 < sqrt (1-‖(Q j t).1‖^2):=sqrt_pos.mpr (by nlinarith[norm_nonneg (Q j t).1]);have h2:(lift L₂ t).2=((sqrt (1-‖(Q j t).1‖^2):ℝ):ℂ)*Complex.exp (Complex.I*((Q j t).2:ℂ)) :=
    congrArg Prod.snd d2
   have i9:phase (lift L₂ t).2=Complex.exp (Complex.I*((Q j t).2:ℂ)):=by
    rw[phase,if_neg b0,h2,norm_mul,norm_real,norm_eq_abs,abs_of_pos hr,mul_comm Complex.I,norm_exp_ofReal_mul_I,mul_one];exact mul_div_cancel_left₀ _ (ofReal_ne_zero.mpr hr.ne')
   rw[i9] at g2;obtain⟨k,hk⟩:=Complex.exp_eq_one_iff.mp g2;have l6:(Q j t).2=k*(2*π):=by
    have hc:((Q j t).2:ℂ)*Complex.I=((k*(2*π):ℝ):ℂ)*Complex.I:=by push_cast;linear_combination hk
    exact ofReal_injective (mul_right_cancel₀ I_ne_zero hc)
   have d5:=b2 j t l;have k0:(0:ℝ)<(k:ℝ):=(by nlinarith[d5.1,pi_pos]);have k2:(k:ℝ)<1:=(by nlinarith[d5.2,pi_pos]);have l3:0<k:=(by exact_mod_cast k0);have l2:k<1:=(by exact_mod_cast k2);omega
  have e8:DifferentiableAt ℝ (fun u=>(_d (lift L₂ u).2,(lift L₂ u).1.re)) t :=
   ((ContDiffAt.comp (g:=_d) (f:=fun u=>(lift L₂ u).2) t
    (_a8 b0 b3) (contDiff_snd.comp (c0 1).2.1).contDiffAt).differentiableAt (by decide)).prodMk
    ((reCLM.contDiff.comp (contDiff_fst.comp (c0 1).2.1)).differentiable (by decide) t)
  have f1:DifferentiableAt ℝ (fun u=>((_c (Q j u)).re,(_c (Q j u)).im)) t :=
   (((reCLM.comp _c).contDiff.comp (b4 j).2).differentiable (by decide) t).prodMk
    (((imCLM.comp _c).contDiff.comp (b4 j).2).differentiable (by decide) t)
  rw[_aa (b8 j) l e8 f1 (i j)];have e9:=((_c.contDiff.comp (b4 j).2).differentiable (by decide) t).hasDerivAt;have i2:HasDerivAt (fun u=>((_c (Q j u)).re,(_c (Q j u)).im))
    ((deriv (fun u=>_c (Q j u)) t).re,(deriv (fun u=>_c (Q j u)) t).im) t :=
   (reCLM.hasFDerivAt.comp_hasDerivAt t e9).prodMk
    (imCLM.hasFDerivAt.comp_hasDerivAt t e9)
  exact i2.deriv
 have a1:∀ s u:ℝ,exp s=exp u →deriv (fun r=>(_d (lift L₂ r).2,(lift L₂ r).1.re)) s =
   deriv (fun r=>(_d (lift L₂ r).2,(lift L₂ r).1.re)) u:=by
  intro s u k8;obtain⟨k,hk⟩:=exp_eq_exp.mp k8;set c:=(k:ℝ)*(2*π);have g8:s=u+c:=by dsimp[c];linarith
  have j1:(fun r=>(_d (lift L₂ (r+c)).2,(lift L₂ (r+c)).1.re)) =
    (fun r=>(_d (lift L₂ r).2,(lift L₂ r).1.re)):=by
   funext r
   have v:exp (r+c)=exp r:=_q r k;simp[lift,v]
  rw[g8,← deriv_comp_add_const (fun r=>(_d (lift L₂ r).2,(lift L₂ r).1.re)) c u,j1]
 have o:∀ j,∀ t∈Icc (C.a₁ j) (C.b₁ j),lift L₂ t=lift S.L t:=fun j t l =>
  congrArg Subtype.val (h7 1 j t ⟨by linarith[(C.hchain j).2.2.1,l.1],by linarith[(C.hchain j).2.2.2.2.1,l.2]⟩)
 refine⟨{
  L:=L₂
  isotopic:=_av S.isotopic ⟨H,j8,rfl,b5,fun s _=>⟨c0 s,a7 s⟩⟩
  smooth:=c0 1
  inAxis:=a7 1
  η:=S.η / 2
  hη_pos:=by linarith[S.hη_pos]
  hη_lt:=by linarith[S.hη_lt,S.hη_pos]
  p:=S.p
  hp_norm:=S.hp_norm
  hp_re:=S.hp_re
  hp_nonpar:=S.hp_nonpar
  a:=C.a₁
  b:=C.b₁
  hab:=fun j=>(C.hchain j).2.2.2.1
  hordered:=fun j h8=>by
   have h1:=C.hchain j;have h2:=C.hchain ⟨j.val+1,h8⟩;have h3:=S.hordered j h8;linarith
  hwrap:=fun _=>by
   have h1:=C.hchain ⟨w-1,by omega⟩;have h2:=C.hchain ⟨0,hw_pos⟩;have h3:=S.hwrap hw_pos;linarith
  hstrand_const:=fun j t l=>by
   rw[o j t l];exact S.hstrand_const j t ⟨by linarith[(C.hchain j).1,(C.hchain j).2.1,(C.hchain j).2.2.1,l.1],
    by linarith[(C.hchain j).2.2.2.2.1,(C.hchain j).2.2.2.2.2.1,(C.hchain j).2.2.2.2.2.2,l.2]⟩
  hstrand_re:=fun j t l=>by
   rw[o j t l];exact S.hstrand_re j t ⟨by linarith[(C.hchain j).1,(C.hchain j).2.1,(C.hchain j).2.2.1,l.1],
    by linarith[(C.hchain j).2.2.2.2.1,(C.hchain j).2.2.2.2.2.1,(C.hchain j).2.2.2.2.2.2,l.2]⟩
  hstrand_deriv:=fun j t l=>by
   have i3:(fun u=>_b 0 (lift L₂ u).2) =ᶠ[nhds t] (fun u=>_b 0 (lift S.L u).2):=by
    filter_upwards [isOpen_Ioo.mem_nhds (⟨by linarith[(C.hchain j).2.2.1,l.1],
     by linarith[(C.hchain j).2.2.2.2.1,l.2]⟩:t∈Ioo (C.a_mid j) (C.b_mid j))] with u hu
    show _b 0 (H 1 (exp u)).val.2=_b 0 (S.L (exp u)).val.2
    rw[h7 1 j u ⟨hu.1.le,hu.2.le⟩]
   rw[i3.deriv_eq];exact S.hstrand_deriv j t ⟨by linarith[(C.hchain j).1,(C.hchain j).2.1,(C.hchain j).2.2.1,l.1],
    by linarith[(C.hchain j).2.2.2.2.1,(C.hchain j).2.2.2.2.2.1,(C.hchain j).2.2.2.2.2.2,l.2]⟩
  hstrand_end:=fun j=>by
   rw[o j (C.a₁ j) ⟨le_rfl,(C.hchain j).2.2.2.1.le⟩,o j (C.b₁ j) ⟨(C.hchain j).2.2.2.1.le,le_rfl⟩];exact C.hφ_end₁ j
  hstrand_range:=fun j t l=>by
   rw[o j t ⟨l.1.le,l.2.le⟩];exact C.hφ_range₁ j t l
  hout_arg:=fun z hz=>by
   have c9:z∉⋃ j:Fin w,exp '' Ioo (C.a₁ j) (C.b₁ j):=fun h =>
    hz (Set.iUnion_mono (fun j=>Set.image_mono Ioo_subset_Icc_self) h)
   obtain⟨j,t,l,rfl⟩:=(C.hcomp_cover z).mp c9;have i0:t∈Ioo (C.b₁ j) (_a hw_pos C.a₁ j):=by
    refine⟨lt_of_le_of_ne l.1 fun heq=>hz (mem_iUnion.mpr ⟨j,C.b₁ j,⟨(C.hchain j).2.2.2.1.le,le_rfl⟩,by rw[heq]⟩),lt_of_le_of_ne l.2 fun heq=>hz (mem_iUnion.mpr ⟨_N hw_pos j,C.a₁ (_N hw_pos j),⟨le_rfl,(C.hchain _).2.2.2.1.le⟩,by rw[heq,_bq hw_pos C.a₁ j]⟩)⟩
   rw[b1 j t l];exact _c3 (a2 j t l) (by linarith[S.hη_pos]) (d6 j t i0)
  hcomp_imm:=fun z hz t htz=>by
   obtain⟨j,u,hu,k6⟩:=(C.hcomp_cover z).mp hz;rw[a1 t u (htz.trans k6.symm),a0 j u hu];intro h0;exact f5 j u hu (Complex.ext (congrArg Prod.fst h0) (congrArg Prod.snd h0))
  hcomp_no_triple:=fun z₁ z₂ z₃ hz₁ hz₂ hz₃ h12 h13=>by
   obtain⟨j₁,u₁,c1,rfl⟩:=(C.hcomp_cover z₁).mp hz₁;obtain⟨j₂,u₂,c4,rfl⟩:=(C.hcomp_cover z₂).mp hz₂;obtain⟨j₃,u₃,j7,rfl⟩:=(C.hcomp_cover z₃).mp hz₃;have e4:=i j₁ u₁ c1;have i4:=i j₂ u₂ c4;have j9:=i j₃ u₃ j7;have e5:_c (Q j₁ u₁)=_c (Q j₂ u₂):=by
    have h:((_c (Q j₁ u₁)).re,(_c (Q j₁ u₁)).im)=((_c (Q j₂ u₂)).re,(_c (Q j₂ u₂)).im) :=e4.symm.trans (h12.trans i4);exact Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
   have j4:_c (Q j₁ u₁)=_c (Q j₃ u₃):=by
    have h:((_c (Q j₁ u₁)).re,(_c (Q j₁ u₁)).im)=((_c (Q j₃ u₃)).re,(_c (Q j₃ u₃)).im) :=e4.symm.trans (h13.trans j9);exact Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
   rcases i7 j₁ u₁ j₂ u₂ j₃ u₃ c1 c4 j7 e5 j4 with h | h | h
   ·left;exact congrArg exp (congrArg Prod.snd h)
   ·right;left;exact congrArg exp (congrArg Prod.snd h)
   ·right;right;exact congrArg exp (congrArg Prod.snd h)
  hcomp_trans:=fun s t hs l b0 c8=>by
   obtain⟨j₁,u₁,c1,i6⟩:=(C.hcomp_cover (exp s)).mp hs;obtain⟨j₂,u₂,c4,g5⟩:=(C.hcomp_cover (exp t)).mp l;have hne':(j₁,u₁)≠(j₂,u₂):=fun h=>b0 (i6.symm.trans ((congrArg exp (congrArg Prod.snd h)).trans g5));have hEq':_c (Q j₁ u₁)=_c (Q j₂ u₂):=by
    have h1:(_d (lift L₂ u₁).2,(lift L₂ u₁).1.re)=(_d (lift L₂ u₂).2,(lift L₂ u₂).1.re):=(by simpa[lift,i6,g5] using c8);have h:=(i j₁ u₁ c1).symm.trans (h1.trans (i j₂ u₂ c4));exact Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
   dsimp only;rw[a1 s u₁ i6.symm,a1 t u₂ g5.symm,a0 j₁ u₁ c1,a0 j₂ u₂ c4];exact d8 j₁ u₁ j₂ u₂ c1 c4 hne' hEq'
  hcomp_fin:=by
   refine (f2.image (fun y:ℂ=>(y.re,y.im))).subset ?_
   rintro y ⟨z₁,z₂,hz₁,hz₂,b0,rfl,c8⟩
   obtain⟨j₁,u₁,c1,rfl⟩:=(C.hcomp_cover z₁).mp hz₁;obtain⟨j₂,u₂,c4,rfl⟩:=(C.hcomp_cover z₂).mp hz₂;have hne':(j₁,u₁)≠(j₂,u₂):=fun h=>b0 (congrArg exp (congrArg Prod.snd h));have e4:=i j₁ u₁ c1;have i4:=i j₂ u₂ c4;have e5:_c (Q j₁ u₁)=_c (Q j₂ u₂):=by
    have h:=e4.symm.trans (c8.symm.trans i4);exact Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
   exact⟨_c (Q j₁ u₁),⟨j₁,u₁,j₂,u₂,c1,c4,hne',rfl,e5.symm⟩,e4.symm⟩
 }⟩
lemma _cg {f g:ℝ→ℝ} (hf:∀ x,HasDerivAt f (g x) x)
  (hg:ContDiff ℝ ∞ g):ContDiff ℝ ∞ f:=by
 rw[contDiff_infty];intro m;induction m with
 | zero=>exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x=>(hf x).continuousAt)
 | succ k _ =>
  rw[Nat.cast_succ,contDiff_succ_iff_deriv];refine⟨fun x=>(hf x).differentiableAt,fun h=>by simp at h,?_⟩
  have e:deriv f=g:=funext fun x=>(hf x).deriv;rw[e];exact contDiff_infty.mp hg k
lemma _ce {η δ:ℝ} (hη0:0<η) (hη:η<π / 4) (hδ0:0<δ) (hδ:δ<π / 4) :
  let c:=2*δ / (2*π - 2*η);∃ ψ:ℝ→ℝ,ContDiff ℝ ∞ ψ∧(∀ φ,0<deriv ψ φ) ∧(∀ φ,ψ (φ+2*π)=ψ φ+2*π) ∧(∀ φ∈Icc η (2*π - η),ψ φ=(π - δ)+c*(φ - η)) ∧ψ (-η)=-(π - δ)∧ψ η=π - δ ∧
   (∀ φ∈Ioo (-η) η,ψ φ∈Ioo (-(π - δ)) (π - δ)):=by
 have a2:cos η<1:=by simpa[cos_zero] using strictAntiOn_cos ⟨le_rfl,pi_pos.le⟩ ⟨hη0.le,by linarith⟩ hη0
 have i:0<1-cos η:=by linarith
 let b:ℝ→ℝ:=fun φ=>smoothTransition ((cos φ - cos η)/(1-cos η));have q:ContDiff ℝ ∞ b :=smoothTransition.contDiff.comp ((contDiff_cos.sub contDiff_const).div_const _);have w:Function.Periodic b (2*π):=fun φ=>by
  dsimp only[b];rw[cos_add_two_pi]
 have h6:∀ φ,0≤b φ:=fun φ=>smoothTransition.nonneg _;have h5:∀ φ∈Icc η (2*π - η),b φ=0:=fun φ hφ=>by
  have a3:cos φ≤cos η:=by
   rcases le_or_gt φ π with hle | hgt
   ·exact strictAntiOn_cos.antitoneOn ⟨hη0.le,by linarith⟩ ⟨by linarith[hφ.1],hle⟩ hφ.1
   ·rw[← cos_two_pi_sub φ]
    exact strictAntiOn_cos.antitoneOn ⟨hη0.le,by linarith⟩ ⟨by linarith[hφ.2],by linarith⟩ (by linarith[hφ.2])
  exact smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) i.le)
 have a4:b 0=1:=by
  dsimp only[b];rw[cos_zero,div_self i.ne'];exact smoothTransition.one_of_one_le le_rfl
 set I₀:ℝ:=∫ t in (0:ℝ)..(2*π),b t;have l:0<I₀:=by
  have a0:∫ t in (-η)..(-η+2*π),b t=I₀:=by simpa[I₀] using w.intervalIntegral_add_eq (-η) 0
  rw[← a0];exact intervalIntegral.integral_pos (by linarith[pi_pos]) q.continuous.continuousOn (fun x _=>h6 x) ⟨0,⟨by linarith,by linarith[pi_pos]⟩,by rw[a4];exact zero_lt_one⟩
 have o:0<2*π - 2*η:=by linarith[pi_pos]
 set c:ℝ:=2*δ / (2*π - 2*η);have a7:0<c:=div_pos (by positivity) o;have a6:c<1:=by rw[div_lt_one o];linarith[pi_pos]
 set A:ℝ:=(2*π - 2*π*c)/I₀;have a5:0<A:=div_pos (by nlinarith[pi_pos]) l;let g:ℝ→ℝ:=fun φ=>c+A*b φ;have e:ContDiff ℝ ∞ g:=contDiff_const.add (contDiff_const.mul q);have h9:Function.Periodic g (2*π):=fun φ=>by dsimp only[g];rw[w φ]
 have u:∀ φ,0<g φ:=fun φ=>by dsimp only[g];nlinarith[h6 φ]
 have h8:∫ t in (0:ℝ)..(2*π),g t=2*π:=by
  have h1:=intervalIntegral.integral_add (μ:=MeasureTheory.volume) (a:=(0:ℝ)) (b:=2*π)
   (f:=fun _:ℝ=>c) (g:=fun t:ℝ=>A*b t)
   (continuous_const.intervalIntegrable (0:ℝ) (2*π))
   ((continuous_const.mul q.continuous).intervalIntegrable (0:ℝ) (2*π))
  change ∫ t in (0:ℝ)..(2*π),(c+A*b t)=2*π;rw[h1,intervalIntegral.integral_const,intervalIntegral.integral_const_mul];simp only[sub_zero,smul_eq_mul]
  change 2*π*c+A*I₀=2*π;dsimp only[A];field_simp[l.ne'];ring
 let ψ:ℝ→ℝ:=fun φ=>(π - δ)+∫ t in η..φ,g t;have h4:∀ φ,HasDerivAt ψ (g φ) φ:=fun φ=>by
  have h1:=intervalIntegral.integral_hasDerivAt_right (f:=g) (a:=η) (b:=φ) (e.continuous.intervalIntegrable _ _) (e.continuous.stronglyMeasurableAtFilter _ _) e.continuous.continuousAt;simpa[ψ] using h1.const_add (π - δ)
 have a1:ContDiff ℝ ∞ ψ:=_cg h4 e;have v:∀ φ,deriv ψ φ=g φ:=fun φ=>(h4 φ).deriv;have j:∀ φ,ψ (φ+2*π)=ψ φ+2*π:=fun φ=>by
  dsimp only[ψ];rw[← intervalIntegral.integral_add_adjacent_intervals
   (e.continuous.intervalIntegrable η φ) (e.continuous.intervalIntegrable φ (φ+2*π))]
  have h3:∫ t in φ..(φ+2*π),g t=∫ t in (0:ℝ)..(2*π),g t:=by simpa using h9.intervalIntegral_add_eq φ 0
  rw[h3,h8];ring
 have s:∀ φ∈Icc η (2*π - η),ψ φ=(π - δ)+c*(φ - η):=fun φ hφ=>by
  dsimp only[ψ];have h7:∫ t in η..φ,g t=∫ _ in η..φ,c :=
   intervalIntegral.integral_congr fun t ht=>by
    rw[Set.uIcc_of_le hφ.1] at ht;dsimp only[g];rw[h5 t ⟨ht.1,le_trans ht.2 hφ.2⟩,mul_zero,add_zero]
  rw[h7,intervalIntegral.integral_const,smul_eq_mul];ring
 have r:ψ η=π - δ:=by simp[ψ]
 have h0:ψ (-η)=-(π - δ):=by
  have h1:=j (-η);have h2:-η+2*π=2*π - η:=by ring
  rw[h2,s (2*π - η) ⟨by linarith[pi_pos],le_rfl⟩] at h1;have a8:c*(2*π - η - η)=2*δ:=by
   dsimp only[c];rw[show 2*π - η - η=2*π - 2*η by ring];exact div_mul_cancel₀ _ o.ne'
  linarith
 have k:StrictMono ψ:=strictMono_of_deriv_pos fun φ=>by rw[v];exact u φ
 refine⟨ψ,a1,fun φ=>by rw[v];exact u φ,j,s,h0,r,fun φ hφ=>?_⟩
 exact⟨by rw[← h0];exact k hφ.1,by rw[← r];exact k hφ.2⟩
lemma _a4 {ε:ℝ} (hε0:0<ε) (hε1:ε≤1/4) {w:ℂ} (hw:‖w‖≤1) :
  |(_g ((ε:ℂ)*w)-1) / ε - w.re|≤4*ε:=by
 have hx:|w.re|≤1:=le_trans (abs_re_le_norm w) hw;have q:-1≤w.re:=(abs_le.mp hx).1;have u:w.re≤1:=(abs_le.mp hx).2;have h5:‖w‖^2≤1:=by nlinarith[norm_nonneg w]
 have j:‖(ε:ℂ)*w‖=ε*‖w‖:=by rw[norm_mul,norm_real,norm_eq_abs,abs_of_pos hε0]
 have i:((ε:ℂ)*w).re=ε*w.re:=by simp
 have k:3/4≤1 - ε*w.re:=by nlinarith
 have e:0≤1 - ε^2*‖w‖^2:=by nlinarith[sq_nonneg ε,sq_nonneg ‖w‖]
 set s:ℝ:=sqrt (1 - ε^2*‖w‖^2);have h0:s^2=1 - ε^2*‖w‖^2:=sq_sqrt e;have o:s≤1:=sqrt_le_one.mpr (by nlinarith[sq_nonneg ε,sq_nonneg ‖w‖]);have v:0 ≤ s:=sqrt_nonneg _;have r:1 - ε^2*‖w‖^2 ≤ s:=by nlinarith
 have l:(_g ((ε:ℂ)*w)-1) / ε - w.re =
   (s-1+ε^2*w.re^2)/(ε*(1 - ε*w.re)):=by
  unfold _g;rw[j,i,mul_pow];change (s/(1 - ε*w.re)-1) / ε - w.re=_;have hd:1 - ε*w.re≠0:=by linarith
  field_simp[hε0.ne',hd];ring
 rw[l,abs_div,abs_of_pos (by nlinarith:0<ε*(1 - ε*w.re))];rw[div_le_iff₀ (by nlinarith:0<ε*(1 - ε*w.re))];have h3:|s-1+ε^2*w.re^2|≤2*ε^2:=by
  have h1:|s-1|≤ε^2:=by rw[abs_le];constructor <;> nlinarith[sq_nonneg ε]
  have h2:|ε^2*w.re^2|≤ε^2:=by
   have h4:w.re^2≤1:=(by nlinarith);rw[abs_of_nonneg (by positivity)];nlinarith[sq_nonneg ε]
  linarith[abs_add_le (s-1) (ε^2*w.re^2)]
 nlinarith[sq_nonneg ε]
lemma _6 {ε:ℝ} (hε0:0<ε) (hε1:ε≤1/4) {w:ℝ→ℂ} {t:ℝ} (hw_diff:DifferentiableAt ℝ w t) (hw:‖w t‖≤1) :
  |deriv (fun r=>(_g ((ε:ℂ)*w r)-1) / ε) t-(deriv w t).re| ≤
   20*ε*‖deriv w t‖:=by
 set a:ℂ:=w t;set b:ℂ:=deriv w t;have b5:‖a‖^2≤1:=by nlinarith[norm_nonneg a]
 have c4:ε^2≤1/16:=by nlinarith
 have a5:HasDerivAt w b t:=hw_diff.hasDerivAt;have a4:HasDerivAt (fun r=>(w r).re) b.re t:=reCLM.hasFDerivAt.comp_hasDerivAt t a5;have b4:HasDerivAt (fun r=>(w r).im) b.im t:=imCLM.hasFDerivAt.comp_hasDerivAt t a5;set ip:ℝ:=a.re*b.re+a.im*b.im;have q:∀ r,1-‖(ε:ℂ)*w r‖^2=1 - ε^2*((w r).re^2+(w r).im^2):=fun r=>by
  rw[norm_mul,norm_real,norm_eq_abs,abs_of_pos hε0,mul_pow,sq_norm,normSq_apply];ring
 have i:0<1 - ε^2*‖a‖^2:=by nlinarith[sq_nonneg ε,sq_nonneg ‖a‖]
 set s:ℝ:=sqrt (1 - ε^2*‖a‖^2);have e:0 < s:=sqrt_pos.mpr i;have b8:s^2=1 - ε^2*‖a‖^2:=sq_sqrt i.le;have a7:s≤1:=sqrt_le_one.mpr (by nlinarith[sq_nonneg ε,sq_nonneg ‖a‖]);have h9:3/4 ≤ s:=by
  have a8:(3/4:ℝ)^2 ≤ s^2:=by nlinarith[sq_nonneg ε,sq_nonneg ‖a‖]
  nlinarith[e]
 have a6:1 - ε^2*‖a‖^2 ≤ s:=by nlinarith
 have h7:HasDerivAt (fun r=>1-‖(ε:ℂ)*w r‖^2) (-2*ε^2*ip) t:=by
  simp_rw [q]
  have o:=((a4.pow 2).add (b4.pow 2)).const_mul (ε^2);have h2:=(hasDerivAt_const t (1:ℝ)).sub o;have u:0 - ε^2*(((2:ℕ):ℝ)*(w t).re^(2-1)*b.re+((2:ℕ):ℝ)*(w t).im^(2-1)*b.im)=-2*ε^2*ip:=by dsimp only[ip,a];push_cast;ring
  rw[u] at h2;exact h2
 have k:1-‖(ε:ℂ)*w t‖^2=1 - ε^2*‖a‖^2:=by rw[norm_mul,norm_real,norm_eq_abs,abs_of_pos hε0,mul_pow]
 have v:HasDerivAt (fun r=>sqrt (1-‖(ε:ℂ)*w r‖^2)) (-ε^2*ip/s) t:=by
  have o:=h7.sqrt (by rw[k];exact i.ne')
  have u:-2*ε^2*ip/(2*sqrt (1-‖(ε:ℂ)*w t‖^2))=-ε^2*ip/s:=by rw[k];change -2*ε^2*ip/(2*s)=-ε^2*ip/s;field_simp[e.ne']
  rw[u] at o;exact o
 have j:∀ r,1-((ε:ℂ)*w r).re=1 - ε*(w r).re:=fun r=>by simp
 have hx:|a.re|≤1:=le_trans (abs_re_le_norm a) hw;have b1:-1≤a.re:=(abs_le.mp hx).1;have b3:a.re≤1:=(abs_le.mp hx).2;have b6:a.re^2≤1:=by nlinarith
 have l:3/4≤1 - ε*a.re:=by nlinarith
 have h0:1 - ε*a.re≤5/4:=by nlinarith
 have h5:HasDerivAt (fun r=>1-((ε:ℂ)*w r).re) (-ε*b.re) t:=by
  simp_rw [j]
  have o:=(hasDerivAt_const t (1:ℝ)).sub (a4.const_mul ε);rw[show 0 - ε*b.re=-ε*b.re by ring] at o;exact o
 have h6:HasDerivAt (fun r=>_g ((ε:ℂ)*w r))
   (((-ε^2*ip/s)*(1 - ε*a.re)-s*(-ε*b.re))/(1 - ε*a.re)^2) t:=by
  unfold _g;have o:=v.div h5 (by rw[j t];linarith)
  rw[k,j t] at o;exact o
 have a0:HasDerivAt (fun r=>(_g ((ε:ℂ)*w r)-1) / ε)
   ((((-ε^2*ip/s)*(1 - ε*a.re)-s*(-ε*b.re))/(1 - ε*a.re)^2) / ε) t:=by
  simpa using (h6.sub_const 1).div_const ε
 rw[a0.deriv];have a3:(((-ε^2*ip/s)*(1 - ε*a.re)-s*(-ε*b.re))/(1 - ε*a.re)^2) / ε - b.re =
   (b.re*(s-1+2*ε*a.re - ε^2*a.re^2) - ε*(1 - ε*a.re)*ip/s)/(1 - ε*a.re)^2:=by
  have hd:1 - ε*a.re≠0:=by linarith
  field_simp[hε0.ne',hd,e.ne'];ring
 rw[a3,abs_div,abs_of_pos (by nlinarith:0<(1 - ε*a.re)^2),div_le_iff₀ (by nlinarith:0<(1 - ε*a.re)^2)];have h4:|b.re|≤‖b‖:=abs_re_le_norm b;have a1:|b.im|≤‖b‖:=abs_im_le_norm b;have a2:|a.im|≤1:=le_trans (abs_im_le_norm a) hw;have b7:|ip|≤2*‖b‖:=by
  have o:|a.re*b.re|≤‖b‖:=by rw[abs_mul];exact le_trans (mul_le_mul hx h4 (abs_nonneg _) zero_le_one) (by linarith)
  have h2:|a.im*b.im|≤‖b‖:=by rw[abs_mul];exact le_trans (mul_le_mul a2 a1 (abs_nonneg _) zero_le_one) (by linarith)
  linarith[abs_add_le (a.re*b.re) (a.im*b.im)]
 have b0:|s-1+2*ε*a.re - ε^2*a.re^2|≤3*ε:=by
  have c6:|s-1|≤ε / 4:=by
   have a9:ε^2*‖a‖^2≤ε / 4:=by
    have o:ε^2*‖a‖^2≤ε^2:=mul_le_of_le_one_right (sq_nonneg ε) b5;linarith[show ε^2≤ε / 4 by nlinarith]
   rw[abs_le];constructor <;> linarith
  have h2:|2*ε*a.re|≤2*ε:=by
   rw[abs_mul,abs_of_pos (by positivity:0<2*ε)];exact mul_le_of_le_one_right (by positivity) hx
  have h3:|ε^2*a.re^2|≤ε / 4:=by
   rw[abs_of_nonneg (by positivity)];have o:ε^2*a.re^2≤ε^2:=mul_le_of_le_one_right (sq_nonneg ε) b6;linarith[show ε^2≤ε / 4 by nlinarith]
  have c1:|s-1+2*ε*a.re - ε^2*a.re^2|≤|s-1|+|2*ε*a.re|+|ε^2*a.re^2|:=by
   have c0:=abs_sub (s-1+2*ε*a.re) (ε^2*a.re^2);linarith[abs_add_le (s-1) (2*ε*a.re)]
  linarith
 have c7:|b.re*(s-1+2*ε*a.re - ε^2*a.re^2)|≤3*ε*‖b‖:=by
  rw[abs_mul]
  calc |b.re| * |s-1+2*ε*a.re - ε^2*a.re^2|
        ≤ ‖b‖*(3*ε):=mul_le_mul h4 b0 (abs_nonneg _) (norm_nonneg _)
   _ = 3*ε*‖b‖:=by ring
 have c5:|ε*(1 - ε*a.re)*ip/s|≤4*ε*‖b‖:=by
  rw[abs_div,abs_of_pos e,div_le_iff₀ e,abs_mul,abs_mul,abs_of_pos hε0,abs_of_pos (by linarith:0<1 - ε*a.re)];have c3:ε*(1 - ε*a.re)*|ip|≤(5/2)*ε*‖b‖:=by
   have o:ε*(1 - ε*a.re)≤ε*(5/4):=mul_le_mul_of_nonneg_left h0 hε0.le;have h2:=mul_le_mul o b7 (abs_nonneg _) (by positivity);linarith
  have h3:4*ε*‖b‖*(3/4)≤4*ε*‖b‖*s :=mul_le_mul_of_nonneg_left h9 (by positivity);have b2:0≤ε*‖b‖:=mul_nonneg hε0.le (norm_nonneg b);linarith
 have c2:|b.re*(s-1+2*ε*a.re - ε^2*a.re^2) - ε*(1 - ε*a.re)*ip/s|≤7*ε*‖b‖ :=le_trans (abs_sub _ _) (by linarith);have h8:(9/16:ℝ)≤(1 - ε*a.re)^2:=by
  have:(3/4:ℝ)*(3/4)≤(1 - ε*a.re)*(1 - ε*a.re) :=mul_le_mul l l (by norm_num) (by linarith)
  linarith[sq (1 - ε*a.re)]
 have b9:20*ε*‖b‖*(9/16)≤20*ε*‖b‖*(1 - ε*a.re)^2 :=mul_le_mul_of_nonneg_left h8 (by positivity);have b2:0≤ε*‖b‖:=mul_nonneg hε0.le (norm_nonneg b);linarith
def _E {K:Knot} {w:ℕ} (R:_A K w) (n:ℕ)
  (ε:ℝ) (hε0:0<ε) (hε1:ε≤1) (ψ:ℝ→ℝ):Knot :=
 twist n ∘ _bo ε hε0 hε1 (_B ψ R.L) (_s ψ R.inAxis)
lemma _4 {K:Knot} {w:ℕ} (R:_A K w) (n:ℕ) {ε:ℝ} (hε0:0<ε) (hε1:ε≤1) (ψ:ℝ→ℝ) (z:Circle) :
  _E R n ε hε0 hε1 ψ z∈axisComplement :=
 _b2 (_V hε0 hε1 (_s ψ R.inAxis) z)
lemma _5 {K:Knot} {w:ℕ} (R:_A K w) (n:ℕ) {ε:ℝ} (hε0:0<ε) (hε1:ε≤1) {ψ:ℝ→ℝ} (hshift:∀ φ,ψ (φ+2*π)=ψ φ+2*π) (z:Circle) {φ:ℝ} (hφ:Complex.exp (I*(φ:ℂ))=phase (R.L z).val.2) :
  let α:=ψ φ;let r:=_g ((ε:ℂ)*(Complex.exp (I*((n:ℝ)*α:ℝ))*(R.L z).val.1));0<r∧diagramProjection (_E R n ε hε0 hε1 ψ z)=(r*cos α,r*sin α):=by
 have a1:(R.L z).val.2≠0:=R.inAxis z;have u:Complex.exp (I*(Complex.arg (R.L z).val.2:ℂ))=phase (R.L z).val.2:=by
  rw[phase,if_neg a1,mul_comm I,eq_div_iff (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr a1)),mul_comm];exact norm_mul_exp_arg_mul_I (R.L z).val.2
 have o:Complex.exp (I*(φ:ℂ))=Complex.exp (I*(Complex.arg (R.L z).val.2:ℂ)) :=hφ.trans u.symm;obtain⟨k,hk⟩:=exp_eq_exp_iff_exists_int.mp o;have a3:φ=Complex.arg (R.L z).val.2+(k:ℝ)*(2*π):=by
  have hc:(φ:ℂ)*I=((Complex.arg (R.L z).val.2+(k:ℝ)*(2*π):ℝ):ℂ)*I:=by push_cast;linear_combination hk
  exact ofReal_injective (mul_right_cancel₀ I_ne_zero hc)
 have v:∀ m:ℤ,∀ x:ℝ,ψ (x+(m:ℝ)*(2*π))=ψ x+(m:ℝ)*(2*π):=by
  intro m x;induction m using Int.induction_on with
  | zero=>simp
  | succ m ih =>
   push_cast at ih ⊢;rw[show x+((m:ℝ)+1)*(2*π)=(x+(m:ℝ)*(2*π))+2*π by ring,hshift,ih];ring
  | pred m ih =>
   push_cast at ih ⊢;have h:=hshift (x+(-(m:ℝ)-1)*(2*π));rw[show x+(-(m:ℝ)-1)*(2*π)+2*π=x+-(m:ℝ)*(2*π) by ring] at h;linarith
 have h5:ψ φ=ψ (Complex.arg (R.L z).val.2)+(k:ℝ)*(2*π):=by rw[a3,v]
 have h7:Complex.exp (I*(ψ (Complex.arg (R.L z).val.2):ℂ)) =
   Complex.exp (I*(ψ φ:ℂ)):=by
  rw[h5,ofReal_add,mul_add,Complex.exp_add];have h1:Complex.exp (I*(((k:ℝ)*(2*π):ℝ):ℂ))=1:=by
   rw[show I*(((k:ℝ)*(2*π):ℝ):ℂ)=(k:ℂ)*(2*π*I) by push_cast;ring]
   exact Complex.exp_int_mul_two_pi_mul_I k
  rw[h1,mul_one]
 set e:=_B ψ R.L z;set h3:=_bo ε hε0 hε1 (_B ψ R.L) (_s ψ R.inAxis) z;set q:=_E R n ε hε0 hε1 ψ z;have i:e∈axisComplement:=_s ψ R.inAxis z;have h0:h3∈axisComplement:=_V hε0 hε1 (_s ψ R.inAxis) z;have j:q∈axisComplement:=_4 R n hε0 hε1 ψ z;have a0:phase e.val.2=Complex.exp (I*(ψ φ:ℂ)) :=(_bj a1).trans h7;have h4:phase h3.val.2=Complex.exp (I*(ψ φ:ℂ)):=by
  have h9:0 < sqrt (1 - ε^2*‖e.val.1‖^2)/‖e.val.2‖:=by
   have s:0<‖e.val.2‖:=norm_pos_iff.mpr i;have a5:=e.property;have a8:ε^2≤1:=(by nlinarith);have h1:0<1 - ε^2*‖e.val.1‖^2:=(by nlinarith[sq_nonneg ‖e.val.1‖,sq_pos_of_pos s]);exact div_pos (sqrt_pos.mpr h1) s
  have h6:h3.val.2=((sqrt (1 - ε^2*‖e.val.1‖^2)/‖e.val.2‖:ℝ):ℂ)*e.val.2:=rfl;rw[← a0,phase,if_neg h0,phase,if_neg i,h6,norm_mul,norm_real,norm_eq_abs,abs_of_pos h9,ofReal_mul];exact mul_div_mul_left _ _ (ofReal_ne_zero.mpr h9.ne')
 have a2:phase q.val.2=Complex.exp (I*(ψ φ:ℂ)):=h4;have a4:phase h3.val.2^n=Complex.exp (I*(((n:ℝ)*ψ φ:ℝ):ℂ)):=by rw[h4,← Complex.exp_nat_mul];congr 1;push_cast;ring
 have h8:q.val.1=(ε:ℂ)*(Complex.exp (I*(((n:ℝ)*ψ φ:ℝ):ℂ))*(R.L z).val.1):=by
  show phase h3.val.2^n*((ε:ℂ)*(R.L z).val.1)=_
  rw[a4];ring
 have l:‖q.val.1‖<1:=by
  have a5:=q.property;have h2:0<‖q.val.2‖^2:=sq_pos_of_pos (norm_pos_iff.mpr j);nlinarith[norm_nonneg q.val.1]
 refine⟨by rw[← h8];exact _e5 l,?_⟩
 rw[_bf j,h8,a2];have a6:(Complex.exp (I*(ψ φ:ℂ))).re=cos (ψ φ):=by rw[mul_comm I,exp_ofReal_mul_I_re]
 have a7:(Complex.exp (I*(ψ φ:ℂ))).im=sin (ψ φ):=by rw[mul_comm I,exp_ofReal_mul_I_im]
 rw[a6,a7]
lemma _a0 {r α:ℝ→ℝ} {t:ℝ} (hr:DifferentiableAt ℝ r t) (hα:DifferentiableAt ℝ α t) :
  let p:ℝ→ℝ × ℝ:=fun u=>(r u*cos (α u),r u*sin (α u));deriv p t=(deriv r t*cos (α t)-r t*deriv α t*sin (α t),
         deriv r t*sin (α t)+r t*deriv α t*cos (α t)):=by
 have e:HasDerivAt (fun u=>cos (α u)) (-sin (α t)*deriv α t) t :=(hasDerivAt_cos (α t)).comp t hα.hasDerivAt;have i:HasDerivAt (fun u=>sin (α u)) (cos (α t)*deriv α t) t :=(hasDerivAt_sin (α t)).comp t hα.hasDerivAt;have j:HasDerivAt (fun u=>r u*cos (α u))
   (deriv r t*cos (α t)-r t*deriv α t*sin (α t)) t:=by
  have h:=hr.hasDerivAt.mul e;rw[show deriv r t*cos (α t)+r t*(-sin (α t)*deriv α t) =deriv r t*cos (α t)-r t*deriv α t*sin (α t) by ring] at h;exact h
 have k:HasDerivAt (fun u=>r u*sin (α u))
   (deriv r t*sin (α t)+r t*deriv α t*cos (α t)) t:=by
  have h:=hr.hasDerivAt.mul i;rw[show deriv r t*sin (α t)+r t*(cos (α t)*deriv α t) =deriv r t*sin (α t)+r t*deriv α t*cos (α t) by ring] at h;exact h
 exact (j.prodMk k).deriv
lemma _au {r₁ r₂ α₁ α₂:ℝ} (hr₁:0<r₁) (hr₂:0<r₂) :
  (r₁*cos α₁,r₁*sin α₁)=(r₂*cos α₂,r₂*sin α₂) ↔
   r₁=r₂∧Complex.exp (I*(α₁:ℂ))=Complex.exp (I*(α₂:ℂ)):=by
 constructor
 ·intro h
  have k:r₁*cos α₁=r₂*cos α₂:=congrArg Prod.fst h;have l:r₁*sin α₁=r₂*sin α₂:=congrArg Prod.snd h;have q:r₁^2=r₂^2:=by
   calc r₁^2=(r₁*cos α₁)^2+(r₁*sin α₁)^2:=by linear_combination -(r₁^2)*sin_sq_add_cos_sq α₁
    _ = (r₂*cos α₂)^2+(r₂*sin α₂)^2:=by rw[k,l]
    _ = r₂^2:=by linear_combination (r₂^2)*sin_sq_add_cos_sq α₂
  have o:r₁=r₂:=by nlinarith
  refine⟨o,?_⟩
  subst o;have e:cos α₁=cos α₂:=mul_left_cancel₀ hr₁.ne' k;have i:sin α₁=sin α₂:=mul_left_cancel₀ hr₁.ne' l;apply Complex.ext
  ·rw[mul_comm I,exp_ofReal_mul_I_re,mul_comm I,exp_ofReal_mul_I_re,e]
  ·rw[mul_comm I,exp_ofReal_mul_I_im,mul_comm I,exp_ofReal_mul_I_im,i]
 ·rintro⟨rfl,j⟩
  have e:cos α₁=cos α₂:=by
   have:=congrArg Complex.re j
   simpa[mul_comm I,exp_ofReal_mul_I_re] using this
  have i:sin α₁=sin α₂:=by
   have:=congrArg Complex.im j
   simpa[mul_comm I,exp_ofReal_mul_I_im] using this
  rw[e,i]
lemma _c6 {w:ℕ} :
  ((Finset.univ ×ˢ Finset.univ:Finset (Fin w × Fin w)).filter (fun p=>p.1<p.2)).card=w.choose 2:=by
 rw[show w.choose 2=((Finset.univ:Finset (Fin w)).powersetCard 2).card by
  rw[Finset.card_powersetCard,Finset.card_fin]]
 refine Finset.card_bij (fun p _=>({p.1,p.2}:Finset (Fin w))) ?_ ?_ ?_
 ·intro p hp
  have e:p.1<p.2:=(mem_filter.mp hp).2;rw[Finset.mem_powersetCard];exact⟨Finset.subset_univ _,Finset.card_pair (ne_of_lt e)⟩
 ·intro p₁ hp₁ p₂ hp₂ heq
  have k:p₁.1<p₁.2:=(mem_filter.mp hp₁).2;have l:p₂.1<p₂.2:=(mem_filter.mp hp₂).2;have j:p₁.1∈({p₂.1,p₂.2}:Finset (Fin w)):=by rw[← heq];simp
  have i:p₁.2∈({p₂.1,p₂.2}:Finset (Fin w)):=by rw[← heq];simp
  simp only[mem_insert,mem_singleton] at j i
  rcases j with h | h <;> rcases i with h' | h'
  ·exact absurd (h.trans h'.symm) (ne_of_lt k)
  ·exact Prod.ext h h'
  ·exfalso;rw[h,h'] at k;exact not_lt_of_gt k l
  ·exact absurd (h.trans h'.symm) (ne_of_lt k)
 ·intro s hs
  rw[Finset.mem_powersetCard] at hs;obtain⟨a,b,hab,rfl⟩:=Finset.card_eq_two.mp hs.2;rcases lt_or_gt_of_ne hab with e | hgt
  ·exact⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_univ _⟩,e⟩,rfl⟩
  ·exact⟨(b,a),mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_univ _⟩,hgt⟩,Finset.pair_comm b a⟩
lemma _7 {p₁ p₂:ℂ} (hp₁:‖p₁‖<1) (hp₂:‖p₂‖<1) {ε:ℝ} (hε0:0<ε) (hε14:ε≤1/4) (θ:ℝ) :
  let F:=fun u:ℝ=>(_g ((ε:ℂ)*(Complex.exp (I*(u:ℂ))*p₁)) -
    _g ((ε:ℂ)*(Complex.exp (I*(u:ℂ))*p₂))) / ε
  let g:=fun u:ℝ=>(Complex.exp (I*(u:ℂ))*(p₁ - p₂)).re;let g':=fun u:ℝ=>-(Complex.exp (I*(u:ℂ))*(p₁ - p₂)).im;DifferentiableAt ℝ (fun u:ℝ=>(_g ((ε:ℂ)*(Complex.exp (I*(u:ℂ))*p₁))-1) / ε) θ ∧
  |F θ - g θ|≤8*ε∧|deriv F θ - g' θ|≤40*ε:=by
 have e:∀ p:ℂ,‖p‖<1 → DifferentiableAt ℝ (fun u:ℝ =>
   (_g ((ε:ℂ)*(Complex.exp (I*(u:ℂ))*p))-1) / ε) θ:=by
  intro p hp;have i:ContDiff ℝ ∞ (fun u:ℝ=>(ε:ℂ)*(Complex.exp (I*(u:ℂ))*p)) :=
   contDiff_const.mul ((((Complex.contDiff_exp (n:=∞) (𝕜:=ℂ)).restrict_scalars ℝ).comp
    (contDiff_const.mul ofRealCLM.contDiff)).mul contDiff_const)
  have h8:‖(ε:ℂ)*(Complex.exp (I*(θ:ℂ))*p)‖<1:=by
   rw[norm_mul,norm_real,norm_eq_abs,abs_of_pos hε0,norm_mul,mul_comm I,norm_exp_ofReal_mul_I,one_mul];nlinarith[norm_nonneg p]
  have r:0<1-‖(ε:ℂ)*(Complex.exp (I*(θ:ℂ))*p)‖^2:=by nlinarith[norm_nonneg ((ε:ℂ)*(Complex.exp (I*(θ:ℂ))*p))]
  have j:0<1-((ε:ℂ)*(Complex.exp (I*(θ:ℂ))*p)).re:=by linarith[re_le_norm ((ε:ℂ)*(Complex.exp (I*(θ:ℂ))*p))]
  have h3:ContDiff ℝ ∞ (fun u:ℝ=>‖(ε:ℂ)*(Complex.exp (I*(u:ℂ))*p)‖^2):=by
   have w:ContDiff ℝ ∞ (fun u:ℝ=>((ε:ℂ)*(Complex.exp (I*(u:ℂ))*p)).re) :=reCLM.contDiff.comp i;have v:ContDiff ℝ ∞ (fun u:ℝ=>((ε:ℂ)*(Complex.exp (I*(u:ℂ))*p)).im) :=imCLM.contDiff.comp i;have h9:(fun u:ℝ=>‖(ε:ℂ)*(Complex.exp (I*(u:ℂ))*p)‖^2) =
     fun u:ℝ=>((ε:ℂ)*(Complex.exp (I*(u:ℂ))*p)).re^2 +
          ((ε:ℂ)*(Complex.exp (I*(u:ℂ))*p)).im^2:=by
    funext u;rw[sq_norm,normSq_apply];ring
   rw[h9];exact (w.pow 2).add (v.pow 2)
  have o:DifferentiableAt ℝ (fun u:ℝ=>sqrt (1-‖(ε:ℂ)*(Complex.exp (I*(u:ℂ))*p)‖^2)) θ :=((contDiffAt_sqrt r.ne').comp θ (contDiff_const.sub h3).contDiffAt).differentiableAt (by decide);have l:DifferentiableAt ℝ (fun u:ℝ=>1-((ε:ℂ)*(Complex.exp (I*(u:ℂ))*p)).re) θ :=(contDiff_const.sub (reCLM.contDiff.comp i)).differentiable (by decide) θ;exact ((o.div l j.ne').sub_const 1).div_const ε
 refine⟨e p₁ hp₁,?_,?_⟩
 ·have h6:‖Complex.exp (I*(θ:ℂ))*p₁‖≤1:=by
   rw[norm_mul,mul_comm I,norm_exp_ofReal_mul_I,one_mul];exact hp₁.le
  have h7:‖Complex.exp (I*(θ:ℂ))*p₂‖≤1:=by rw[norm_mul,mul_comm I,norm_exp_ofReal_mul_I,one_mul];exact hp₂.le
  have h1:=_a4 hε0 hε14 h6;have h2:=_a4 hε0 hε14 h7;have h5:(_g ((ε:ℂ)*(Complex.exp (I*(θ:ℂ))*p₁)) -
     _g ((ε:ℂ)*(Complex.exp (I*(θ:ℂ))*p₂))) / ε -
     (Complex.exp (I*(θ:ℂ))*(p₁ - p₂)).re =
    ((_g ((ε:ℂ)*(Complex.exp (I*(θ:ℂ))*p₁))-1) / ε - (Complex.exp (I*(θ:ℂ))*p₁).re) -
    ((_g ((ε:ℂ)*(Complex.exp (I*(θ:ℂ))*p₂))-1) / ε -
     (Complex.exp (I*(θ:ℂ))*p₂).re):=by
   rw[mul_sub,sub_re];ring
  dsimp only;rw[h5];exact le_trans (abs_sub _ _) (by linarith)
 ·have h0:∀ p:ℂ,HasDerivAt (fun u:ℝ=>Complex.exp (I*(u:ℂ))*p)
    (I*(Complex.exp (I*(θ:ℂ))*p)) θ:=fun p=>by
   have h1:HasDerivAt (fun u:ℝ=>I*(u:ℂ)) I θ:=(by simpa using (ofRealCLM.hasDerivAt (x:=θ)).const_mul I);have h2:=h1.cexp.mul_const p;rw[show Complex.exp (I*(θ:ℂ))*I*p =I*(Complex.exp (I*(θ:ℂ))*p) by ring] at h2;exact h2
  have h1:=_6 hε0 hε14 (h0 p₁).differentiableAt (by
   rw[norm_mul,mul_comm I,norm_exp_ofReal_mul_I,one_mul];exact hp₁.le)
  have h2:=_6 hε0 hε14 (h0 p₂).differentiableAt (by
   rw[norm_mul,mul_comm I,norm_exp_ofReal_mul_I,one_mul];exact hp₂.le)
  rw[(h0 p₁).deriv] at h1;rw[(h0 p₂).deriv] at h2;have a0:‖I*(Complex.exp (I*(θ:ℂ))*p₁)‖≤1:=by rw[norm_mul,norm_I,one_mul,norm_mul,mul_comm I,norm_exp_ofReal_mul_I,one_mul];exact hp₁.le
  have h4:‖I*(Complex.exp (I*(θ:ℂ))*p₂)‖≤1:=by rw[norm_mul,norm_I,one_mul,norm_mul,mul_comm I,norm_exp_ofReal_mul_I,one_mul];exact hp₂.le
  have h1':|deriv (fun u:ℝ=>(_g ((ε:ℂ)*(Complex.exp (I*(u:ℂ))*p₁))-1) / ε) θ -
    (I*(Complex.exp (I*(θ:ℂ))*p₁)).re|≤20*ε :=
   le_trans h1 (mul_le_of_le_one_right (by positivity) a0)
  have h2':|deriv (fun u:ℝ=>(_g ((ε:ℂ)*(Complex.exp (I*(u:ℂ))*p₂))-1) / ε) θ -
    (I*(Complex.exp (I*(θ:ℂ))*p₂)).re|≤20*ε :=
   le_trans h2 (mul_le_of_le_one_right (by positivity) h4)
  have k:(fun u:ℝ=>(_g ((ε:ℂ)*(Complex.exp (I*(u:ℂ))*p₁)) -
     _g ((ε:ℂ)*(Complex.exp (I*(u:ℂ))*p₂))) / ε)=fun u:ℝ =>
    (_g ((ε:ℂ)*(Complex.exp (I*(u:ℂ))*p₁))-1) / ε -
    (_g ((ε:ℂ)*(Complex.exp (I*(u:ℂ))*p₂))-1) / ε:=by
   funext u;ring
  dsimp only;rw[k,deriv_fun_sub (e p₁ hp₁) (e p₂ hp₂)];have s:-(Complex.exp (I*(θ:ℂ))*(p₁ - p₂)).im =(I*(Complex.exp (I*(θ:ℂ))*p₁)).re -
    (I*(Complex.exp (I*(θ:ℂ))*p₂)).re:=by
   rw[mul_sub,sub_im];simp[mul_re];ring
  rw[s];have q:deriv (fun u:ℝ=>(_g ((ε:ℂ)*(Complex.exp (I*(u:ℂ))*p₁))-1) / ε) θ - deriv (fun u:ℝ=>(_g ((ε:ℂ)*(Complex.exp (I*(u:ℂ))*p₂))-1) / ε) θ - ((I*(Complex.exp (I*(θ:ℂ))*p₁)).re - (I*(Complex.exp (I*(θ:ℂ))*p₂)).re) =(deriv (fun u:ℝ=>(_g ((ε:ℂ)*(Complex.exp (I*(u:ℂ))*p₁))-1) / ε) θ - (I*(Complex.exp (I*(θ:ℂ))*p₁)).re) -
    (deriv (fun u:ℝ=>(_g ((ε:ℂ)*(Complex.exp (I*(u:ℂ))*p₂))-1) / ε) θ -
     (I*(Complex.exp (I*(θ:ℂ))*p₂)).re):=by ring
  rw[q];exact le_trans (abs_sub _ _) (by linarith)
lemma _dd {K:Knot} {w:ℕ} (R:_A K w) (j:Fin w) :StrictMonoOn (fun t=>_b 0 (lift R.L t).2) (Icc (R.a j) (R.b j)) ∨
  StrictAntiOn (fun t=>_b 0 (lift R.L t).2) (Icc (R.a j) (R.b j)):=by
 have s:∀ t∈Icc (R.a j) (R.b j),ContDiffAt ℝ ∞ (fun u=>_b 0 (lift R.L u).2) t:=fun t ht =>
  ContDiffAt.comp (g:=_b 0) (f:=fun u=>(lift R.L u).2) t
   (_x (φ₀:=0) (by simpa using R.hstrand_re j t ht))
   (contDiff_snd.comp R.smooth.2.1).contDiffAt
 have i:ContinuousOn (fun u=>_b 0 (lift R.L u).2) (Icc (R.a j) (R.b j)) :=fun t ht=>(s t ht).continuousAt.continuousWithinAt;have e:ContinuousOn (deriv (fun u=>_b 0 (lift R.L u).2)) (Icc (R.a j) (R.b j)) :=
  fun t ht=>(((s t ht).fderiv_right (m:=0) (by decide)).continuousAt.clm_apply continuousAt_const).continuousWithinAt
 rcases lt_or_gt_of_ne (R.hstrand_deriv j (R.a j) ⟨le_rfl,(R.hab j).le⟩) with hneg | hpos
 ·right
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) i fun t ht=>?_
  rw[interior_Icc] at ht;by_contra l;push Not at l
  obtain⟨r,o,k⟩:=intermediate_value_Icc ht.1.le (e.mono (Icc_subset_Icc le_rfl ht.2.le)) ⟨hneg.le,l⟩;exact R.hstrand_deriv j r ⟨o.1,le_trans o.2 ht.2.le⟩ k
 ·left
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) i fun t ht=>?_
  rw[interior_Icc] at ht;by_contra q;push Not at q
  obtain⟨r,o,k⟩:=intermediate_value_Icc' ht.1.le (e.mono (Icc_subset_Icc le_rfl ht.2.le)) ⟨q,hpos.le⟩;exact R.hstrand_deriv j r ⟨o.1,le_trans o.2 ht.2.le⟩ k
lemma _db {K:Knot} {w:ℕ} (R:_A K w) (n:ℕ) {ε δ:ℝ} (hε0:0<ε) (hε1:ε≤1) (hδ0:0<δ) {ψ:ℝ→ℝ} (hψ_shift:∀ φ,ψ (φ+2*π)=ψ φ+2*π) (hψ_aff:∀ φ∈Icc R.η (2*π - R.η),ψ φ=(π - δ)+(2*δ / (2*π - 2*R.η))*(φ - R.η)) {z:Circle} (hz:z∉⋃ j:Fin w,exp '' Ioo (R.a j) (R.b j)) :
  ∃ α∈Icc (π - δ) (π+δ),∃ r:ℝ,0<r ∧
   diagramProjection (_E R n ε hε0 hε1 ψ z)=(r*cos α,r*sin α):=by
 have l:R.η≤|Complex.arg (R.L z).val.2|:=by
  by_cases h7 : z∈⋃ j:Fin w,exp '' Icc (R.a j) (R.b j)
  ·obtain⟨j,t,ht,rfl⟩:=mem_iUnion.mp h7
   have v:t=R.a j∨t=R.b j:=by
    rcases eq_or_lt_of_le ht.1 with rfl | hgt
    ·exact Or.inl rfl
    ·rcases eq_or_lt_of_le ht.2 with rfl | hlt
     ·exact Or.inr rfl
     ·exact absurd (mem_iUnion.mpr ⟨j,⟨t,⟨hgt,hlt⟩,rfl⟩⟩:exp t∈⋃ j:Fin w,exp '' Ioo (R.a j) (R.b j)) hz
   have q:Complex.arg (lift R.L t).2=_b 0 (lift R.L t).2:=by
    have h4:=R.hstrand_re j t ht;have h9:(lift R.L t).2≠0:=R.inAxis (exp t);have h5:=_Q (φ₀:=0) (by simpa using h4);have o:Complex.exp (I*(Complex.arg (lift R.L t).2:ℂ))=phase (lift R.L t).2:=by
     rw[phase,if_neg h9,mul_comm I,eq_div_iff (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h9)),mul_comm];exact norm_mul_exp_arg_mul_I _
    obtain⟨k,hk⟩:=exp_eq_exp_iff_exists_int.mp (o.trans h5.symm);have h6:Complex.arg (lift R.L t).2=_b 0 (lift R.L t).2+(k:ℝ)*(2*π):=by
     have hc:(Complex.arg (lift R.L t).2:ℂ)*I =
       ((_b 0 (lift R.L t).2+(k:ℝ)*(2*π):ℝ):ℂ)*I:=by
      push_cast;linear_combination hk
     exact ofReal_injective (mul_right_cancel₀ I_ne_zero hc)
    have h1:=neg_pi_lt_arg (lift R.L t).2;have h2:=arg_le_pi (lift R.L t).2;have i:|_b 0 (lift R.L t).2|=R.η:=by
     rcases v with rfl | rfl <;> rcases R.hstrand_end j with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;>
      simp[ha,hb,abs_of_pos R.hη_pos]
    have a1:-R.η≤_b 0 (lift R.L t).2:=(abs_le.mp i.le).1;have a5:_b 0 (lift R.L t).2≤R.η:=(abs_le.mp i.le).2;have a2:k=0:=by
     have a3:(k:ℝ)<1:=(by nlinarith[pi_pos,R.hη_lt]);have a6:(-1:ℝ)<(k:ℝ):=(by nlinarith[pi_pos,R.hη_lt]);have a8:k<1:=(by exact_mod_cast a3);have a7:-1<k:=(by exact_mod_cast a6);omega
    simp[h6,a2]
   change R.η≤|Complex.arg (lift R.L t).2|
   rw[q];rcases v with rfl | rfl <;> rcases R.hstrand_end j with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;>
    simp[ha,hb,abs_of_pos R.hη_pos]
  ·exact (R.hout_arg z h7).le
 have h3:_d (R.L z).val.2∈Icc R.η (2*π - R.η) :=
  _3 (R.inAxis z) R.hη_pos l
 have a0:¬((R.L z).val.2.im=0∧0<(R.L z).val.2.re):=by
  rintro⟨a4,h4⟩
  have h0:Complex.arg (R.L z).val.2=0:=arg_eq_zero_iff.mpr ⟨h4.le,a4⟩;rw[h0,abs_zero] at l;linarith[R.hη_pos]
 have h5:Complex.exp (I*(_d (R.L z).val.2:ℂ))=phase (R.L z).val.2 :=
  _Z (R.inAxis z) a0
 have h8:=_5 R n hε0 hε1 hψ_shift z h5;have u:=hψ_aff _ h3;have e:0<2*π - 2*R.η:=by linarith[R.hη_lt,pi_pos]
 have s:ψ (_d (R.L z).val.2)∈Icc (π - δ) (π+δ):=by
  rw[u];have a1:0≤(2*δ / (2*π - 2*R.η))*(_d (R.L z).val.2-R.η) :=mul_nonneg (div_nonneg (by positivity) e.le) (by linarith[h3.1]);have a5:(2*δ / (2*π - 2*R.η))*(_d (R.L z).val.2-R.η)≤2*δ:=by
   have h1:_d (R.L z).val.2-R.η≤2*π - 2*R.η:=(by linarith[h3.2]);have h2:=mul_le_mul_of_nonneg_left h1 (div_nonneg (by positivity:0≤2*δ) e.le);rwa[div_mul_cancel₀ _ e.ne'] at h2
  exact⟨by linarith,by linarith⟩
 exact⟨_,s,_,h8.1,h8.2⟩
lemma _Y {x y:ℝ} (hlt:|x-y| < 2*π)
  (heq:Complex.exp (I*(x:ℂ))=Complex.exp (I*(y:ℂ))):x=y:=by
 obtain⟨k,q⟩:=exp_eq_exp_iff_exists_int.mp heq;have i:x-y=(k:ℝ)*(2*π):=by
  have s:((x-y:ℝ):ℂ)*I=((k*(2*π):ℝ):ℂ)*I:=by push_cast;linear_combination q
  exact ofReal_injective (mul_right_cancel₀ I_ne_zero s)
 rw[i,abs_mul,abs_of_pos (by positivity:(0:ℝ)<2*π)] at hlt;have e:|(k:ℝ)| < 1:=by nlinarith[pi_pos]
 have j:k=0:=by
  have o:(k:ℝ)<1:=(abs_lt.mp e).2;have r:(-1:ℝ)<(k:ℝ):=(abs_lt.mp e).1;have u:k<1:=by exact_mod_cast o
  have l:-1<k:=by exact_mod_cast r
  omega
 simp[j] at i;linarith
lemma _ck {p₁ p₂:ℂ} (hp₁:‖p₁‖<1) (hp₂:‖p₂‖<1) {ε m_d:ℝ} (hε0:0<ε) (hε14:ε≤1/4) (hm_d:0 < m_d) (hε_md:ε ≤ m_d/200) (hdist:m_d≤‖p₁ - p₂‖) (k:ℤ) {θ₁ θ₂:ℝ} (h1:|θ₁+(Complex.arg (p₁ - p₂) - π / 2)-(k:ℝ)*π| < π / 6) (h2:|θ₂+(Complex.arg (p₁ - p₂) - π / 2)-(k:ℝ)*π| < π / 6)
  (hF1:(_g ((ε:ℂ)*(Complex.exp (I*(θ₁:ℂ))*p₁)) -
      _g ((ε:ℂ)*(Complex.exp (I*(θ₁:ℂ))*p₂))) / ε=0)
  (hF2:(_g ((ε:ℂ)*(Complex.exp (I*(θ₂:ℂ))*p₁)) -
      _g ((ε:ℂ)*(Complex.exp (I*(θ₂:ℂ))*p₂))) / ε=0) :
  θ₁=θ₂:=by
 let F:ℝ→ℝ:=fun u=>(_g ((ε:ℂ)*(Complex.exp (I*(u:ℂ))*p₁)) -
   _g ((ε:ℂ)*(Complex.exp (I*(u:ℂ))*p₂))) / ε
 set o:ℝ:=Complex.arg (p₁ - p₂) - π / 2;have r:p₁ - p₂≠0:=norm_pos_iff.mp (lt_of_lt_of_le hm_d hdist);have e:∀ u:ℝ,|u+o-(k:ℝ)*π| < π / 6 → deriv F u≠0:=by
  intro u hu;have l:-(Complex.exp (I*(u:ℂ))*(p₁ - p₂)).im=-‖p₁ - p₂‖*cos (u+o):=by
   have h3:=norm_mul_exp_arg_mul_I (p₁ - p₂);have h4:Complex.exp (I*(u:ℂ))*(p₁ - p₂) =
     (‖p₁ - p₂‖:ℂ)*Complex.exp (((u+Complex.arg (p₁ - p₂):ℝ):ℂ)*I):=by
    conv_lhs=>rw[← h3]
    rw[show Complex.exp (I*(u:ℂ))*((‖p₁ - p₂‖:ℂ) *Complex.exp ((Complex.arg (p₁ - p₂):ℂ)*I)) =(‖p₁ - p₂‖:ℂ)*(Complex.exp (I*(u:ℂ)) *Complex.exp ((Complex.arg (p₁ - p₂):ℂ)*I)) by ring,← Complex.exp_add];congr 2;push_cast;ring
   rw[h4,mul_im,ofReal_re,ofReal_im,zero_mul,add_zero,exp_ofReal_mul_I_im,
     show u+Complex.arg (p₁ - p₂)=(u+o)+π / 2 by dsimp[o];ring,
     sin_add_pi_div_two];ring
  set rem:=u+o-(k:ℝ)*π;have j:1/2≤|cos (u+o)|:=by
   rw[show u+o=rem+(k:ℝ)*π by dsimp[rem];ring,cos_add_int_mul_pi,abs_mul,abs_zpow,abs_neg,abs_one,one_zpow,one_mul]
   have v:cos (π / 6)≤cos rem:=by
    rw[← cos_abs rem];exact strictAntiOn_cos.antitoneOn ⟨abs_nonneg rem,by linarith[pi_pos]⟩ ⟨by linarith[pi_pos],by linarith[pi_pos]⟩ hu.le
   have h8:(1/2:ℝ)≤cos (π / 6):=by
    rw[cos_pi_div_six];have:(1:ℝ) ≤ sqrt 3:=by rw[show (1:ℝ)=sqrt 1 by simp];exact sqrt_le_sqrt (by norm_num)
    linarith
   rw[abs_of_nonneg (by linarith)];linarith
  have h5:m_d/2≤|-(Complex.exp (I*(u:ℂ))*(p₁ - p₂)).im|:=by
   rw[l,abs_mul,abs_neg,abs_of_pos (norm_pos_iff.mpr r)]
   calc m_d/2=m_d*(1/2):=by ring
    _ ≤ ‖p₁ - p₂‖*|cos (u+o)|:=mul_le_mul hdist j (by norm_num) (norm_nonneg _)
  have w:=(_7 hp₁ hp₂ hε0 hε14 u).2.2;intro h0;dsimp only at w;rw[show deriv F u=0 from h0,zero_sub,abs_neg] at w;linarith
 have i:Continuous F:=by
  have h6:F=fun u:ℝ=>(_g ((ε:ℂ)*(Complex.exp (I*(u:ℂ))*p₁))-1) / ε -
    (_g ((ε:ℂ)*(Complex.exp (I*(u:ℂ))*p₂))-1) / ε:=by funext u;dsimp[F];ring
  rw[h6];exact continuous_iff_continuousAt.mpr fun u =>
   ((_7 hp₁ hp₂ hε0 hε14 u).1.sub (_7 hp₂ hp₁ hε0 hε14 u).1).continuousAt
 by_contra h7
 rcases lt_or_gt_of_ne h7 with hlt | hgt
 ·obtain⟨c,hc,q⟩:=exists_deriv_eq_zero hlt i.continuousOn (hF1.trans hF2.symm)
  have s:|c+o-(k:ℝ)*π| < π / 6:=by rw[abs_lt] at h1 h2 ⊢;exact⟨by linarith[hc.1,h1.1],by linarith[hc.2,h2.2]⟩
  exact e c s q
 ·obtain⟨c,hc,q⟩:=exists_deriv_eq_zero hgt i.continuousOn (hF2.trans hF1.symm)
  have s:|c+o-(k:ℝ)*π| < π / 6:=by rw[abs_lt] at h1 h2 ⊢;exact⟨by linarith[hc.1,h2.1],by linarith[hc.2,h1.2]⟩
  exact e c s q
lemma _d0 {K:Knot} {w:ℕ} (R:_A K w) (hw:2≤w) {m_d:ℝ} (hm_d_pos:0 < m_d) (hm_d_le:∀ i j:Fin w,i≠j → m_d≤‖R.p i-R.p j‖) {n:ℕ} (hn:1≤n) {ε δ:ℝ} (hε0:0<ε) (hε1:ε≤1) (hε_14:ε≤1/4) (hε_md:ε ≤ m_d/200) (hδ0:0<δ) {ψ:ℝ→ℝ}
  (hP_on_strand:∀ j,∀ t∈Ioo (R.a j) (R.b j),
   let α:=ψ (_b 0 (lift R.L t).2);let r:=_g ((ε:ℂ)*(Complex.exp (I*(((n:ℝ)*α:ℝ):ℂ))*R.p j));α∈Ioo (-(π - δ)) (π - δ)∧0<r ∧
   (diagramProjection ∘ _E R n ε hε0 hε1 ψ) (exp t)=(r*cos α,r*sin α))
  (hstrand_inj:∀ {j a b},a∈Ioo (R.a j) (R.b j) → b∈Ioo (R.a j) (R.b j) →ψ (_b 0 (lift R.L a).2)=ψ (_b 0 (lift R.L b).2) → a=b) :
  let P:Circle→ℝ × ℝ:=diagramProjection ∘ _E R n ε hε0 hε1 ψ;let U₁:Set Circle:=⋃ j:Fin w,exp '' Ioo (R.a j) (R.b j);{y:ℝ × ℝ | ∃ z₁∈U₁,∃ z₂∈U₁,z₁≠z₂∧P z₁=y∧P z₂=y}.Finite ∧
  {y:ℝ × ℝ | ∃ z₁∈U₁,∃ z₂∈U₁,z₁≠z₂∧P z₁=y∧P z₂=y}.ncard≤w.choose 2*(2*n+3):=by
 classical
 have hw_pos:0<w:=by omega
 set P:Circle→ℝ × ℝ:=diagramProjection ∘ _E R n ε hε0 hε1 ψ;set U₁:Set Circle:=⋃ j:Fin w,exp '' Ioo (R.a j) (R.b j);let pairs:Finset (Fin w × Fin w):=(Finset.univ ×ˢ Finset.univ).filter (fun p=>p.1<p.2);have a0:pairs.card=w.choose 2:=_c6;let h7:Fin w → Fin w→ℝ→ℝ:=fun i j θ =>
  (_g ((ε:ℂ)*(Complex.exp (I*(θ:ℂ))*R.p i)) -
   _g ((ε:ℂ)*(Complex.exp (I*(θ:ℂ))*R.p j))) / ε
 let a4:Fin w → Fin w→ℝ→ℝ:=fun i j θ =>
  (Complex.exp (I*(θ:ℂ))*(R.p i-R.p j)).re
 have a3:∀ i j θ,|h7 i j θ - a4 i j θ|≤8*ε :=fun i j θ=>(_7 (R.hp_norm i) (R.hp_norm j) hε0 hε_14 θ).2.1;let S1:Set (ℝ × ℝ):={y | ∃ z₁∈U₁,∃ z₂∈U₁,z₁≠z₂∧P z₁=y∧P z₂=y};let o:Fin w × Fin w→ℝ:=fun p=>Complex.arg (R.p p.1-R.p p.2) - π / 2;let l:Fin w × Fin w→ℤ:=fun p=>⌊-(n:ℝ)+o p / π - 1⌋;let B:Finset ((Fin w × Fin w) × ℤ) :=pairs.biUnion (fun p=>(Finset.Icc (l p) (l p+(2*n+2:ℤ))).image (fun k=>(p,k)));have b5:B.card≤w.choose 2*(2*n+3):=by
  calc B.card≤∑ p∈pairs,((Finset.Icc (l p) (l p+(2*n+2:ℤ))).image (fun k=>(p,k))).card :=card_biUnion_le
   _ ≤ ∑ p∈pairs,(Finset.Icc (l p) (l p+(2*n+2:ℤ))).card :=sum_le_sum fun _ _=>card_image_le
   _ = ∑ _p∈pairs,(2*n+3):=sum_congr rfl fun p _=>by rw[Int.card_Icc];omega
   _ = pairs.card*(2*n+3):=by rw[sum_const,smul_eq_mul]
   _ = w.choose 2*(2*n+3):=by rw[a0]
 have e:∀ y∈S1,∃(p:Fin w × Fin w) (k:ℤ),(p,k)∈B ∧
   ∃ α∈Ioo (-(π - δ)) (π - δ),h7 p.1 p.2 ((n:ℝ)*α)=0 ∧
    |((n:ℝ)*α+o p)-(k:ℝ)*π| < π / 6 ∧
    y=(_g ((ε:ℂ)*(Complex.exp (I*(((n:ℝ)*α:ℝ):ℂ))*R.p p.1))*cos α,
       _g ((ε:ℂ)*(Complex.exp (I*(((n:ℝ)*α:ℝ):ℂ))*R.p p.1))*sin α):=by
  intro y ⟨z₁,hz₁,z₂,hz₂,f5,hPy₁,hPy₂⟩;obtain⟨j₁,t₁,e7,rfl⟩:=mem_iUnion.mp hz₁;obtain⟨j₂,t₂,e4,rfl⟩:=mem_iUnion.mp hz₂;obtain⟨b1,f0,e3⟩:=hP_on_strand j₁ t₁ e7;obtain⟨e0,f4,d8⟩:=hP_on_strand j₂ t₂ e4;have d1:P (exp t₁)=P (exp t₂):=hPy₁.trans hPy₂.symm;rw[e3,d8,_au f0 f4] at d1;have s:ψ (_b 0 (lift R.L t₁).2)=ψ (_b 0 (lift R.L t₂).2) :=
   _Y (by rw[abs_lt];constructor <;> linarith[b1.1,b1.2,e0.1,e0.2,hδ0]) d1.2
  have c8:j₁≠j₂:=fun h=>by subst h;exact f5 (congrArg exp (hstrand_inj e7 e4 s))
  set α:=ψ (_b 0 (lift R.L t₁).2);set θ:=(n:ℝ)*α;have a5:_g ((ε:ℂ)*(Complex.exp (I*(θ:ℂ))*R.p j₁)) =
    _g ((ε:ℂ)*(Complex.exp (I*(θ:ℂ))*R.p j₂)):=by simpa[θ,α,s] using d1.1
  have c6:∃ p∈pairs,h7 p.1 p.2 θ=0 ∧
    y=(_g ((ε:ℂ)*(Complex.exp (I*(θ:ℂ))*R.p p.1))*cos α,
       _g ((ε:ℂ)*(Complex.exp (I*(θ:ℂ))*R.p p.1))*sin α):=by
   rcases lt_or_gt_of_ne c8 with hlt | hgt
   ·refine⟨(j₁,j₂),mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_univ _⟩,hlt⟩,
     by dsimp only[h7];rw[a5,sub_self,zero_div],by rw[← hPy₁,e3]⟩
   ·refine⟨(j₂,j₁),mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_univ _⟩,hgt⟩,
     by dsimp only[h7];rw[a5,sub_self,zero_div],by rw[← hPy₂,d8,← s]⟩
  obtain⟨p,hp,d6,c5⟩:=c6;have a7:p.1<p.2:=(mem_filter.mp hp).2;have c4:R.p p.1-R.p p.2≠0 :=sub_ne_zero.mpr fun h=>R.hp_re p.1 p.2 (ne_of_lt a7) (congrArg Complex.re h);have b7:a4 p.1 p.2 θ=-‖R.p p.1-R.p p.2‖*sin (θ+o p):=by
   dsimp only[a4,o];have d4:=norm_mul_exp_arg_mul_I (R.p p.1-R.p p.2);have e2:Complex.exp (I*(θ:ℂ))*(R.p p.1-R.p p.2) =
     (‖R.p p.1-R.p p.2‖:ℂ)*Complex.exp (((θ+Complex.arg (R.p p.1-R.p p.2):ℝ):ℂ)*I):=by
    conv_lhs=>rw[← d4]
    rw[show Complex.exp (I*(θ:ℂ))*((‖R.p p.1-R.p p.2‖:ℂ) *Complex.exp ((Complex.arg (R.p p.1-R.p p.2):ℂ)*I)) =(‖R.p p.1-R.p p.2‖:ℂ)*(Complex.exp (I*(θ:ℂ)) *Complex.exp ((Complex.arg (R.p p.1-R.p p.2):ℂ)*I)) by ring,← Complex.exp_add];congr 2;push_cast;ring
   rw[e2,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,exp_ofReal_mul_I_re,
     show θ+Complex.arg (R.p p.1-R.p p.2)=(θ+(Complex.arg (R.p p.1-R.p p.2) - π / 2))+π / 2 by ring,
     cos_add_pi_div_two];ring
  have u:|sin (θ+o p)| < 1/2:=by
   have a9:|a4 p.1 p.2 θ|≤8*ε:=by have:=a3 p.1 p.2 θ;rw[d6,zero_sub,abs_neg] at this;exact this
   rw[b7,abs_mul,abs_neg,abs_of_pos (norm_pos_iff.mpr c4)] at a9;have f2:m_d≤‖R.p p.1-R.p p.2‖:=hm_d_le p.1 p.2 (ne_of_lt a7);have e1:m_d*|sin (θ+o p)|≤8*ε :=le_trans (mul_le_mul_of_nonneg_right f2 (abs_nonneg _)) a9;have c0:m_d*|sin (θ+o p)| < m_d*(1/2):=(by linarith);exact lt_of_mul_lt_mul_left c0 hm_d_pos.le
  set k:ℤ:=⌊(θ+o p) / π+1/2⌋;set h9:ℝ:=(θ+o p)-(k:ℝ)*π;have h6:h9∈Icc (-(π / 2)) (π / 2):=by
   have h1:(k:ℝ)*π≤((θ+o p) / π+1/2)*π :=mul_le_mul_of_nonneg_right (Int.floor_le _) pi_pos.le;have h2:((θ+o p) / π+1/2)*π<((k:ℝ)+1)*π :=mul_lt_mul_of_pos_right (Int.lt_floor_add_one _) pi_pos;have h3:((θ+o p) / π+1/2)*π=θ+o p+π / 2:=(by field_simp[pi_pos.ne']);rw[h3] at h1 h2;exact⟨by dsimp only[h9];linarith,by dsimp only[h9];linarith⟩
  have a8:|sin h9|=|sin (θ+o p)|:=by rw[show θ+o p=h9+(k:ℝ)*π by dsimp only[h9];ring,sin_add_int_mul_pi,abs_mul,abs_zpow,abs_neg,abs_one,one_zpow,one_mul]
  have v:|h9| < π / 6:=by
   rw[← a8] at u;rw[abs_lt];constructor
   ·by_contra d7;push Not at d7
    have h1:=strictMonoOn_sin.monotoneOn h6 ⟨by linarith[pi_pos],by linarith[pi_pos]⟩ d7;rw[sin_neg,sin_pi_div_six] at h1;linarith[(abs_lt.mp u).1]
   ·by_contra e6;push Not at e6
    have h1:=strictMonoOn_sin.monotoneOn ⟨by linarith[pi_pos],by linarith[pi_pos]⟩ h6 e6;rw[sin_pi_div_six] at h1;linarith[(abs_lt.mp u).2]
  have b0:|θ| < (n:ℝ)*π:=by
   have a6:(0:ℝ)<(n:ℝ):=(by exact_mod_cast (show 0<n by omega));dsimp only[θ];rw[abs_mul,abs_of_pos a6];exact mul_lt_mul_of_pos_left (abs_lt.mpr ⟨by linarith[b1.1,hδ0],by linarith[b1.2,hδ0]⟩) a6
  have b6:k∈Finset.Icc (l p) (l p+(2*n+2:ℤ)):=by
   rw[Finset.mem_Icc];have d0:-(n:ℝ)+o p / π - 1<(k:ℝ):=by
    have h3:-(n:ℝ)*π+o p - π<(k:ℝ)*π:=by have h1:=(abs_lt.mp b0).1;have h2:=(abs_lt.mp v).2;dsimp only[h9] at h2;linarith[pi_pos]
    have h4:=(div_lt_div_iff_of_pos_right pi_pos).mpr h3;rw[mul_div_cancel_right₀ _ pi_pos.ne'] at h4;have h5:(-(n:ℝ)*π+o p - π) / π=-(n:ℝ)+o p / π - 1:=(by field_simp[pi_pos.ne']);linarith
   have e9:(k:ℝ)<(n:ℝ)+o p / π+1:=by
    have h3:(k:ℝ)*π<(n:ℝ)*π+o p+π:=by have h1:=(abs_lt.mp b0).2;have h2:=(abs_lt.mp v).1;dsimp only[h9] at h2;linarith[pi_pos]
    have h4:=(div_lt_div_iff_of_pos_right pi_pos).mpr h3;rw[mul_div_cancel_right₀ _ pi_pos.ne'] at h4;have h5:((n:ℝ)*π+o p+π) / π=(n:ℝ)+o p / π+1:=(by field_simp[pi_pos.ne']);linarith
   have e5:-(n:ℝ)+o p / π - 1<(l p:ℝ)+1:=Int.lt_floor_add_one _;have b4:(l p:ℝ)≤-(n:ℝ)+o p / π - 1:=Int.floor_le _;have d9:l p≤k:=le_of_lt (by exact_mod_cast (lt_of_le_of_lt b4 d0));have f6:k<l p+(2*n+3:ℤ):=by
    have:(k:ℝ)<((l p+(2*n+3:ℤ):ℤ):ℝ):=by push_cast;linarith
    exact_mod_cast this
   exact⟨d9,by omega⟩
  exact⟨p,k,mem_biUnion.mpr ⟨p,hp,mem_image.mpr ⟨k,b6,rfl⟩⟩,α,b1,d6,v,c5⟩
 let b3:ℝ × ℝ→(Fin w × Fin w) × ℤ:=fun y =>
  if hy:y∈S1 then ((e y hy).choose,(e y hy).choose_spec.choose) else ((⟨0,hw_pos⟩,⟨0,hw_pos⟩),0)
 have h0:MapsTo b3 S1 (B:Set ((Fin w × Fin w) × ℤ)):=fun y hy=>by
  dsimp only[b3];rw[dif_pos hy];exact (e y hy).choose_spec.choose_spec.1
 have h8:InjOn b3 S1:=fun y₁ hy₁ y₂ hy₂ heq=>by
  dsimp only[b3] at heq;rw[dif_pos hy₁,dif_pos hy₂] at heq;set p₁:=(e y₁ hy₁).choose;set k₁:=(e y₁ hy₁).choose_spec.choose;set p₂:=(e y₂ hy₂).choose;set k₂:=(e y₂ hy₂).choose_spec.choose;have c3:p₁=p₂:=congrArg Prod.fst heq;have c1:k₁=k₂:=congrArg Prod.snd heq;obtain⟨e8,α₁,-,f3,c7,b9⟩:=(e y₁ hy₁).choose_spec.choose_spec;obtain⟨f7,α₂,-,d2,a2,a1⟩:=(e y₂ hy₂).choose_spec.choose_spec;change h7 p₂.1 p₂.2 ((n:ℝ)*α₂)=0 at d2;change |(n:ℝ)*α₂+o p₂ - (k₂:ℝ)*π| < π / 6 at a2;change y₂=(_g ((ε:ℂ)*(Complex.exp (I*(((n:ℝ)*α₂:ℝ):ℂ))*R.p p₂.1))*cos α₂,
   _g ((ε:ℂ)*(Complex.exp (I*(((n:ℝ)*α₂:ℝ):ℂ))*R.p p₂.1))*sin α₂) at a1
  rw[← c3] at d2 a2 a1;rw[← c1] at a2;have b8:p₁∈pairs:=by
   obtain⟨q,hq,d3⟩:=mem_biUnion.mp e8;obtain⟨_,_,d5⟩:=mem_image.mp d3;have f1:q=p₁:=congrArg Prod.fst d5;rwa[← f1]
  have a7:p₁.1<p₁.2:=(mem_filter.mp b8).2;have c2:=_ck (R.hp_norm p₁.1) (R.hp_norm p₁.2) hε0 hε_14 hm_d_pos hε_md (hm_d_le p₁.1 p₁.2 (ne_of_lt a7)) k₁ c7 a2 f3 d2;have c9:(n:ℝ)≠0:=by exact_mod_cast (show n≠0 by omega)
  have s:α₁=α₂:=mul_left_cancel₀ c9 c2;rw[b9,a1,s]
 have b2:S1.Finite :=Set.Finite.of_finite_image (B.finite_toSet.subset h0.image_subset) h8;refine⟨b2,?_⟩
 calc S1.ncard≤(B:Set ((Fin w × Fin w) × ℤ)).ncard :=ncard_le_ncard_of_injOn b3 h0 h8 B.finite_toSet
  _ = B.card:=ncard_coe_finset B
  _ ≤ w.choose 2*(2*n+3):=b5
lemma _dj {K:Knot} {w:ℕ} (R:_A K w) (hw:2≤w) :
  ∃ ε₁:ℝ,0<ε₁∧ε₁≤1/4 ∧∀(n:ℕ),1≤n →
   ∀(ε δ:ℝ) (hε0:0<ε) (hε1:ε≤1),ε≤ε₁→0<δ→δ<π / 4 →∀(ψ:ℝ→ℝ),ContDiff ℝ ∞ ψ→(∀ φ,0<deriv ψ φ) →(∀ φ,ψ (φ+2*π)=ψ φ+2*π) →(∀ φ∈Icc R.η (2*π - R.η),ψ φ=(π - δ)+(2*δ / (2*π - 2*R.η))*(φ - R.η)) →(∀ φ∈Ioo (-R.η) R.η,ψ φ∈Ioo (-(π - δ)) (π - δ)) →
    let P:Circle→ℝ × ℝ:=diagramProjection ∘ _E R n ε hε0 hε1 ψ;let U₁:Set Circle:=⋃ j:Fin w,exp '' Ioo (R.a j) (R.b j);(∀ z₁∈U₁,∀ z₂∉U₁,P z₁≠P z₂) ∧
    (∀ t:ℝ,exp t∈U₁ → deriv (fun r=>P (exp r)) t≠0) ∧
    (∀ z₁∈U₁,∀ z₂∈U₁,∀ z₃∈U₁,P z₁=P z₂ → P z₁=P z₃ → z₁=z₂∨z₁=z₃∨z₂=z₃) ∧
    (∀ s t:ℝ,exp s∈U₁ → exp t∈U₁ → exp s≠exp t →P (exp s)=P (exp t) →
     let u:=deriv (fun r=>P (exp r)) s;let v:=deriv (fun r=>P (exp r)) t;u.1*v.2-u.2*v.1≠0) ∧
    ({y:ℝ × ℝ | ∃ z₁∈U₁,∃ z₂∈U₁,z₁≠z₂∧P z₁=y∧P z₂=y}.Finite ∧
     {y:ℝ × ℝ | ∃ z₁∈U₁,∃ z₂∈U₁,z₁≠z₂∧P z₁=y∧P z₂=y}.ncard≤w.choose 2*(2*n+3)):=by
 classical
 have hw_pos:0<w:=by omega
 let h9:Finset (Fin w × Fin w):=(Finset.univ ×ˢ Finset.univ).filter (fun p=>p.1<p.2);have b5:h9.Nonempty :=⟨(⟨0,by omega⟩,⟨1,by omega⟩),mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_univ _⟩,by show (0:ℕ)<1;omega⟩⟩
 have e2:h9.card=w.choose 2:=_c6;set m_d:ℝ:=h9.inf' b5 (fun p=>‖R.p p.1-R.p p.2‖);have c8:0 < m_d:=by
  rw[lt_inf'_iff];intro p hp;have f3:p.1<p.2:=(mem_filter.mp hp).2;exact norm_pos_iff.mpr (sub_ne_zero.mpr fun h=>R.hp_re p.1 p.2 (ne_of_lt f3) (congrArg Complex.re h))
 have b0:∀ i j:Fin w,i≠j → m_d≤‖R.p i-R.p j‖:=by
  intro i j l3;rcases lt_or_gt_of_ne l3 with f3 | hgt
  ·exact inf'_le (f:=fun p:Fin w × Fin w=>‖R.p p.1-R.p p.2‖)
    (show (i,j)∈h9 from mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_univ _⟩,f3⟩)
  ·rw[norm_sub_rev]
   exact inf'_le (f:=fun p:Fin w × Fin w=>‖R.p p.1-R.p p.2‖) (show (j,i)∈h9 from mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_univ _⟩,hgt⟩)
 let pair2:=(h9 ×ˢ h9).filter (fun q=>q.1≠q.2);set c_np:ℝ:=if h:pair2.Nonempty then pair2.inf' h (fun q=>|_t (R.p q.1.1-R.p q.1.2) (R.p q.2.1-R.p q.2.2)|) else 1;have i1:0<c_np:=by
  dsimp only[c_np];split_ifs with h
  ·rw[lt_inf'_iff];intro q hq
   have a6:=mem_filter.mp hq;have j9:=(mem_filter.mp (mem_product.mp a6.1).1).2;have l2:=(mem_filter.mp (mem_product.mp a6.1).2).2;exact abs_pos.mpr (sub_ne_zero.mpr (R.hp_nonpar q.1.1 q.1.2 q.2.1 q.2.2 j9 l2 a6.2))
  ·exact zero_lt_one
 have h7:∀ i₁ j₁ i₂ j₂:Fin w,i₁<j₁ → i₂<j₂→(i₁,j₁)≠(i₂,j₂) →
   c_np≤|_t (R.p i₁ - R.p j₁) (R.p i₂ - R.p j₂)|:=by
  intro i₁ j₁ i₂ j₂ h1 h2 g8;have a6:((i₁,j₁),(i₂,j₂))∈pair2 :=
   mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_univ _⟩,h1⟩,mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_univ _⟩,h2⟩⟩,g8⟩
  dsimp only[c_np];rw[dif_pos ⟨_,a6⟩];exact inf'_le _ a6
 set ε₁:ℝ:=min (1/4) (min (m_d/200) (c_np/64));have d9:0<ε₁:=lt_min (by norm_num) (lt_min (by positivity) (by positivity));refine⟨ε₁,d9,min_le_left _ _,?_⟩
 intro n hn ε δ hε0 hε1 hε_le hδ0 hδ ψ hψ_cd hψ_pos hψ_shift hψ_aff hψ_oo;have a9:ε≤1/4:=le_trans hε_le (min_le_left _ _);have f6:ε ≤ m_d/200:=le_trans hε_le (le_trans (min_le_right _ _) (min_le_left _ _));have l6:ε≤c_np/64:=le_trans hε_le (le_trans (min_le_right _ _) (min_le_right _ _));set j5:Knot:=_E R n ε hε0 hε1 ψ;set P:Circle→ℝ × ℝ:=diagramProjection ∘ j5;set U₁:Set Circle:=⋃ j:Fin w,exp '' Ioo (R.a j) (R.b j);have e:∀ j,∀ t∈Ioo (R.a j) (R.b j),
   let α:=ψ (_b 0 (lift R.L t).2);let r:=_g ((ε:ℂ)*(Complex.exp (I*(((n:ℝ)*α:ℝ):ℂ))*R.p j));α∈Ioo (-(π - δ)) (π - δ)∧0<r∧P (exp t)=(r*cos α,r*sin α):=by
  intro j t ht;have g1:=R.hstrand_re j t ⟨ht.1.le,ht.2.le⟩;have k6:Complex.exp (I*(_b 0 (lift R.L t).2:ℂ))=phase (R.L (exp t)).val.2 :=
   _Q (φ₀:=0) (by simpa using g1)
  have f9:=_5 R n hε0 hε1 hψ_shift (exp t) k6;have k1:(R.L (exp t)).val.1=R.p j:=R.hstrand_const j t ⟨ht.1.le,ht.2.le⟩;rw[k1] at f9;exact⟨hψ_oo _ (abs_lt.mp (R.hstrand_range j t ht)),f9.1,f9.2⟩
 let h5:Fin w → Fin w→ℝ→ℝ:=fun i j θ =>
  (_g ((ε:ℂ)*(Complex.exp (I*(θ:ℂ))*R.p i)) -
   _g ((ε:ℂ)*(Complex.exp (I*(θ:ℂ))*R.p j))) / ε
 let h6:Fin w → Fin w→ℝ→ℝ:=fun i j θ =>
  (Complex.exp (I*(θ:ℂ))*(R.p i-R.p j)).re
 let a2:Fin w → Fin w→ℝ→ℝ:=fun i j θ =>
  -(Complex.exp (I*(θ:ℂ))*(R.p i-R.p j)).im
 have a0:∀ i θ,DifferentiableAt ℝ (fun u:ℝ =>
   (_g ((ε:ℂ)*(Complex.exp (I*(u:ℂ))*R.p i))-1) / ε) θ :=
  fun i θ=>(_7 (R.hp_norm i) (R.hp_norm i) hε0 a9 θ).1
 have h8:∀ i j θ,|h5 i j θ - h6 i j θ|≤8*ε :=fun i j θ=>(_7 (R.hp_norm i) (R.hp_norm j) hε0 a9 θ).2.1;have a1:∀ i j θ,|deriv (h5 i j) θ - a2 i j θ|≤40*ε :=fun i j θ=>(_7 (R.hp_norm i) (R.hp_norm j) hε0 a9 θ).2.2;have c6:Function.Injective ψ:=(strictMono_of_deriv_pos hψ_pos).injective;have l:∀ {j a b},a∈Ioo (R.a j) (R.b j) → b∈Ioo (R.a j) (R.b j) →
   ψ (_b 0 (lift R.L a).2)=ψ (_b 0 (lift R.L b).2) → a=b:=by
  intro j a b ha hb a4;rcases _dd R j with hm | ha'
  ·exact hm.injOn ⟨ha.1.le,ha.2.le⟩ ⟨hb.1.le,hb.2.le⟩ (c6 a4)
  ·exact ha'.injOn ⟨ha.1.le,ha.2.le⟩ ⟨hb.1.le,hb.2.le⟩ (c6 a4)
 refine⟨?_,?_,?_,?_,?_⟩
 ·
  intro z₁ hz₁ z₂ hz₂ a4;obtain⟨j,t,ht,rfl⟩:=mem_iUnion.mp hz₁;obtain⟨a5,b4,d1⟩:=e j t ht;obtain⟨α₂,b1,r₂,d8,c9⟩:=_db R n hε0 hε1 hδ0 hψ_shift hψ_aff hz₂;change P z₂=_ at c9;rw[d1,c9,_au b4 d8] at a4;obtain⟨k,hk⟩:=exp_eq_exp_iff_exists_int.mp a4.2;have l4:ψ (_b 0 (lift R.L t).2) - α₂=(k:ℝ)*(2*π):=by
   have hc:((ψ (_b 0 (lift R.L t).2) - α₂:ℝ):ℂ)*I =
     ((k*(2*π):ℝ):ℂ)*I:=by push_cast;linear_combination hk
   exact ofReal_injective (mul_right_cancel₀ I_ne_zero hc)
  have k2:(-1:ℝ)<(k:ℝ):=by nlinarith[pi_pos,a5.1,b1.2]
  have l5:(k:ℝ)<0:=by nlinarith[pi_pos,a5.2,b1.1]
  have l9:-1<k:=by exact_mod_cast k2
  have l8:k<0:=by exact_mod_cast l5
  omega
 ·
  intro t ht;obtain⟨j,s,hs,l0⟩:=mem_iUnion.mp ht;obtain⟨m,hm⟩:=_O (show exp t∈exp '' Ioo (R.a j) (R.b j) from ⟨s,hs,l0⟩);set c:=(m:ℝ)*(2*π);set u:=t+c;let h4:ℝ→ℝ:=fun r=>ψ (_b 0 (lift R.L (r+c)).2);let a3:ℝ→ℝ:=fun r=>_g ((ε:ℂ)*(Complex.exp (I*(((n:ℝ)*h4 r:ℝ):ℂ))*R.p j));have l1:(fun r=>P (exp r)) =ᶠ[nhds t] (fun r=>(a3 r*cos (h4 r),a3 r*sin (h4 r))):=by
   filter_upwards [(isOpen_Ioo.preimage (continuous_id.add continuous_const)).mem_nhds hm] with r hr
   rw[← _q r m];exact (e j (r+c) hr).2.2
  have d3:DifferentiableAt ℝ (fun r=>_b 0 (lift R.L (r+c)).2) t :=
   (ContDiffAt.comp (g:=_b 0) (f:=fun r=>(lift R.L (r+c)).2) t
    (_x (φ₀:=0) (by simpa using R.hstrand_re j u ⟨hm.1.le,hm.2.le⟩))
    ((contDiff_snd.comp R.smooth.2.1).comp (contDiff_id.add contDiff_const)).contDiffAt).differentiableAt (by decide)
  have d7:DifferentiableAt ℝ h4 t:=(hψ_cd.differentiable (by decide) _).comp t d3;have g2:DifferentiableAt ℝ a3 t:=by
   have h1:a3=fun r=>ε*((_g ((ε:ℂ)*(Complex.exp (I*(((n:ℝ)*h4 r:ℝ):ℂ))*R.p j))-1) / ε)+1:=by funext r;dsimp only[a3];field_simp[hε0.ne'];ring
   rw[h1];exact (((a0 j ((n:ℝ)*h4 t)).comp t (d7.const_mul (n:ℝ))).const_mul ε).add_const 1
  rw[l1.deriv_eq,_a0 g2 d7];have b7:deriv h4 t≠0:=by
   have hd:HasDerivAt h4 (deriv ψ (_b 0 (lift R.L u).2)*deriv (fun r=>_b 0 (lift R.L (r+c)).2) t) t :=((hψ_cd.differentiable (by decide) _).hasDerivAt).comp t d3.hasDerivAt;rw[hd.deriv,deriv_comp_add_const (fun r=>_b 0 (lift R.L r).2) c t];exact mul_ne_zero (hψ_pos _).ne' (R.hstrand_deriv j u ⟨hm.1.le,hm.2.le⟩)
  have e5:0<a3 t:=(e j u hm).2.1;intro h0;have h1:=congrArg Prod.fst h0;have h2:=congrArg Prod.snd h0;simp only[fst_zero,snd_zero] at h1 h2
  have b8:-sin (h4 t)*(deriv a3 t*cos (h4 t)-a3 t*deriv h4 t*sin (h4 t)) +cos (h4 t)*(deriv a3 t*sin (h4 t)+a3 t*deriv h4 t*cos (h4 t)) =
    a3 t*deriv h4 t:=by
   linear_combination (a3 t*deriv h4 t)*sin_sq_add_cos_sq (h4 t)
  rw[h1,h2] at b8;simp only[mul_zero,add_zero] at b8
  exact mul_ne_zero e5.ne' b7 b8.symm
 ·
  intro z₁ hz₁ z₂ hz₂ z₃ hz₃ i0 g3;by_contra f1;push Not at f1;obtain⟨f8,g0,g5⟩:=f1;obtain⟨j₁,t₁,g9,rfl⟩:=mem_iUnion.mp hz₁;obtain⟨j₂,t₂,g7,rfl⟩:=mem_iUnion.mp hz₂;obtain⟨j₃,t₃,f4,rfl⟩:=mem_iUnion.mp hz₃;obtain⟨a5,b4,d1⟩:=e j₁ t₁ g9;obtain⟨b1,d8,c9⟩:=e j₂ t₂ g7;obtain⟨i8,j8,k5⟩:=e j₃ t₃ f4;rw[d1,c9,_au b4 d8] at i0;rw[d1,k5,_au b4 j8] at g3;have d6:ψ (_b 0 (lift R.L t₁).2)=ψ (_b 0 (lift R.L t₂).2) :=
   _Y (by rw[abs_lt];constructor <;> linarith[a5.1,a5.2,b1.1,b1.2,hδ0]) i0.2
  have d5:ψ (_b 0 (lift R.L t₁).2)=ψ (_b 0 (lift R.L t₃).2) :=
   _Y (by rw[abs_lt];constructor <;> linarith[a5.1,a5.2,i8.1,i8.2,hδ0]) g3.2
  have f0:j₁≠j₂:=fun h=>by subst h;exact f8 (congrArg exp (l g9 g7 d6))
  have e9:j₁≠j₃:=fun h=>by subst h;exact g0 (congrArg exp (l g9 f4 d5))
  have f2:j₂≠j₃:=fun h=>by subst h;exact g5 (congrArg exp (l g7 f4 (d6.symm.trans d5)))
  set θ:ℝ:=(n:ℝ)*ψ (_b 0 (lift R.L t₁).2);have i9:h5 j₁ j₂ θ=0:=by
   have hr:_g ((ε:ℂ)*(Complex.exp (I*(θ:ℂ))*R.p j₁)) =
     _g ((ε:ℂ)*(Complex.exp (I*(θ:ℂ))*R.p j₂)):=by simpa[θ,d6] using i0.1
   dsimp only[h5];rw[hr,sub_self,zero_div]
  have j0:h5 j₁ j₃ θ=0:=by
   have hr:_g ((ε:ℂ)*(Complex.exp (I*(θ:ℂ))*R.p j₁)) =
     _g ((ε:ℂ)*(Complex.exp (I*(θ:ℂ))*R.p j₃)):=by simpa[θ,d5] using g3.1
   dsimp only[h5];rw[hr,sub_self,zero_div]
  have i4:|h6 j₁ j₂ θ|≤8*ε:=by have:=h8 j₁ j₂ θ;rw[i9,zero_sub,abs_neg] at this;exact this
  have j1:|h6 j₁ j₃ θ|≤8*ε:=by have:=h8 j₁ j₃ θ;rw[j0,zero_sub,abs_neg] at this;exact this
  set d₁:=R.p j₁ - R.p j₂;set d₂:=R.p j₁ - R.p j₃;have i7:_t (Complex.exp (I*(θ:ℂ))*d₁) (Complex.exp (I*(θ:ℂ))*d₂)=_t d₁ d₂:=by
   unfold _t;have g1:(Complex.exp (I*(θ:ℂ))).re=cos θ:=(by rw[mul_comm I,exp_ofReal_mul_I_re]);have k9:(Complex.exp (I*(θ:ℂ))).im=sin θ:=(by rw[mul_comm I,exp_ofReal_mul_I_im]);simp only[mul_re,mul_im,g1,k9]
   linear_combination (d₁.re*d₂.im-d₁.im*d₂.re)*sin_sq_add_cos_sq θ
  have e8:‖d₁‖≤2:=by have:=norm_sub_le (R.p j₁) (R.p j₂);linarith[R.hp_norm j₁,R.hp_norm j₂]
  have e1:‖d₂‖≤2:=by have:=norm_sub_le (R.p j₁) (R.p j₃);linarith[R.hp_norm j₁,R.hp_norm j₃]
  have j4:|_t d₁ d₂|≤32*ε:=by
   rw[← i7];unfold _t;have h1:|(Complex.exp (I*(θ:ℂ))*d₁).re*(Complex.exp (I*(θ:ℂ))*d₂).im|≤16*ε:=by
    rw[abs_mul];have hi:|(Complex.exp (I*(θ:ℂ))*d₂).im|≤2 :=le_trans (abs_im_le_norm _) (by rw[norm_mul,mul_comm I,norm_exp_ofReal_mul_I,one_mul];exact e1)
    exact le_trans (mul_le_mul i4 hi (abs_nonneg _) (by positivity)) (by linarith)
   have h2:|(Complex.exp (I*(θ:ℂ))*d₁).im*(Complex.exp (I*(θ:ℂ))*d₂).re|≤16*ε:=by
    rw[abs_mul];have hi:|(Complex.exp (I*(θ:ℂ))*d₁).im|≤2 :=le_trans (abs_im_le_norm _) (by rw[norm_mul,mul_comm I,norm_exp_ofReal_mul_I,one_mul];exact e8)
    exact le_trans (mul_le_mul hi j1 (abs_nonneg _) (by positivity)) (by linarith)
   exact le_trans (abs_sub _ _) (by linarith)
  have j2:c_np≤|_t d₁ d₂|:=by
   have c0:∀ u v:ℂ,|_t (-u) v|=|_t u v|∧|_t u (-v)|=|_t u v|:=fun u v=>by
    constructor <;> (unfold _t;simp;rw[← abs_neg];congr 1;ring)
   rcases lt_or_gt_of_ne f0 with h12' | h12' <;> rcases lt_or_gt_of_ne e9 with h13' | h13'
   ·exact h7 j₁ j₂ j₁ j₃ h12' h13' (fun h=>f2 (congrArg Prod.snd h))
   ·rw[show d₂=-(R.p j₃ - R.p j₁) by ring,(c0 _ _).2]
    exact h7 j₁ j₂ j₃ j₁ h12' h13' (fun h=>e9 (congrArg Prod.fst h))
   ·rw[show d₁=-(R.p j₂ - R.p j₁) by ring,(c0 _ _).1]
    exact h7 j₂ j₁ j₁ j₃ h12' h13' (fun h=>f0 (congrArg Prod.fst h).symm)
   ·rw[show d₁=-(R.p j₂ - R.p j₁) by ring,show d₂=-(R.p j₃ - R.p j₁) by ring,(c0 _ _).1,(c0 _ _).2]
    exact h7 j₂ j₁ j₃ j₁ h12' h13' (fun h=>f2 (congrArg Prod.fst h))
  linarith
 ·
  intro s t hs ht g8 a4;obtain⟨j₁,s',k7,i3⟩:=mem_iUnion.mp hs;obtain⟨j₂,t',j7,i6⟩:=mem_iUnion.mp ht;obtain⟨m₁,b3⟩:=_O (show exp s∈exp '' Ioo (R.a j₁) (R.b j₁) from ⟨s',k7,i3⟩);obtain⟨m₂,b6⟩:=_O (show exp t∈exp '' Ioo (R.a j₂) (R.b j₂) from ⟨t',j7,i6⟩);set c₁:=(m₁:ℝ)*(2*π);set c₂:=(m₂:ℝ)*(2*π);set u₁:=s+c₁;set u₂:=t+c₂;have d2:exp u₁=exp s:=_q s m₁;have e0:exp u₂=exp t:=_q t m₂;obtain⟨a5,b4,d1⟩:=e j₁ u₁ b3;obtain⟨b1,d8,c9⟩:=e j₂ u₂ b6;rw[← d2,← e0,d1,c9,_au b4 d8] at a4;have a7:ψ (_b 0 (lift R.L u₁).2)=ψ (_b 0 (lift R.L u₂).2) :=
   _Y (by rw[abs_lt];constructor <;> linarith[a5.1,a5.2,b1.1,b1.2,hδ0]) a4.2
  have g4:j₁≠j₂:=fun h=>by
   subst h;exact g8 (d2.symm.trans ((congrArg exp (l b3 b6 a7)).trans e0))
  let h3:ℝ→ℝ:=fun r=>ψ (_b 0 (lift R.L (r+c₁)).2);let b2:ℝ→ℝ:=fun r=>_g ((ε:ℂ)*(Complex.exp (I*(((n:ℝ)*h3 r:ℝ):ℂ))*R.p j₁));let o:ℝ→ℝ:=fun r=>ψ (_b 0 (lift R.L (r+c₂)).2);let a8:ℝ→ℝ:=fun r=>_g ((ε:ℂ)*(Complex.exp (I*(((n:ℝ)*o r:ℝ):ℂ))*R.p j₂));have i2:(fun r=>P (exp r)) =ᶠ[nhds s] (fun r=>(b2 r*cos (h3 r),b2 r*sin (h3 r))):=by
   filter_upwards [(isOpen_Ioo.preimage (continuous_id.add continuous_const)).mem_nhds b3] with r hr
   rw[← _q r m₁];exact (e j₁ (r+c₁) hr).2.2
  have i5:(fun r=>P (exp r)) =ᶠ[nhds t] (fun r=>(a8 r*cos (o r),a8 r*sin (o r))):=by
   filter_upwards [(isOpen_Ioo.preimage (continuous_id.add continuous_const)).mem_nhds b6] with r hr
   rw[← _q r m₂];exact (e j₂ (r+c₂) hr).2.2
  have c1:DifferentiableAt ℝ (fun r=>_b 0 (lift R.L (r+c₁)).2) s :=
   (ContDiffAt.comp (g:=_b 0) (f:=fun r=>(lift R.L (r+c₁)).2) s
    (_x (φ₀:=0) (by simpa using R.hstrand_re j₁ u₁ ⟨b3.1.le,b3.2.le⟩))
    ((contDiff_snd.comp R.smooth.2.1).comp (contDiff_id.add contDiff_const)).contDiffAt).differentiableAt (by decide)
  have c4:DifferentiableAt ℝ (fun r=>_b 0 (lift R.L (r+c₂)).2) t :=
   (ContDiffAt.comp (g:=_b 0) (f:=fun r=>(lift R.L (r+c₂)).2) t
    (_x (φ₀:=0) (by simpa using R.hstrand_re j₂ u₂ ⟨b6.1.le,b6.2.le⟩))
    ((contDiff_snd.comp R.smooth.2.1).comp (contDiff_id.add contDiff_const)).contDiffAt).differentiableAt (by decide)
  have c3:DifferentiableAt ℝ h3 s:=(hψ_cd.differentiable (by decide) _).comp s c1;have c2:DifferentiableAt ℝ o t:=(hψ_cd.differentiable (by decide) _).comp t c4;set θ:ℝ:=(n:ℝ)*h3 s;have k4:(n:ℝ)*o t=θ:=by dsimp only[θ,h3,o];rw[a7]
  have c7:∀(k:Fin w) (αf:ℝ→ℝ) (x:ℝ),DifferentiableAt ℝ αf x →
    HasDerivAt (fun r=>_g ((ε:ℂ)*(Complex.exp (I*(((n:ℝ)*αf r:ℝ):ℂ))*R.p k)))
     (ε*deriv (fun u:ℝ=>(_g ((ε:ℂ)*(Complex.exp (I*(u:ℂ))*R.p k))-1) / ε) ((n:ℝ)*αf x) *
      ((n:ℝ)*deriv αf x)) x:=by
   intro k αf x f7;have h1:(fun r=>_g ((ε:ℂ)*(Complex.exp (I*(((n:ℝ)*αf r:ℝ):ℂ))*R.p k))) =
     fun r=>ε*((_g ((ε:ℂ)*(Complex.exp (I*(((n:ℝ)*αf r:ℝ):ℂ))*R.p k))-1) / ε)+1:=by
    funext r;field_simp[hε0.ne'];ring
   rw[h1];have h2:=((a0 k ((n:ℝ)*αf x)).hasDerivAt.comp x (f7.hasDerivAt.const_mul (n:ℝ))).const_mul ε |>.add_const 1;rw[← mul_assoc] at h2;exact h2
  have c5:=c7 j₁ h3 s c3;have b9:=c7 j₂ o t c2;dsimp only;rw[i2.deriv_eq,i5.deriv_eq,
    _a0 c5.differentiableAt c3,
    _a0 b9.differentiableAt c2]
  have g6:b2 s=a8 t:=a4.1;have hα_eq':h3 s=o t:=a7;have d4 :(deriv b2 s*cos (h3 s)-b2 s*deriv h3 s*sin (h3 s)) *(deriv a8 t*sin (o t)+a8 t*deriv o t*cos (o t)) - (deriv b2 s*sin (h3 s)+b2 s*deriv h3 s*cos (h3 s)) *(deriv a8 t*cos (o t)-a8 t*deriv o t*sin (o t)) =
    b2 s*deriv h3 s*deriv o t*(n:ℝ)*ε*deriv (h5 j₁ j₂) θ:=by
   rw[g6,hα_eq',c5.deriv,b9.deriv,k4];have d0:h5 j₁ j₂=fun u:ℝ =>
     (_g ((ε:ℂ)*(Complex.exp (I*(u:ℂ))*R.p j₁))-1) / ε -
     (_g ((ε:ℂ)*(Complex.exp (I*(u:ℂ))*R.p j₂))-1) / ε:=by
    funext u;dsimp only[h5];ring
   rw[d0,deriv_fun_sub (a0 j₁ θ) (a0 j₂ θ)];have k3:=sin_sq_add_cos_sq (o t);change (ε*deriv (fun u:ℝ=>(_g ((ε:ℂ)*(Complex.exp (I*(u:ℂ))*R.p j₁))-1) / ε) θ *((n:ℝ)*deriv h3 s)*cos (o t)-a8 t*deriv h3 s*sin (o t))*_-_=_;linear_combination (a8 t*deriv h3 s*deriv o t*(n:ℝ)*ε *(deriv (fun u:ℝ=>(_g ((ε:ℂ)*(Complex.exp (I*(u:ℂ))*R.p j₁))-1) / ε) θ - deriv (fun u:ℝ=>(_g ((ε:ℂ)*(Complex.exp (I*(u:ℂ))*R.p j₂))-1) / ε) θ))*k3
  rw[d4];have e3:deriv h3 s≠0:=by
   have hd:HasDerivAt h3 (deriv ψ (_b 0 (lift R.L u₁).2)*deriv (fun r=>_b 0 (lift R.L (r+c₁)).2) s) s :=((hψ_cd.differentiable (by decide) _).hasDerivAt).comp s c1.hasDerivAt;rw[hd.deriv,deriv_comp_add_const (fun r=>_b 0 (lift R.L r).2) c₁ s];exact mul_ne_zero (hψ_pos _).ne' (R.hstrand_deriv j₁ u₁ ⟨b3.1.le,b3.2.le⟩)
  have e7:deriv o t≠0:=by
   have hd:HasDerivAt o (deriv ψ (_b 0 (lift R.L u₂).2)*deriv (fun r=>_b 0 (lift R.L (r+c₂)).2) t) t :=((hψ_cd.differentiable (by decide) _).hasDerivAt).comp t c4.hasDerivAt;rw[hd.deriv,deriv_comp_add_const (fun r=>_b 0 (lift R.L r).2) c₂ t];exact mul_ne_zero (hψ_pos _).ne' (R.hstrand_deriv j₂ u₂ ⟨b6.1.le,b6.2.le⟩)
  have e4:deriv (h5 j₁ j₂) θ≠0:=by
   have k0:h5 j₁ j₂ θ=0:=by
    have hr:_g ((ε:ℂ)*(Complex.exp (I*(θ:ℂ))*R.p j₁)) =
      _g ((ε:ℂ)*(Complex.exp (I*(θ:ℂ))*R.p j₂)):=by
     simpa[θ,h3,u₁,a7] using a4.1
    dsimp only[h5];rw[hr,sub_self,zero_div]
   have j6:|h6 j₁ j₂ θ|≤8*ε:=by have:=h8 j₁ j₂ θ;rw[k0,zero_sub,abs_neg] at this;exact this
   have f5:h6 j₁ j₂ θ^2+a2 j₁ j₂ θ^2=‖R.p j₁ - R.p j₂‖^2:=by
    dsimp only[h6,a2];have h1:(Complex.exp (I*(θ:ℂ))*(R.p j₁ - R.p j₂)).re^2 +(-(Complex.exp (I*(θ:ℂ))*(R.p j₁ - R.p j₂)).im)^2 =
      ‖Complex.exp (I*(θ:ℂ))*(R.p j₁ - R.p j₂)‖^2:=by
     rw[sq_norm,normSq_apply];ring
    rw[h1,norm_mul,mul_comm I,norm_exp_ofReal_mul_I,one_mul]
   have k8:m_d≤‖R.p j₁ - R.p j₂‖:=b0 j₁ j₂ g4;have j3:m_d/2≤|a2 j₁ j₂ θ|:=by
    have h1:h6 j₁ j₂ θ^2≤(m_d/2)^2:=by
     have ha:|h6 j₁ j₂ θ| ≤ m_d/2:=by linarith
     calc h6 j₁ j₂ θ^2=|h6 j₁ j₂ θ|^2:=(sq_abs _).symm
      _ ≤ (m_d/2)^2:=sq_le_sq' (by linarith[abs_nonneg (h6 j₁ j₂ θ)]) ha
    have h2:(m_d/2)^2≤|a2 j₁ j₂ θ|^2:=by
     rw[sq_abs];have l7:m_d^2≤‖R.p j₁ - R.p j₂‖^2:=sq_le_sq' (by linarith) k8;have hq:(m_d/2)^2=m_d^2/4:=(by ring);linarith[f5,hq,sq_nonneg m_d]
    nlinarith[abs_nonneg (a2 j₁ j₂ θ)]
   have f7:=a1 j₁ j₂ θ;intro h0;rw[h0,zero_sub,abs_neg] at f7;linarith
  have e6:(0:ℝ)<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero b4.ne' e3) e7) e6.ne') hε0.ne') e4
 ·
  exact _d0 R hw c8 b0 hn hε0 hε1 a9 f6 hδ0 e l
lemma _do (u v:ℝ × ℝ) (ds dt:ℝ) :
  |u.1*v.2-u.2*v.1| * max |ds| |dt|≤2*(‖u‖+‖v‖+1)*‖ds•u-dt•v‖:=by
 set w:ℝ × ℝ:=ds•u-dt•v;have k:|w.1|≤‖w‖:=by simpa[norm_eq_abs] using norm_fst_le w
 have l:|w.2|≤‖w‖:=by simpa[norm_eq_abs] using norm_snd_le w
 have r:|u.1|≤‖u‖:=by simpa[norm_eq_abs] using norm_fst_le u
 have s:|u.2|≤‖u‖:=by simpa[norm_eq_abs] using norm_snd_le u
 have q:|v.1|≤‖v‖:=by simpa[norm_eq_abs] using norm_fst_le v
 have o:|v.2|≤‖v‖:=by simpa[norm_eq_abs] using norm_snd_le v
 have i:w.1*v.2-w.2*v.1=ds*(u.1*v.2-u.2*v.1):=by dsimp only[w];simp only[fst_sub,snd_sub,smul_fst,smul_snd,smul_eq_mul];ring
 have j:u.1*w.2-u.2*w.1=-dt*(u.1*v.2-u.2*v.1):=by dsimp only[w];simp only[fst_sub,snd_sub,smul_fst,smul_snd,smul_eq_mul];ring
 have h1:|u.1*v.2-u.2*v.1| * |ds|≤2*(‖u‖+‖v‖+1)*‖w‖:=by
  rw[mul_comm,← abs_mul,← i];have ha:|w.1*v.2|≤‖w‖*‖v‖:=by rw[abs_mul];exact mul_le_mul k o (abs_nonneg _) (norm_nonneg _)
  have hb:|w.2*v.1|≤‖w‖*‖v‖:=by rw[abs_mul];exact mul_le_mul l q (abs_nonneg _) (norm_nonneg _)
  have e:|w.1*v.2-w.2*v.1|≤2*‖v‖*‖w‖:=le_trans (abs_sub _ _) (by linarith);exact le_trans e (mul_le_mul_of_nonneg_right (by linarith[norm_nonneg u]) (norm_nonneg w))
 have h2:|u.1*v.2-u.2*v.1| * |dt|≤2*(‖u‖+‖v‖+1)*‖w‖:=by
  rw[mul_comm,← abs_neg dt,← abs_mul,← j];have ha:|u.1*w.2|≤‖u‖*‖w‖:=by rw[abs_mul];exact mul_le_mul r l (abs_nonneg _) (norm_nonneg _)
  have hb:|u.2*w.1|≤‖u‖*‖w‖:=by rw[abs_mul];exact mul_le_mul s k (abs_nonneg _) (norm_nonneg _)
  have e:|u.1*w.2-u.2*w.1|≤2*‖u‖*‖w‖:=le_trans (abs_sub _ _) (by linarith);exact le_trans e (mul_le_mul_of_nonneg_right (by linarith[norm_nonneg v]) (norm_nonneg w))
 rw[mul_max_of_nonneg _ _ (abs_nonneg _)];exact max_le h1 h2
lemma _d3 {G₁ G₂:ℝ→ℝ × ℝ} {u₀ v₀:ℝ × ℝ} {s₀ t₀ r₀ c₀:ℝ} (hc₀:0<c₀) (hlin:∀ ds dt:ℝ,c₀*max |ds| |dt|≤‖ds•u₀ - dt•v₀‖) {I₁ I₂:Set ℝ} (hI₁:Convex ℝ I₁) (hI₂:Convex ℝ I₂) (hG₁:∀ r∈I₁∩Icc (s₀ - r₀) (s₀+r₀),DifferentiableAt ℝ G₁ r∧‖deriv G₁ r-u₀‖≤c₀ / 4) (hG₂:∀ r∈I₂∩Icc (t₀ - r₀) (t₀+r₀),DifferentiableAt ℝ G₂ r∧‖deriv G₂ r-v₀‖≤c₀ / 4) {s₁ s₂ t₁ t₂:ℝ} (hs₁:s₁∈I₁∩Icc (s₀ - r₀) (s₀+r₀)) (hs₂:s₂∈I₁∩Icc (s₀ - r₀) (s₀+r₀)) (ht₁:t₁∈I₂∩Icc (t₀ - r₀) (t₀+r₀)) (ht₂:t₂∈I₂∩Icc (t₀ - r₀) (t₀+r₀))
  (heq1:G₁ s₁=G₂ t₁) (heq2:G₁ s₂=G₂ t₂):s₁=s₂∧t₁=t₂:=by
 have i:∀ {G:ℝ→ℝ × ℝ} {u:ℝ × ℝ} {S:Set ℝ},Convex ℝ S →(∀ r∈S,DifferentiableAt ℝ G r∧‖deriv G r-u‖≤c₀ / 4) →
   ∀ x∈S,∀ y∈S,‖(G y-G x)-(y-x)•u‖≤(c₀ / 4)*|y-x|:=by
  intro G u S hS hG x hx y hy;let h:ℝ→ℝ × ℝ:=fun r=>G r-r•u;have q:∀ r∈S,HasDerivWithinAt h (deriv G r-u) S r:=fun r hr=>by
   have v:=(hG r hr).1.hasDerivAt;have h2:HasDerivAt (fun r:ℝ=>r•u) ((1:ℝ)•u) r:=(hasDerivAt_id r).smul_const u;simpa[h,one_smul] using (v.fun_sub h2).hasDerivWithinAt
  have hb:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le q (fun r hr=>(hG r hr).2) hS hx hy;have o:h y-h x=(G y-G x)-(y-x)•u:=by dsimp only[h];rw[sub_smul];abel
  simpa[o,norm_eq_abs] using hb
 have h4:=i (hI₁.inter (convex_Icc _ _)) hG₁ s₁ hs₁ s₂ hs₂;have h5:=i (hI₂.inter (convex_Icc _ _)) hG₂ t₁ ht₁ t₂ ht₂;have j:(s₂ - s₁)•u₀ - (t₂ - t₁)•v₀ =
   ((G₂ t₂ - G₂ t₁)-(t₂ - t₁)•v₀)-((G₁ s₂ - G₁ s₁)-(s₂ - s₁)•u₀):=by
  rw[heq1,heq2];abel
 have s:‖(s₂ - s₁)•u₀ - (t₂ - t₁)•v₀‖≤(c₀ / 2)*max |s₂ - s₁| |t₂ - t₁|:=by
  rw[j];have v:=norm_sub_le ((G₂ t₂ - G₂ t₁)-(t₂ - t₁)•v₀) ((G₁ s₂ - G₁ s₁)-(s₂ - s₁)•u₀);have h3:|s₂ - s₁| ≤ max |s₂ - s₁| |t₂ - t₁|:=le_max_left _ _;have w:|t₂ - t₁| ≤ max |s₂ - s₁| |t₂ - t₁|:=le_max_right _ _;nlinarith
 have h0:=hlin (s₂ - s₁) (t₂ - t₁);have e:max |s₂ - s₁| |t₂ - t₁|=0:=by nlinarith[le_max_left |s₂ - s₁| |t₂ - t₁|,abs_nonneg (s₂ - s₁)]
 have k:|s₂ - s₁|=0:=le_antisymm (e▸le_max_left _ _) (abs_nonneg _);have l:|t₂ - t₁|=0:=le_antisymm (e▸le_max_right _ _) (abs_nonneg _);exact⟨(sub_eq_zero.mp (abs_eq_zero.mp k)).symm,(sub_eq_zero.mp (abs_eq_zero.mp l)).symm⟩
lemma _ak {G:ℝ→ℝ × ℝ} {u₀:ℝ × ℝ} {m₁:ℝ} (hm₁:0 < m₁) (hu₀:m₁≤‖u₀‖) {a b:ℝ} (hab:a≤b) (hG:∀ r∈Icc a b,DifferentiableAt ℝ G r∧‖deriv G r-u₀‖ ≤ m₁ / 2)
  (heq:G a=G b):a=b:=by
 let h:ℝ→ℝ × ℝ:=fun r=>G r-r•u₀;have i:∀ r∈Icc a b,HasDerivWithinAt h (deriv G r-u₀) (Icc a b) r:=fun r hr=>by
  have l:=(hG r hr).1.hasDerivAt;have o:HasDerivAt (fun r:ℝ=>r•u₀) ((1:ℝ)•u₀) r:=(hasDerivAt_id r).smul_const u₀;simpa[h,one_smul] using (l.fun_sub o).hasDerivWithinAt
 have j:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le i (fun r hr=>(hG r hr).2) (convex_Icc a b) ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩;have e:h b-h a=-((b-a)•u₀):=by dsimp only[h];rw[heq,sub_smul];abel
 rw[e,norm_neg,norm_smul,norm_eq_abs] at j;have k:|b-a|=0:=by nlinarith[abs_nonneg (b-a)]
 linarith[abs_eq_zero.mp k]
lemma _b3 {u₀ v₀ u v:ℝ × ℝ} {M D η:ℝ} (_hM:0≤M) (hu₀:‖u₀‖≤M) (hv₀:‖v₀‖≤M) (hD:D≤|u₀.1*v₀.2-u₀.2*v₀.1|) (hD_pos:0<D) (hη_le1:η≤1/2) (hη_bd:8*η*(M+1)≤D/2) (hu:‖u-u₀‖<2*η) (hv:‖v-v₀‖<2*η) :
  u.1*v.2-u.2*v.1≠0:=by
 have j:‖v‖≤M+1:=by
  have h6:‖v‖≤‖v-v₀‖+‖v₀‖:=by calc ‖v‖=‖(v-v₀)+v₀‖:=by abel_nf
   _ ≤ _:=norm_add_le _ _
  linarith
 have w:|(u-u₀).1|≤‖u-u₀‖:=by simpa[norm_eq_abs] using norm_fst_le (u-u₀)
 have o:|(u-u₀).2|≤‖u-u₀‖:=by simpa[norm_eq_abs] using norm_snd_le (u-u₀)
 have q:|(v-v₀).1|≤‖v-v₀‖:=by simpa[norm_eq_abs] using norm_fst_le (v-v₀)
 have s:|(v-v₀).2|≤‖v-v₀‖:=by simpa[norm_eq_abs] using norm_snd_le (v-v₀)
 have h3:|v.1|≤M+1:=le_trans (by simpa[norm_eq_abs] using norm_fst_le v) j;have h5:|v.2|≤M+1:=le_trans (by simpa[norm_eq_abs] using norm_snd_le v) j;have r:|u₀.1|≤M+1:=le_trans (by simpa[norm_eq_abs] using norm_fst_le u₀) (by linarith);have l:|u₀.2|≤M+1:=le_trans (by simpa[norm_eq_abs] using norm_snd_le u₀) (by linarith);have i:(u.1*v.2-u.2*v.1)-(u₀.1*v₀.2-u₀.2*v₀.1) =
   ((u-u₀).1*v.2-(u-u₀).2*v.1)+(u₀.1*(v-v₀).2-u₀.2*(v-v₀).1):=by
  simp only[fst_sub,snd_sub];ring
 have h4:0≤η:=by nlinarith[norm_nonneg (u-u₀)]
 have e:∀ {a b:ℝ},|a|≤2*η→|b|≤M+1→|a*b|≤2*η*(M+1):=fun ha hb=>by
  rw[abs_mul];exact mul_le_mul ha hb (abs_nonneg _) (by positivity)
 have h1:|(u-u₀).1*v.2-(u-u₀).2*v.1|≤4*η*(M+1) :=le_trans (abs_sub _ _) (by linarith[e (le_trans w hu.le) h5,e (le_trans o hu.le) h3]);have h2:|u₀.1*(v-v₀).2-u₀.2*(v-v₀).1|≤4*η*(M+1) :=
  le_trans (abs_sub _ _) (by
   have ha:|u₀.1*(v-v₀).2|≤2*η*(M+1):=by rw[mul_comm];exact e (le_trans s hv.le) r
   have hb:|u₀.2*(v-v₀).1|≤2*η*(M+1):=by rw[mul_comm];exact e (le_trans q hv.le) l
   linarith)
 have k:|(u.1*v.2-u.2*v.1)-(u₀.1*v₀.2-u₀.2*v₀.1)|≤8*η*(M+1):=by rw[i];exact le_trans (abs_add_le _ _) (by linarith)
 intro h0;rw[h0,zero_sub,abs_neg] at k;linarith
lemma _c9 {w:ℕ} (hw:0<w) {l r:Fin w→ℝ} (hlr:∀ j,l j<r j) {F:Fin w→ℝ→ℝ × ℝ} (hF_cd:∀ j,∀ t∈Icc (l j) (r j),ContDiffAt ℝ ∞ (F j) t) (hF_imm:∀ j,∀ t∈Icc (l j) (r j),deriv (F j) t≠0) (hF_nt:∀ j₁ t₁ j₂ t₂ j₃ t₃,t₁∈Icc (l j₁) (r j₁) → t₂∈Icc (l j₂) (r j₂) → t₃∈Icc (l j₃) (r j₃) →F j₁ t₁=F j₂ t₂ → F j₁ t₁=F j₃ t₃ →(j₁,t₁)=(j₂,t₂)∨(j₁,t₁)=(j₃,t₃)∨(j₂,t₂)=(j₃,t₃)) (hF_trans:∀ j₁ t₁ j₂ t₂,t₁∈Icc (l j₁) (r j₁) → t₂∈Icc (l j₂) (r j₂)→(j₁,t₁)≠(j₂,t₂) →F j₁ t₁=F j₂ t₂ →(deriv (F j₁) t₁).1*(deriv (F j₂) t₂).2-(deriv (F j₁) t₁).2*(deriv (F j₂) t₂).1≠0)
  (hF_fin:{y:ℝ × ℝ | ∃ j₁ t₁ j₂ t₂,
   t₁∈Icc (l j₁) (r j₁)∧t₂∈Icc (l j₂) (r j₂)∧(j₁,t₁)≠(j₂,t₂) ∧
   F j₁ t₁=y∧F j₂ t₂=y}.Finite) :
  let S_F:={y:ℝ × ℝ | ∃ j₁ t₁ j₂ t₂,
   t₁∈Icc (l j₁) (r j₁)∧t₂∈Icc (l j₂) (r j₂)∧(j₁,t₁)≠(j₂,t₂) ∧
   F j₁ t₁=y∧F j₂ t₂=y}
  ∃ δ:ℝ,0<δ ∧
   ∀(G:Fin w→ℝ→ℝ × ℝ),(∀ j,∀ t∈Icc (l j) (r j),DifferentiableAt ℝ (G j) t) →(∀ j,∀ t∈Icc (l j) (r j),‖G j t-F j t‖<δ∧‖deriv (G j) t-deriv (F j) t‖<δ) →(∀ j,∀ t∈Icc (l j) (r j),deriv (G j) t≠0) ∧(∀ j₁ t₁ j₂ t₂ j₃ t₃,t₁∈Icc (l j₁) (r j₁) → t₂∈Icc (l j₂) (r j₂) → t₃∈Icc (l j₃) (r j₃) →G j₁ t₁=G j₂ t₂ → G j₁ t₁=G j₃ t₃ →(j₁,t₁)=(j₂,t₂)∨(j₁,t₁)=(j₃,t₃)∨(j₂,t₂)=(j₃,t₃)) ∧(∀ j₁ t₁ j₂ t₂,t₁∈Icc (l j₁) (r j₁) → t₂∈Icc (l j₂) (r j₂)→(j₁,t₁)≠(j₂,t₂) →G j₁ t₁=G j₂ t₂ →(deriv (G j₁) t₁).1*(deriv (G j₂) t₂).2-(deriv (G j₁) t₁).2*(deriv (G j₂) t₂).1≠0) ∧
    ({y:ℝ × ℝ | ∃ j₁ t₁ j₂ t₂,
     t₁∈Icc (l j₁) (r j₁)∧t₂∈Icc (l j₂) (r j₂)∧(j₁,t₁)≠(j₂,t₂) ∧
     G j₁ t₁=y∧G j₂ t₂=y}.Finite ∧
     {y:ℝ × ℝ | ∃ j₁ t₁ j₂ t₂,
     t₁∈Icc (l j₁) (r j₁)∧t₂∈Icc (l j₂) (r j₂)∧(j₁,t₁)≠(j₂,t₂) ∧
     G j₁ t₁=y∧G j₂ t₂=y}.ncard≤S_F.ncard):=by
 classical
 have b1:∀ j,ContinuousOn (F j) (Icc (l j) (r j)):=fun j t o =>
  (hF_cd j t o).continuousAt.continuousWithinAt
 have a5:∀ j,ContinuousOn (deriv (F j)) (Icc (l j) (r j)):=fun j t o =>
  (((hF_cd j t o).fderiv_right (m:=0) (by decide)).continuousAt.clm_apply continuousAt_const).continuousWithinAt
 have d6:∀ j,∃ m>0,∀ t∈Icc (l j) (r j),m≤‖deriv (F j) t‖:=fun j=>by
  obtain⟨tm,e9,i9⟩:=isCompact_Icc.exists_isMinOn ⟨l j,le_rfl,(hlr j).le⟩ (a5 j).norm;exact⟨‖deriv (F j) tm‖,norm_pos_iff.mpr (hF_imm j tm e9),fun t o=>i9 o⟩
 choose m1_j hm1_j_pos hm1_j_le using d6;set m₁:ℝ:=Finset.univ.inf' ⟨⟨0,hw⟩,mem_univ _⟩ m1_j;have c3:0 < m₁:=(lt_inf'_iff _).mpr fun j _=>hm1_j_pos j;have b8:∀ j,∀ t∈Icc (l j) (r j),m₁≤‖deriv (F j) t‖:=fun j t o =>
  le_trans (inf'_le m1_j (mem_univ j)) (hm1_j_le j t o)
 have e2:∀ j,∃ M≥0,∀ t∈Icc (l j) (r j),‖deriv (F j) t‖≤M:=fun j=>by
  obtain⟨tm,-,i9⟩:=isCompact_Icc.exists_isMaxOn ⟨l j,le_rfl,(hlr j).le⟩ (a5 j).norm;exact⟨‖deriv (F j) tm‖,norm_nonneg _,fun t o=>i9 o⟩
 choose M_j hM_j_nn hM_j_le using e2;set M_der:ℝ:=Finset.univ.sup' ⟨⟨0,hw⟩,mem_univ _⟩ M_j;have f0:0≤M_der:=le_trans (hM_j_nn ⟨0,hw⟩) (Finset.le_sup' M_j (mem_univ _));have a6:∀ j,∀ t∈Icc (l j) (r j),‖deriv (F j) t‖≤M_der:=fun j t o =>
  le_trans (hM_j_le j t o) (Finset.le_sup' M_j (mem_univ j))
 set S_fin:Finset (ℝ × ℝ):=hF_fin.toFinset;have e6:S_fin.card={y:ℝ × ℝ | ∃ j₁ t₁ j₂ t₂,t₁∈Icc (l j₁) (r j₁)∧t₂∈Icc (l j₂) (r j₂)∧(j₁,t₁)≠(j₂,t₂)∧F j₁ t₁=y∧F j₂ t₂=y}.ncard:=by rw[← ncard_coe_finset S_fin,Set.Finite.coe_toFinset]
 have b0:∀ y:ℝ × ℝ,y∈S_fin →
   ∃ p:(Fin w × ℝ) × (Fin w × ℝ),p.1.2∈Icc (l p.1.1) (r p.1.1)∧p.2.2∈Icc (l p.2.1) (r p.2.1) ∧
    p.1≠p.2∧F p.1.1 p.1.2=y∧F p.2.1 p.2.2=y:=fun y hy=>by
  obtain⟨j₁,t₁,j₂,t₂,h1,h2,h9,a7,b3⟩:=hF_fin.mem_toFinset.mp hy;exact⟨((j₁,t₁),(j₂,t₂)),h1,h2,h9,a7,b3⟩
 let e:ℝ × ℝ → Fin w × ℝ:=fun y=>if hy:y∈S_fin then (b0 y hy).choose.1 else (⟨0,hw⟩,l ⟨0,hw⟩);let i:ℝ × ℝ → Fin w × ℝ:=fun y=>if hy:y∈S_fin then (b0 y hy).choose.2 else (⟨0,hw⟩,l ⟨0,hw⟩);have h5:∀ y∈S_fin,(e y).2∈Icc (l (e y).1) (r (e y).1)∧(i y).2∈Icc (l (i y).1) (r (i y).1) ∧
   e y≠i y∧F (e y).1 (e y).2=y∧F (i y).1 (i y).2=y:=fun y hy=>by
  simp only[e,i,dif_pos hy];exact (b0 y hy).choose_spec
 set det_min:ℝ:=if h:S_fin.Nonempty then S_fin.inf' h (fun y =>
   |(deriv (F (e y).1) (e y).2).1*(deriv (F (i y).1) (i y).2).2 - (deriv (F (e y).1) (e y).2).2*(deriv (F (i y).1) (i y).2).1|) else 1
 have a4:0<det_min:=by
  dsimp only[det_min];split_ifs with h
  ·rw[lt_inf'_iff];intro y hy
   obtain⟨h1,h2,h9,a7,b3⟩:=h5 y hy;exact abs_pos.mpr (hF_trans _ _ _ _ h1 h2 h9 (a7.trans b3.symm))
  ·exact zero_lt_one
 have b2:∀ y∈S_fin,det_min ≤
   |(deriv (F (e y).1) (e y).2).1*(deriv (F (i y).1) (i y).2).2 -
    (deriv (F (e y).1) (e y).2).2*(deriv (F (i y).1) (i y).2).1|:=fun y hy=>by
  dsimp only[det_min];rw[dif_pos ⟨y,hy⟩];exact inf'_le _ hy
 let S_off:=(S_fin ×ˢ S_fin).filter (fun q=>q.1≠q.2);set y_sep:ℝ:=if h:S_off.Nonempty then S_off.inf' h (fun q=>‖q.1-q.2‖) else 1;have g3:0<y_sep:=by
  dsimp only[y_sep];split_ifs with h
  ·rw[lt_inf'_iff];intro q hq
   exact norm_pos_iff.mpr (sub_ne_zero.mpr (mem_filter.mp hq).2)
  ·exact zero_lt_one
 have d0:∀ y₁∈S_fin,∀ y₂∈S_fin,y₁≠y₂ → y_sep≤‖y₁ - y₂‖:=fun y₁ h1 y₂ h2 h9=>by
  have g1:(y₁,y₂)∈S_off:=mem_filter.mpr ⟨mem_product.mpr ⟨h1,h2⟩,h9⟩;dsimp only[y_sep];rw[dif_pos ⟨_,g1⟩];exact inf'_le _ g1
 set c₀:ℝ:=det_min/(2*(2*M_der+1));have e4:0<c₀:=div_pos a4 (by linarith);set η_der:ℝ:=min (1/2) (min (m₁ / 4) (min (c₀ / 8) (det_min/(16*(M_der+1)))));have hη_pos:0<η_der:=lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity) (by positivity)));have e8:η_der≤1/2:=min_le_left _ _;have l7:η_der ≤ m₁ / 4:=le_trans (min_le_right _ _) (min_le_left _ _);have m1:η_der≤c₀ / 8:=le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _));have d3:8*η_der*(M_der+1)≤det_min/2:=by
  have h1:η_der≤det_min/(16*(M_der+1)) :=le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _));have j7:(0:ℝ)<16*(M_der+1):=by linarith
  have h2:=(le_div_iff₀ j7).mp h1;linarith
 have d5:∀ j,∃ ρ>0,(∀ s∈Icc (l j) (r j),∀ t∈Icc (l j) (r j),|s-t|≤2*ρ→‖deriv (F j) s-deriv (F j) t‖<η_der) ∧
   (∀ s∈Icc (l j) (r j),∀ t∈Icc (l j) (r j),|s-t|≤ρ→‖F j s-F j t‖<y_sep/4):=fun j=>by
  have k5:=Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous (a5 j)) η_der hη_pos;have j9:=Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous (b1 j)) (y_sep/4) (by positivity);obtain⟨d₁,m9,h1⟩:=k5;obtain⟨d₂,n1,h2⟩:=j9;refine⟨min (d₁ / 4) (d₂ / 2),lt_min (by positivity) (by positivity),?_,?_⟩
  ·intro s hs t o d7
   rw[← dist_eq_norm];exact h1 s hs t o (by rw[dist_eq];linarith[min_le_left (d₁ / 4) (d₂ / 2)])
  ·intro s hs t o d7
   rw[← dist_eq_norm];exact h2 s hs t o (by rw[dist_eq];linarith[min_le_right (d₁ / 4) (d₂ / 2)])
 choose ρ_j hρ_j_pos hρ_j_der hρ_j_val using d5;set r₀:ℝ:=Finset.univ.inf' ⟨⟨0,hw⟩,mem_univ _⟩ ρ_j;have a0:0<r₀:=(lt_inf'_iff _).mpr fun j _=>hρ_j_pos j;have a2:∀ j,∀ s∈Icc (l j) (r j),∀ t∈Icc (l j) (r j),|s-t|≤2*r₀ →
   ‖deriv (F j) s-deriv (F j) t‖<η_der:=fun j s hs t o d7 =>
  hρ_j_der j s hs t o (by linarith[inf'_le ρ_j (mem_univ j)])
 have c4:∀ j,∀ s∈Icc (l j) (r j),∀ t∈Icc (l j) (r j),|s-t|≤r₀ →
   ‖F j s-F j t‖<y_sep/4:=fun j s hs t o d7 =>
  hρ_j_val j s hs t o (by linarith[inf'_le ρ_j (mem_univ j)])
 have d1:∀ y∈S_fin,(e y).1=(i y).1→2*r₀ < |(e y).2-(i y).2|:=by
  intro y hy hj;obtain⟨h1,h2,h9,a7,b3⟩:=h5 y hy;by_contra i1;push Not at i1
  have c8:∀ t∈Icc (min (e y).2 (i y).2) (max (e y).2 (i y).2),
    DifferentiableAt ℝ (F (e y).1) t∧‖deriv (F (e y).1) t-deriv (F (e y).1) (e y).2‖ ≤ m₁ / 2:=fun t o=>by
   have g5:t∈Icc (l (e y).1) (r (e y).1) :=⟨le_trans (le_min h1.1 (hj▸h2.1)) o.1,le_trans o.2 (max_le h1.2 (hj▸h2.2))⟩;have l2:|t-(e y).2|≤2*r₀:=by
    rw[abs_le];rcases le_total (e y).2 (i y).2 with h | h
    ·rw[min_eq_left h,max_eq_right h] at o;rw[abs_of_nonpos (sub_nonpos.mpr h)] at i1;constructor <;> linarith[o.1,o.2]
    ·rw[min_eq_right h,max_eq_left h] at o;rw[abs_of_nonneg (sub_nonneg.mpr h)] at i1;constructor <;> linarith[o.1,o.2]
   exact⟨(hF_cd _ t g5).differentiableAt (by decide),by linarith[a2 _ t g5 (e y).2 h1 l2]⟩
  have f4:F (e y).1 (min (e y).2 (i y).2)=F (e y).1 (max (e y).2 (i y).2):=by
   have hf2':F (e y).1 (i y).2=y:=by rw[hj];exact b3
   rcases le_total (e y).2 (i y).2 with h | h
   ·rw[min_eq_left h,max_eq_right h,a7,hf2']
   ·rw[min_eq_right h,max_eq_left h,hf2',a7]
  have d2:=_ak c3 (b8 _ _ h1) (min_le_max) c8 f4;have g8:(e y).2=(i y).2:=by
   rcases le_total (e y).2 (i y).2 with h | h
   ·rwa[min_eq_left h,max_eq_right h] at d2
   ·exact (by rwa[min_eq_right h,max_eq_left h] at d2:(i y).2=(e y).2).symm
  exact h9 (Prod.ext hj g8)
 let h8 (y:ℝ × ℝ) (j₁ j₂:Fin w) (s t:ℝ):Prop :=(j₁=(e y).1∧j₂=(i y).1∧|s-(e y).2| < r₀∧|t-(i y).2| < r₀) ∨(j₁=(i y).1∧j₂=(e y).1∧|s-(i y).2| < r₀∧|t-(e y).2| < r₀);have d4:∀ q:Fin w × Fin w,∃ m>0,∀ s∈Icc (l q.1) (r q.1),∀ t∈Icc (l q.2) (r q.2),
   (q.1=q.2→2*r₀≤|s-t|)→(∀ y∈S_fin,¬ h8 y q.1 q.2 s t) → m≤‖F q.1 s-F q.2 t‖:=by
  intro ⟨j₁,j₂⟩;let K:Set (ℝ × ℝ):={st | st.1∈Icc (l j₁) (r j₁)∧st.2∈Icc (l j₂) (r j₂) ∧
   (j₁=j₂→2*r₀≤|st.1-st.2|)∧∀ y∈S_fin,¬ h8 y j₁ j₂ st.1 st.2}
  have c9:IsClosed K:=by
   have m0:IsClosed {st:ℝ × ℝ | st.1∈Icc (l j₁) (r j₁)}:=isClosed_Icc.preimage continuous_fst;have l0:IsClosed {st:ℝ × ℝ | st.2∈Icc (l j₂) (r j₂)}:=isClosed_Icc.preimage continuous_snd;have l3:IsClosed {st:ℝ × ℝ | j₁=j₂→2*r₀≤|st.1-st.2|}:=by
    by_cases h : j₁=j₂
    ·simp only[h,true_implies];exact isClosed_le continuous_const (continuous_fst.sub continuous_snd).abs
    ·simp only[h,false_implies];exact isClosed_univ
   have m2:IsClosed {st:ℝ × ℝ | ∀ y∈S_fin,¬ h8 y j₁ j₂ st.1 st.2}:=by
    have a8:{st:ℝ × ℝ | ∀ y∈S_fin,¬ h8 y j₁ j₂ st.1 st.2} =
      ⋂ y∈S_fin,{st:ℝ × ℝ | ¬ h8 y j₁ j₂ st.1 st.2}:=by ext st;simp
    rw[a8];refine isClosed_biInter fun y _=>?_
    have i5:IsOpen {st:ℝ × ℝ | h8 y j₁ j₂ st.1 st.2}:=by
     have l5:IsOpen {st:ℝ × ℝ | j₁=(e y).1∧j₂=(i y).1∧|st.1-(e y).2| < r₀∧|st.2-(i y).2| < r₀}:=by
      by_cases h : j₁=(e y).1∧j₂=(i y).1
      ·simp only[h.1,h.2,true_and]
       exact (isOpen_lt (continuous_fst.sub continuous_const).abs continuous_const).inter (isOpen_lt (continuous_snd.sub continuous_const).abs continuous_const)
      ·have:{st:ℝ × ℝ | j₁=(e y).1∧j₂=(i y).1∧|st.1-(e y).2| < r₀∧|st.2-(i y).2| < r₀}=∅:=by
        ext st;simp only[Set.mem_ofPred_eq,mem_empty_iff_false,iff_false];rintro⟨a,b,-⟩;exact h ⟨a,b⟩
       rw[this];exact isOpen_empty
     have l6:IsOpen {st:ℝ × ℝ | j₁=(i y).1∧j₂=(e y).1∧|st.1-(i y).2| < r₀∧|st.2-(e y).2| < r₀}:=by
      by_cases h : j₁=(i y).1∧j₂=(e y).1
      ·simp only[h.1,h.2,true_and]
       exact (isOpen_lt (continuous_fst.sub continuous_const).abs continuous_const).inter (isOpen_lt (continuous_snd.sub continuous_const).abs continuous_const)
      ·have:{st:ℝ × ℝ | j₁=(i y).1∧j₂=(e y).1∧|st.1-(i y).2| < r₀∧|st.2-(e y).2| < r₀}=∅:=by
        ext st;simp only[Set.mem_ofPred_eq,mem_empty_iff_false,iff_false];rintro⟨a,b,-⟩;exact h ⟨a,b⟩
       rw[this];exact isOpen_empty
     exact l5.union l6
    exact i5.isClosed_compl
   exact m0.inter (l0.inter (l3.inter m2))
  have e7:IsCompact K:=(isCompact_Icc.prod isCompact_Icc).of_isClosed_subset c9 fun st h=>⟨h.1,h.2.1⟩;by_cases h9 : K.Nonempty
  ·have i8:ContinuousOn (fun st:ℝ × ℝ=>‖F j₁ st.1-F j₂ st.2‖) K :=
    (((b1 j₁).comp continuous_fst.continuousOn (fun st h=>h.1)).sub
     ((b1 j₂).comp continuous_snd.continuousOn (fun st h=>h.2.1))).norm
   obtain⟨st,h7,e1⟩:=e7.exists_isMinOn h9 i8;refine⟨‖F j₁ st.1-F j₂ st.2‖,?_,fun s hs t o hd hb=>e1 (a:=(s,t)) ⟨hs,o,hd,hb⟩⟩
   apply norm_pos_iff.mpr;intro h0;have a8:F j₁ st.1=F j₂ st.2:=sub_eq_zero.mp h0;have b9:(j₁,st.1)≠(j₂,st.2):=by
    intro h;have hj:j₁=j₂:=congrArg Prod.fst h;have hs:st.1=st.2:=congrArg Prod.snd h;have:=h7.2.2.1 hj;rw[hs,sub_self,abs_zero] at this;linarith
   have c0:F j₁ st.1∈S_fin :=hF_fin.mem_toFinset.mpr ⟨j₁,st.1,j₂,st.2,h7.1,h7.2.1,b9,rfl,a8.symm⟩;obtain⟨h4,h3,-,a7,b3⟩:=h5 (F j₁ st.1) c0;have g7:=hF_nt (e (F j₁ st.1)).1 (e (F j₁ st.1)).2 (i (F j₁ st.1)).1 (i (F j₁ st.1)).2 j₁ st.1 h4 h3 h7.1 (a7.trans b3.symm) a7;have i0:=hF_nt (e (F j₁ st.1)).1 (e (F j₁ st.1)).2 (i (F j₁ st.1)).1 (i (F j₁ st.1)).2 j₂ st.2 h4 h3 h7.2.1 (a7.trans b3.symm) (a7.trans a8);have c2:=(h5 _ c0).2.2.1;have i6:(j₁,st.1)=e (F j₁ st.1)∨(j₁,st.1)=i (F j₁ st.1):=by
    rcases g7 with h | h | h
    ·exact absurd h c2
    ·exact Or.inl h.symm
    ·exact Or.inr h.symm
   have j0:(j₂,st.2)=e (F j₁ st.1)∨(j₂,st.2)=i (F j₁ st.1):=by
    rcases i0 with h | h | h
    ·exact absurd h c2
    ·exact Or.inl h.symm
    ·exact Or.inr h.symm
   apply h7.2.2.2 (F j₁ st.1) c0
   rcases i6 with h1 | h1 <;> rcases j0 with h2 | h2
   ·exact absurd (h1.trans h2.symm) b9
   ·left
    have a9:st.1=(e (F j₁ st.1)).2:=congrArg Prod.snd h1;have c7:st.2=(i (F j₁ st.1)).2:=congrArg Prod.snd h2;exact⟨congrArg Prod.fst h1,congrArg Prod.fst h2,
     by rw[sub_eq_zero.mpr a9,abs_zero];exact a0,
     by rw[sub_eq_zero.mpr c7,abs_zero];exact a0⟩
   ·right
    have a9:st.1=(i (F j₁ st.1)).2:=congrArg Prod.snd h1;have c7:st.2=(e (F j₁ st.1)).2:=congrArg Prod.snd h2;exact⟨congrArg Prod.fst h1,congrArg Prod.fst h2,
     by rw[sub_eq_zero.mpr a9,abs_zero];exact a0,
     by rw[sub_eq_zero.mpr c7,abs_zero];exact a0⟩
   ·exact absurd (h1.trans h2.symm) b9
  ·refine⟨1,zero_lt_one,fun s hs t o hd hb=>absurd ⟨(s,t),hs,o,hd,hb⟩ h9⟩
 choose m0_q hm0_q_pos hm0_q_le using d4;set m₀:ℝ:=Finset.univ.inf' ⟨(⟨0,hw⟩,⟨0,hw⟩),mem_univ _⟩ m0_q;have j8:0 < m₀:=(lt_inf'_iff _).mpr fun q _=>hm0_q_pos q;have f8:∀ j₁ j₂ s t,s∈Icc (l j₁) (r j₁) → t∈Icc (l j₂) (r j₂) →
   (j₁=j₂→2*r₀≤|s-t|)→(∀ y∈S_fin,¬ h8 y j₁ j₂ s t) → m₀≤‖F j₁ s-F j₂ t‖ :=
  fun j₁ j₂ s t hs o hd hb=>le_trans (inf'_le m0_q (mem_univ (j₁,j₂))) (hm0_q_le (j₁,j₂) s hs t o hd hb)
 set δ:ℝ:=min η_der (min (m₀ / 3) (y_sep/4));have f9:0<δ:=lt_min hη_pos (lt_min (by positivity) (by positivity));have m5:δ≤η_der:=min_le_left _ _;have l1:δ ≤ m₀ / 3:=le_trans (min_le_right _ _) (min_le_left _ _);have l9:δ≤y_sep/4:=le_trans (min_le_right _ _) (min_le_right _ _);refine⟨δ,f9,fun G hG_da hG_cl=>?_⟩
 have a1:∀ j s t,s∈Icc (l j) (r j) → t∈Icc (l j) (r j)→|s-t|≤2*r₀ →
   G j s=G j t → s=t:=by
  intro j s t hs o d7 a8;have c8:∀ u∈Icc (min s t) (max s t),DifferentiableAt ℝ (G j) u∧‖deriv (G j) u-deriv (F j) s‖ ≤ m₁ / 2:=fun u hu=>by
   have d9:u∈Icc (l j) (r j):=⟨le_trans (le_min hs.1 o.1) hu.1,le_trans hu.2 (max_le hs.2 o.2)⟩;have m4:|u-s|≤2*r₀:=by
    rw[abs_le];rcases le_total s t with h | h
    ·rw[min_eq_left h,max_eq_right h] at hu;rw[abs_of_nonpos (sub_nonpos.mpr h)] at d7;constructor <;> linarith[hu.1,hu.2]
    ·rw[min_eq_right h,max_eq_left h] at hu;rw[abs_of_nonneg (sub_nonneg.mpr h)] at d7;constructor <;> linarith[hu.1,hu.2]
   have c5:‖deriv (G j) u-deriv (F j) s‖≤‖deriv (G j) u-deriv (F j) u‖+‖deriv (F j) u-deriv (F j) s‖:=by
    calc ‖deriv (G j) u-deriv (F j) s‖=‖(deriv (G j) u-deriv (F j) u)+(deriv (F j) u-deriv (F j) s)‖:=by abel_nf
     _ ≤ _:=norm_add_le _ _
   exact⟨hG_da j u d9,by linarith[(hG_cl j u d9).2,a2 j u d9 s hs m4]⟩
  have d2:G j (min s t)=G j (max s t):=by
   rcases le_total s t with h | h
   ·rw[min_eq_left h,max_eq_right h,a8]
   ·rw[min_eq_right h,max_eq_left h,a8]
  have h0:=_ak c3 (b8 j s hs) min_le_max c8 d2;rcases le_total s t with h | h
  ·rwa[min_eq_left h,max_eq_right h] at h0
  ·exact (by rwa[min_eq_right h,max_eq_left h] at h0:t=s).symm
 have k:∀ j₁ s j₂ t,s∈Icc (l j₁) (r j₁) → t∈Icc (l j₂) (r j₂) →(j₁,s)≠(j₂,t) → G j₁ s=G j₂ t →
   ∃ y∈S_fin,h8 y j₁ j₂ s t∧‖G j₁ s-y‖<y_sep/2:=by
  intro j₁ s j₂ t hs o h9 a8;have j2:j₁=j₂→2*r₀≤|s-t|:=by
   intro hj;subst hj;by_contra j5;push Not at j5
   exact h9 (Prod.ext rfl (a1 j₁ s t hs o j5.le a8))
  have j3:‖F j₁ s-F j₂ t‖ < m₀:=by
   have c5:‖F j₁ s-F j₂ t‖≤‖G j₁ s-F j₁ s‖+‖G j₂ t-F j₂ t‖:=by
    calc ‖F j₁ s-F j₂ t‖=‖-(G j₁ s-F j₁ s)+(G j₂ t-F j₂ t)‖:=by rw[a8];abel_nf
     _ ≤ ‖-(G j₁ s-F j₁ s)‖+‖G j₂ t-F j₂ t‖:=norm_add_le _ _
     _ = _:=by rw[norm_neg]
   linarith[(hG_cl j₁ s hs).1,(hG_cl j₂ t o).1]
  have k8:∃ y∈S_fin,h8 y j₁ j₂ s t:=by by_contra c1;push Not at c1;linarith[f8 j₁ j₂ s t hs o j2 c1]
  obtain⟨y,hy,b6⟩:=k8;refine⟨y,hy,b6,?_⟩
  obtain⟨h4,h3,-,a7,b3⟩:=h5 y hy;have m7:‖F j₁ s-y‖<y_sep/4:=by
   rcases b6 with ⟨rfl,-,a9,-⟩ | ⟨rfl,-,a9,-⟩
   ·have h1:=c4 _ s hs (e y).2 h4 a9.le;rwa[a7] at h1
   ·have h1:=c4 _ s hs (i y).2 h3 a9.le;rwa[b3] at h1
  have c5:‖G j₁ s-y‖≤‖G j₁ s-F j₁ s‖+‖F j₁ s-y‖:=by
   calc ‖G j₁ s-y‖=‖(G j₁ s-F j₁ s)+(F j₁ s-y)‖:=by abel_nf
    _ ≤ _:=norm_add_le _ _
  linarith[(hG_cl j₁ s hs).1]
 refine⟨?_,?_,?_,?_⟩
 ·
  intro j t o h0;have h1:=b8 j t o;have h2:=(hG_cl j t o).2;rw[h0,zero_sub,norm_neg] at h2;linarith
 ·
  intro j₁ t₁ j₂ t₂ j₃ t₃ g0 d8 ht₃ k4 k3;by_contra c1;push Not at c1;obtain⟨i2,i7,f2⟩:=c1;obtain⟨y,hy,f6,k7⟩:=k j₁ t₁ j₂ t₂ g0 d8 i2 k4;obtain⟨y',m3,f5,k6⟩:=k j₁ t₁ j₃ t₃ g0 ht₃ i7 k3;have i4:y=y':=by
   by_contra h9
   have m6:=d0 y hy y' m3 h9;have c5:‖y-y'‖≤‖G j₁ t₁ - y‖+‖G j₁ t₁ - y'‖:=by
    calc ‖y-y'‖=‖-(G j₁ t₁ - y)+(G j₁ t₁ - y')‖:=by abel_nf
     _ ≤ ‖-(G j₁ t₁ - y)‖+‖G j₁ t₁ - y'‖:=norm_add_le _ _
     _ = _:=by rw[norm_neg]
   linarith
  subst i4;have k1:G j₂ t₂=G j₃ t₃:=k4.symm.trans k3;rcases f6 with ⟨hj1,hj2,ht1_1,ht2_2⟩ | ⟨hj1,hj2,ht1_2,ht2_1⟩ <;>
  rcases f5 with ⟨hj1',hj3,ht1_1',ht3_2⟩ | ⟨hj1',hj3,ht1_2',ht3_1⟩
  ·have f3:j₂=j₃:=hj2.trans hj3.symm;subst f3
   have c6:|t₂ - t₃|≤2*r₀:=by
    have:t₂ - t₃=(t₂ - (i y).2)-(t₃ - (i y).2):=by ring
    rw[this];linarith[abs_sub (t₂ - (i y).2) (t₃ - (i y).2)]
   exact f2 (Prod.ext rfl (a1 j₂ t₂ t₃ d8 ht₃ c6 k1))
  ·have i3:=d1 y hy (hj1.symm.trans hj1')
   have:(e y).2-(i y).2=(t₁ - (i y).2)-(t₁ - (e y).2):=by ring
   rw[this] at i3;linarith[abs_sub (t₁ - (i y).2) (t₁ - (e y).2)]
  ·have i3:=d1 y hy (hj1'.symm.trans hj1)
   have:(e y).2-(i y).2=(t₁ - (i y).2)-(t₁ - (e y).2):=by ring
   rw[this] at i3;linarith[abs_sub (t₁ - (i y).2) (t₁ - (e y).2)]
  ·have f3:j₂=j₃:=hj2.trans hj3.symm;subst f3
   have c6:|t₂ - t₃|≤2*r₀:=by
    have:t₂ - t₃=(t₂ - (e y).2)-(t₃ - (e y).2):=by ring
    rw[this];linarith[abs_sub (t₂ - (e y).2) (t₃ - (e y).2)]
   exact f2 (Prod.ext rfl (a1 j₂ t₂ t₃ d8 ht₃ c6 k1))
 ·
  intro j₁ s j₂ t hs o h9 a8;obtain⟨y,hy,b6,-⟩:=k j₁ s j₂ t hs o h9 a8;obtain⟨h4,h3,-,-,-⟩:=h5 y hy;have h6:∀ j u v,u∈Icc (l j) (r j) → v∈Icc (l j) (r j)→|u-v| < r₀ →
    ‖deriv (G j) u-deriv (F j) v‖<2*η_der:=fun j u v hu hv huv=>by
   have c5:‖deriv (G j) u-deriv (F j) v‖≤‖deriv (G j) u-deriv (F j) u‖+‖deriv (F j) u-deriv (F j) v‖:=by
    calc ‖deriv (G j) u-deriv (F j) v‖=‖(deriv (G j) u-deriv (F j) u)+(deriv (F j) u-deriv (F j) v)‖:=by abel_nf
     _ ≤ _:=norm_add_le _ _
   linarith[(hG_cl j u hu).2,a2 j u hu v hv (by linarith)]
  rcases b6 with ⟨rfl,rfl,a9,ht2⟩ | ⟨rfl,rfl,c7,ht1⟩
  ·exact _b3 f0 (a6 _ _ h4) (a6 _ _ h3) (b2 y hy) a4
    e8 d3 (h6 _ s _ hs h4 a9) (h6 _ t _ o h3 ht2)
  ·have j1:=_b3 f0 (a6 _ _ h4) (a6 _ _ h3) (b2 y hy) a4
    e8 d3 (h6 _ t _ o h4 ht1) (h6 _ s _ hs h3 c7)
   intro h0;exact j1 (by linarith)
 ·
  let S_G:Set (ℝ × ℝ):={z | ∃ j₁ s j₂ t,s∈Icc (l j₁) (r j₁)∧t∈Icc (l j₂) (r j₂) ∧
   (j₁,s)≠(j₂,t)∧G j₁ s=z∧G j₂ t=z}
  have a3:∀ z∈S_G,∃ y∈S_fin,∃ s∈Icc (l (e y).1) (r (e y).1)∩Icc ((e y).2-r₀) ((e y).2+r₀),
    ∃ t∈Icc (l (i y).1) (r (i y).1)∩Icc ((i y).2-r₀) ((i y).2+r₀),
     G (e y).1 s=z∧G (i y).1 t=z:=by
   intro z ⟨j₁,s,j₂,t,hs,o,h9,g9,g6⟩;obtain⟨y,hy,b6,-⟩:=k j₁ s j₂ t hs o h9 (g9.trans g6.symm);rcases b6 with ⟨rfl,rfl,a9,ht2⟩ | ⟨rfl,rfl,c7,ht1⟩
   ·exact⟨y,hy,s,⟨hs,by rw[abs_lt] at a9;exact⟨by linarith,by linarith⟩⟩,t,⟨o,by rw[abs_lt] at ht2;exact⟨by linarith,by linarith⟩⟩,g9,g6⟩
   ·exact⟨y,hy,t,⟨o,by rw[abs_lt] at ht1;exact⟨by linarith,by linarith⟩⟩,s,⟨hs,by rw[abs_lt] at c7;exact⟨by linarith,by linarith⟩⟩,g6,g9⟩
  let f1:ℝ × ℝ→ℝ × ℝ:=fun z=>if hz:z∈S_G then (a3 z hz).choose else (0,0);have b5:MapsTo f1 S_G (S_fin:Set (ℝ × ℝ)):=fun z hz=>by
   dsimp only[f1];rw[dif_pos hz];exact (a3 z hz).choose_spec.1
  have b7:InjOn f1 S_G:=fun z₁ hz₁ z₂ hz₂ f4=>by
   dsimp only[f1] at f4;rw[dif_pos hz₁,dif_pos hz₂] at f4;set y:=(a3 z₁ hz₁).choose;obtain⟨hy,s₁,l4,t₁,g0,g4,j6⟩:=(a3 z₁ hz₁).choose_spec;obtain⟨-,s₂,k0,t₂,d8,e3,g2⟩:=(a3 z₂ hz₂).choose_spec;rw[← f4] at k0 d8 e3 g2;obtain⟨h4,h3,-,-,-⟩:=h5 y hy;have k2:∀ ds dt:ℝ,c₀*max |ds| |dt|≤‖ds•deriv (F (e y).1) (e y).2-dt•deriv (F (i y).1) (i y).2‖:=fun ds dt=>by
    have k9:=_do (deriv (F (e y).1) (e y).2) (deriv (F (i y).1) (i y).2) ds dt;have m8:=a6 _ _ h4;have n0:=a6 _ _ h3;have hD:=b2 y hy;have e5:0 ≤ max |ds| |dt|:=le_trans (abs_nonneg ds) (le_max_left _ _);have h1:det_min*max |ds| |dt|≤2*(2*M_der+1)*‖ds•deriv (F (e y).1) (e y).2-dt•deriv (F (i y).1) (i y).2‖ :=
     le_trans (mul_le_mul_of_nonneg_right hD e5)
      (le_trans k9 (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)))
    have j4:0<2*(2*M_der+1):=(by linarith);dsimp only[c₀];rw[div_mul_eq_mul_div,div_le_iff₀ j4];linarith
   have b4:∀ j u₀,u₀∈Icc (l j) (r j) →
     ∀ u∈Icc (l j) (r j)∩Icc (u₀ - r₀) (u₀+r₀),DifferentiableAt ℝ (G j) u∧‖deriv (G j) u-deriv (F j) u₀‖≤c₀ / 4 :=
    fun j u₀ hu₀ u hu=>by
     have c5:‖deriv (G j) u-deriv (F j) u₀‖≤‖deriv (G j) u-deriv (F j) u‖+‖deriv (F j) u-deriv (F j) u₀‖:=by
      calc ‖deriv (G j) u-deriv (F j) u₀‖=‖(deriv (G j) u-deriv (F j) u)+(deriv (F j) u-deriv (F j) u₀)‖:=by abel_nf
       _ ≤ _:=norm_add_le _ _
     have l8:|u-u₀|≤2*r₀:=by rw[abs_le];constructor <;> linarith[hu.2.1,hu.2.2,a0]
     exact⟨hG_da j u hu.1,by linarith[(hG_cl j u hu.1).2,a2 j u hu.1 u₀ hu₀ l8]⟩
   have f7:=_d3 e4 k2 (convex_Icc _ _) (convex_Icc _ _) (b4 _ _ h4) (b4 _ _ h3) l4 k0 g0 d8 (g4.trans j6.symm) (e3.trans g2.symm);rw[← g4,f7.1,e3]
  have e0:S_G.Finite:=Set.Finite.of_finite_image (S_fin.finite_toSet.subset b5.image_subset) b7;refine⟨e0,?_⟩
  rw[← e6]
  calc S_G.ncard≤(S_fin:Set (ℝ × ℝ)).ncard:=ncard_le_ncard_of_injOn f1 b5 b7 S_fin.finite_toSet
   _ = S_fin.card:=ncard_coe_finset S_fin
lemma _bu {K:Knot} {w:ℕ} (R:_A K w) (hw:2≤w) :
  let hw_pos:0<w:=by omega
  (∀ j:Fin w,R.b j<_a hw_pos R.a j∧_a hw_pos R.a j-R.b j<2*π) ∧
  (∀ i j:Fin w,i≠j →
   Disjoint (exp '' Icc (R.b i) (_a hw_pos R.a i))
        (exp '' Icc (R.b j) (_a hw_pos R.a j))) ∧
  (∀ z:Circle,z∉(⋃ j:Fin w,exp '' Ioo (R.a j) (R.b j)) ↔
   ∃ j:Fin w,z∈exp '' Icc (R.b j) (_a hw_pos R.a j)):=by
 have hw_pos:0<w:=by omega
 have o:∀ i j:Fin w,i<j → R.b i<R.a j:=by
  intro i j b9;have c0:∀ d:ℕ,∀ h:i.val+d+1<w,R.b i<R.a ⟨i.val+d+1,h⟩:=by
   intro d;induction d with
   | zero=>intro h;exact R.hordered i h
   | succ k ih =>
    intro h;have hk:i.val+k+1<w:=(by omega);exact lt_trans (lt_trans (ih hk) (R.hab ⟨i.val+k+1,hk⟩)) (R.hordered ⟨i.val+k+1,hk⟩ h)
  have hd:i.val+(j.val-i.val-1)+1=j.val:=by have:=Fin.lt_def.mp b9;omega
  have h:=c0 (j.val-i.val-1) (by omega);convert h using 2;ext;exact hd.symm
 have e:∀ j:Fin w,R.a ⟨0,hw_pos⟩≤R.a j∧R.b j≤R.b ⟨w-1,by omega⟩:=fun j=>by
  constructor
  ·by_cases h0 : j.val=0
   ·have hj:j=⟨0,hw_pos⟩:=Fin.ext h0;rw[hj]
   ·exact (lt_trans (R.hab ⟨0,hw_pos⟩) (o ⟨0,hw_pos⟩ j (by simp[Fin.lt_def];omega))).le
  ·by_cases hl : j.val=w-1
   ·have hj:j=⟨w-1,by omega⟩:=Fin.ext hl;rw[hj]
   ·exact (lt_trans (o j ⟨w-1,by omega⟩ (by simp[Fin.lt_def];have:=j.isLt;omega)) (R.hab ⟨w-1,by omega⟩)).le
 have h6:∀ j:Fin w,R.b j<_a hw_pos R.a j∧_a hw_pos R.a j-R.b j<2*π:=by
  intro j;unfold _a;split_ifs with l
  ·refine⟨R.hordered j l,?_⟩
   have h1:=(e j).1;have h2:=R.hab j;have h3:=(e ⟨j.val+1,l⟩).2;have h4:=R.hab ⟨j.val+1,l⟩;have h5:=R.hwrap hw_pos;linarith
  ·have b7:j=⟨w-1,by omega⟩:=Fin.ext (by dsimp;have:=j.isLt;omega)
   rw[b7];refine⟨R.hwrap hw_pos,?_⟩
   have h1:=R.hab ⟨0,hw_pos⟩;have h2:=(e ⟨0,hw_pos⟩).2;have h3:=R.hab ⟨w-1,by omega⟩;have c5:(⟨0,hw_pos⟩:Fin w)<⟨w-1,by omega⟩:=by simp[Fin.lt_def];omega
   have h4:=o ⟨0,hw_pos⟩ ⟨w-1,by omega⟩ c5;linarith
 have b6:∀ i j:Fin w,i≠j →
   Disjoint (exp '' Icc (R.b i) (_a hw_pos R.a i))
        (exp '' Icc (R.b j) (_a hw_pos R.a j)):=by
  intro i j b9;rw[disjoint_left];rintro z ⟨s,hs,rfl⟩ ⟨t,ht,b2⟩
  obtain⟨k,hk⟩:=exp_eq_exp.mp b2;have q:∀ m:Fin w,R.a ⟨0,hw_pos⟩≤R.b m∧_a hw_pos R.a m≤R.a ⟨0,hw_pos⟩+2*π:=fun m=>by
   refine⟨le_trans (e m).1 (R.hab m).le,?_⟩
   unfold _a;split_ifs with l
   ·exact le_trans (R.hab ⟨m.val+1,l⟩).le (le_trans (e ⟨m.val+1,l⟩).2 (R.hwrap hw_pos).le)
   ·exact le_rfl
  have c2:s∈Ioo (R.a ⟨0,hw_pos⟩) (R.a ⟨0,hw_pos⟩+2*π)∨s=R.a ⟨0,hw_pos⟩+2*π:=by
   have b3:R.a ⟨0,hw_pos⟩ < s:=lt_of_lt_of_le (lt_of_le_of_lt (e i).1 (R.hab i)) hs.1;rcases eq_or_lt_of_le (le_trans hs.2 (q i).2) with a8 | l
   ·exact Or.inr a8
   ·exact Or.inl ⟨b3,l⟩
  have h8:t∈Ioo (R.a ⟨0,hw_pos⟩) (R.a ⟨0,hw_pos⟩+2*π)∨t=R.a ⟨0,hw_pos⟩+2*π:=by
   have b3:R.a ⟨0,hw_pos⟩<t:=lt_of_lt_of_le (lt_of_le_of_lt (e j).1 (R.hab j)) ht.1;rcases eq_or_lt_of_le (le_trans ht.2 (q j).2) with a8 | l
   ·exact Or.inr a8
   ·exact Or.inl ⟨b3,l⟩
  have u:|s-t| < 2*π:=by
   rw[abs_lt];have d2:R.a ⟨0,hw_pos⟩ < s:=lt_of_lt_of_le (lt_of_le_of_lt (e i).1 (R.hab i)) hs.1;have d1:R.a ⟨0,hw_pos⟩<t:=lt_of_lt_of_le (lt_of_le_of_lt (e j).1 (R.hab j)) ht.1;exact⟨by linarith[(q j).2,ht.2],by linarith[(q i).2,hs.2]⟩
  have b4:k=0:=by
   have a2:t-s=(k:ℝ)*(2*π):=(by linarith);have c1:|(k:ℝ)| * (2*π)<2*π:=by
    have a8:|(k:ℝ)| * (2*π)=|s-t|:=(by rw[← abs_of_pos (by positivity:(0:ℝ)<2*π),← abs_mul,← a2,abs_sub_comm]);rw[a8];exact u
   have r:|(k:ℝ)| < 1:=(by nlinarith[pi_pos]);have c8:k<1:=(by exact_mod_cast (abs_lt.mp r).2);have c3:-1<k:=(by exact_mod_cast (abs_lt.mp r).1);omega
  have h7:s=t:=by simp[b4] at hk;linarith
  subst h7;rcases lt_or_gt_of_ne b9 with l | a1
  ·have h1:_a hw_pos R.a i≤R.a j:=by
    unfold _a;have hi:i.val+1<w:=by have:=Fin.lt_def.mp l;have:=j.isLt;omega
    rw[dif_pos hi];by_cases he : i.val+1=j.val
    ·have hf:(⟨i.val+1,hi⟩:Fin w)=j:=Fin.ext he;rw[hf]
    ·exact (lt_trans (R.hab ⟨i.val+1,hi⟩) (o ⟨i.val+1,hi⟩ j (by simp[Fin.lt_def];have:=Fin.lt_def.mp l;omega))).le
   linarith[hs.2,ht.1,R.hab j]
  ·have h1:_a hw_pos R.a j≤R.a i:=by
    unfold _a;have hj:j.val+1<w:=by have:=Fin.lt_def.mp a1;have:=i.isLt;omega
    rw[dif_pos hj];by_cases he : j.val+1=i.val
    ·have hf:(⟨j.val+1,hj⟩:Fin w)=i:=Fin.ext he;rw[hf]
    ·exact (lt_trans (R.hab ⟨j.val+1,hj⟩) (o ⟨j.val+1,hj⟩ i (by simp[Fin.lt_def];have:=Fin.lt_def.mp a1;omega))).le
   linarith[ht.2,hs.1,R.hab i]
 refine⟨h6,b6,fun z=>⟨fun hz=>?_,fun⟨j,t,ht,htz⟩ a5=>?_⟩⟩
 ·
  set θ₀:=Complex.arg (z:ℂ);have b8:exp θ₀=z:=exp_arg z;set k:ℤ:=⌈(R.a ⟨0,hw_pos⟩ - θ₀)/(2*π)⌉;set t:ℝ:=θ₀+(k:ℝ)*(2*π);have v:exp t=z:=by rw[← b8];exact _q θ₀ k
  have h8:R.a ⟨0,hw_pos⟩≤t∧t<R.a ⟨0,hw_pos⟩+2*π:=by
   have h1:(R.a ⟨0,hw_pos⟩ - θ₀)/(2*π)≤(k:ℝ):=Int.le_ceil _;have h2:(k:ℝ)<(R.a ⟨0,hw_pos⟩ - θ₀)/(2*π)+1:=Int.ceil_lt_add_one _;have b5:(0:ℝ)<2*π:=(by positivity);have h1':=(div_le_iff₀ b5).mp h1;have h2':(k:ℝ)*(2*π)<((R.a ⟨0,hw_pos⟩ - θ₀)/(2*π)+1)*(2*π) :=mul_lt_mul_of_pos_right h2 b5;rw[add_mul,div_mul_cancel₀ _ b5.ne',one_mul] at h2';dsimp only[t];exact⟨by linarith,by linarith⟩
  have a7:∀ j:Fin w,¬(R.a j<t∧t<R.b j):=fun j h =>
   hz (mem_iUnion.mpr ⟨j,t,h,v⟩)
  let S_le:Finset (Fin w):=Finset.univ.filter (fun j=>R.a j≤t);have a4:S_le.Nonempty:=⟨⟨0,hw_pos⟩,mem_filter.mpr ⟨mem_univ _,h8.1⟩⟩;set j:Fin w:=S_le.max' a4;have b1:R.a j≤t:=(mem_filter.mp (max'_mem S_le a4)).2;by_cases h9 : ∃ i:Fin w,t=R.a i
  ·obtain⟨i,a9⟩:=h9
   by_cases h0 : 0 < i.val
   ·let ip:Fin w:=⟨i.val-1,by omega⟩
    have b0:ip.val+1<w:=by dsimp[ip];have:=i.isLt;omega
    have a6:_a hw_pos R.a ip=R.a i:=by unfold _a;rw[dif_pos b0];congr 1;ext;dsimp[ip];omega
    exact⟨ip,R.a i,⟨a6▸(h6 ip).1.le,a6.ge⟩,by rw[← a9,v]⟩
   ·have c9:i=⟨0,hw_pos⟩:=Fin.ext (by dsimp;omega)
    let il:Fin w:=⟨w-1,by omega⟩;have a6:_a hw_pos R.a il=R.a ⟨0,hw_pos⟩+2*π:=by unfold _a;rw[dif_neg (by dsimp[il];omega)]
    refine⟨il,R.a ⟨0,hw_pos⟩+2*π,⟨a6▸(h6 il).1.le,a6.ge⟩,?_⟩
    rw[Circle.exp_add,exp_two_pi,mul_one,← c9,← a9,v]
  ·push Not at h9
   have hbj_le':R.b j≤t:=by
    by_contra l;push Not at l
    exact a7 j ⟨lt_of_le_of_ne b1 (Ne.symm (h9 j)),l⟩
   have a0:t≤_a hw_pos R.a j:=by
    unfold _a;split_ifs with l
    ·by_contra a1;push Not at a1
     have a5:(⟨j.val+1,l⟩:Fin w)∈S_le :=mem_filter.mpr ⟨mem_univ _,a1.le⟩;have c6:=Finset.le_max' S_le _ a5;have:j.val+1≤j.val:=Fin.le_def.mp c6
     omega
    ·exact h8.2.le
   exact⟨j,t,⟨hbj_le',a0⟩,v⟩
 ·
  subst htz;obtain⟨i,s,hs,b2⟩:=mem_iUnion.mp a5;obtain⟨k,hk⟩:=exp_eq_exp.mp b2;have u:|s-t| < 2*π:=by
   have q:_a hw_pos R.a j≤R.a ⟨0,hw_pos⟩+2*π:=by
    unfold _a;split_ifs with l
    ·exact le_trans (R.hab ⟨j.val+1,l⟩).le (le_trans (e ⟨j.val+1,l⟩).2 (R.hwrap hw_pos).le)
    ·exact le_rfl
   have c7:R.a ⟨0,hw_pos⟩ < s:=lt_of_le_of_lt (e i).1 hs.1;have c4:s<R.a ⟨0,hw_pos⟩+2*π :=lt_trans hs.2 (lt_of_le_of_lt (e i).2 (R.hwrap hw_pos));have d0:R.a ⟨0,hw_pos⟩<t:=lt_of_lt_of_le (lt_of_le_of_lt (e j).1 (R.hab j)) ht.1;rw[abs_lt];exact⟨by linarith[ht.2],by linarith[ht.2]⟩
  have b4:k=0:=by
   have a2:s-t=(k:ℝ)*(2*π):=(by linarith);have c1:|(k:ℝ)| * (2*π)<2*π:=by
    have a3:(0:ℝ)<2*π:=by positivity
    calc |(k:ℝ)| * (2*π)=|(k:ℝ)| * |2*π|:=by rw[abs_of_pos a3]
     _ = |(k:ℝ)*(2*π)|:=(abs_mul _ _).symm
     _ = |s-t|:=by rw[← a2]
     _ < 2*π:=u
   have r:|(k:ℝ)| < 1:=(by nlinarith[pi_pos]);have c8:k<1:=(by exact_mod_cast (abs_lt.mp r).2);have c3:-1<k:=(by exact_mod_cast (abs_lt.mp r).1);omega
  have h7:s=t:=by simp[b4] at hk;linarith
  subst h7;rcases lt_trichotomy i j with l | rfl | a1
  ·have:=o i j l;linarith[hs.2,ht.1,R.hab j]
  ·linarith[hs.2,ht.1]
  ·have h1:_a hw_pos R.a j≤R.a i:=by
    unfold _a;have hj:j.val+1<w:=by have:=Fin.lt_def.mp a1;have:=i.isLt;omega
    rw[dif_pos hj];by_cases he : j.val+1=i.val
    ·have hf:(⟨j.val+1,hj⟩:Fin w)=i:=Fin.ext he;rw[hf]
    ·exact (lt_trans (R.hab ⟨j.val+1,hj⟩) (o ⟨j.val+1,hj⟩ i (by simp[Fin.lt_def];have:=Fin.lt_def.mp a1;omega))).le
   linarith[hs.1,ht.2]
lemma _bc (x:ℝ):‖Complex.exp (I*(x:ℂ))-1‖≤|x|:=by
 let f:ℝ→ℂ:=fun u=>Complex.exp (I*(u:ℂ));have e:∀ u∈Icc (min 0 x) (max 0 x),HasDerivWithinAt f (Complex.exp (I*(u:ℂ))*I) (Icc (min 0 x) (max 0 x)) u :=
  fun u _=>((by simpa using (ofRealCLM.hasDerivAt (x:=u)).const_mul I :HasDerivAt (fun r:ℝ=>I*(r:ℂ)) I u).cexp).hasDerivWithinAt
 have i:∀ u∈Icc (min 0 x) (max 0 x),‖Complex.exp (I*(u:ℂ))*I‖≤1:=fun u _=>by
  rw[norm_mul,norm_I,mul_one,mul_comm I,norm_exp_ofReal_mul_I]
 have j:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le e i (convex_Icc _ _) ⟨min_le_left _ _,le_max_left _ _⟩ ⟨min_le_right _ _,le_max_right _ _⟩;simpa[f,norm_eq_abs] using j
lemma _e8 {K:Knot} {w:ℕ} (R:_A K w) {l r:Fin w→ℝ} (hI_lt:∀ j,l j<r j) (hcomp_cover:∀ z:Circle,z∉(⋃ j:Fin w,exp '' Ioo (R.a j) (R.b j)) ↔∃ j:Fin w,∃ t∈Icc (l j) (r j),exp t=z) {n C₀:ℕ} {ε δ c_n:ℝ} (hε0:0<ε) (hε1:ε≤1) (hδ_lt_pi4:δ<π / 4) (hc_n_pos:0<c_n) {ψ:ℝ→ℝ} (hψ_cd:ContDiff ℝ ∞ ψ) (hψ_pos:∀ φ,0<deriv ψ φ) (hψ_shift:∀ φ,ψ (φ+2*π)=ψ φ+2*π) (G:Fin w→ℝ→ℝ × ℝ) (hG_fst:∀ j u,(G j u).1=_d (lift R.L u).2) (hG_da:∀ j,∀ u∈Icc (l j) (r j),DifferentiableAt ℝ (G j) u)
  (hG_imm:∀ j,∀ u∈Icc (l j) (r j),deriv (G j) u≠0)
  (hG_nt:∀ j₁ t₁ j₂ t₂ j₃ t₃,t₁∈Icc (l j₁) (r j₁) → t₂∈Icc (l j₂) (r j₂) → t₃∈Icc (l j₃) (r j₃) →G j₁ t₁=G j₂ t₂ → G j₁ t₁=G j₃ t₃→(j₁,t₁)=(j₂,t₂)∨(j₁,t₁)=(j₃,t₃)∨(j₂,t₂)=(j₃,t₃))
  (hG_trans:∀ j₁ t₁ j₂ t₂,t₁∈Icc (l j₁) (r j₁) → t₂∈Icc (l j₂) (r j₂)→(j₁,t₁)≠(j₂,t₂) →G j₁ t₁=G j₂ t₂→(deriv (G j₁) t₁).1*(deriv (G j₂) t₂).2-(deriv (G j₁) t₁).2*(deriv (G j₂) t₂).1≠0)
  (hG_fin:{p:ℝ × ℝ | ∃ j₁ u₁ j₂ u₂,u₁∈Icc (l j₁) (r j₁)∧u₂∈Icc (l j₂) (r j₂) ∧
   (j₁,u₁)≠(j₂,u₂)∧G j₁ u₁=p∧G j₂ u₂=p}.Finite)
  (hG_ncard:{p:ℝ × ℝ | ∃ j₁ u₁ j₂ u₂,u₁∈Icc (l j₁) (r j₁)∧u₂∈Icc (l j₂) (r j₂) ∧
   (j₁,u₁)≠(j₂,u₂)∧G j₁ u₁=p∧G j₂ u₂=p}.ncard≤C₀)
  (hP_on_I:∀ j,∀ u∈Icc (l j) (r j),
   let r_val:=1+((-1:ℝ)^n)*ε*(G j u).2;let α_val:=(π - δ)+c_n*(_d (lift R.L u).2-R.η);0<r_val∧α_val∈Icc (π - δ) (π+δ) ∧
   (diagramProjection ∘ _E R n ε hε0 hε1 ψ) (exp u)=(r_val*cos α_val,r_val*sin α_val)) :
  let P:Circle→ℝ × ℝ:=diagramProjection ∘ _E R n ε hε0 hε1 ψ;let U₁:Set Circle:=⋃ j:Fin w,exp '' Ioo (R.a j) (R.b j);(∀ t:ℝ,exp t∉U₁ → deriv (fun r=>P (exp r)) t≠0) ∧
  (∀ z₁ z₂ z₃:Circle,z₁∉U₁ → z₂∉U₁ → z₃∉U₁ → P z₁=P z₂ → P z₁=P z₃ → z₁=z₂∨z₁=z₃∨z₂=z₃) ∧
  (∀ s t:ℝ,exp s∉U₁ → exp t∉U₁ → exp s≠exp t → P (exp s)=P (exp t) →
   let u:=deriv (fun r=>P (exp r)) s;let v:=deriv (fun r=>P (exp r)) t;u.1*v.2-u.2*v.1≠0) ∧
  ({y:ℝ × ℝ | ∃ z₁ z₂:Circle,z₁∉U₁∧z₂∉U₁∧z₁≠z₂∧P z₁=y∧P z₂=y}.Finite ∧
   {y:ℝ × ℝ | ∃ z₁ z₂:Circle,z₁∉U₁∧z₂∉U₁∧z₁≠z₂∧P z₁=y∧P z₂=y}.ncard≤C₀):=by
 set b0:Knot:=_E R n ε hε0 hε1 ψ;set P:Circle→ℝ × ℝ:=diagramProjection ∘ b0;set U₁:Set Circle:=⋃ j:Fin w,exp '' Ioo (R.a j) (R.b j);let Θ:ℝ→ℝ:=fun u=>_d (lift R.L u).2;let e:ℝ→ℝ:=fun u=>(π - δ)+c_n*(Θ u-R.η);have i:∀ j₁ u₁ j₂ u₂,u₁∈Icc (l j₁) (r j₁) → u₂∈Icc (l j₂) (r j₂) →
   (P (exp u₁)=P (exp u₂)↔G j₁ u₁=G j₂ u₂):=by
  intro j₁ u₁ j₂ u₂ h4 h6;obtain⟨e3,d8,e0⟩:=hP_on_I j₁ u₁ h4;obtain⟨e2,d5,e5⟩:=hP_on_I j₂ u₂ h6;rw[e0,e5,_au e3 e2];constructor
  ·rintro⟨d9,c9⟩
   have b4:e u₁=e u₂ :=
    _Y (by rw[abs_lt];constructor <;> linarith[d8.1,d8.2,d5.1,d5.2,hδ_lt_pi4,pi_pos]) c9
   have b6:Θ u₁=Θ u₂:=by
    dsimp only[e] at b4;have h1:c_n*(Θ u₁ - R.η)=c_n*(Θ u₂ - R.η):=(by linarith);linarith[mul_left_cancel₀ hc_n_pos.ne' h1]
   have c5:(G j₁ u₁).2=(G j₂ u₂).2:=by
    have h1:((-1:ℝ)^n*ε)*(G j₁ u₁).2=((-1:ℝ)^n*ε)*(G j₂ u₂).2:=(by linarith);exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero n (by norm_num)) hε0.ne') h1
   exact Prod.ext (by rw[hG_fst,hG_fst];exact b6) c5
  ·intro h5
   have h1:Θ u₁=Θ u₂:=by dsimp only[Θ];rw[← hG_fst j₁ u₁,← hG_fst j₂ u₂];exact congrArg Prod.fst h5
   have h2:(G j₁ u₁).2=(G j₂ u₂).2:=congrArg Prod.snd h5;exact⟨by rw[h2],by dsimp only[Θ] at h1;rw[h1]⟩
 have o:∀ j,∀ u∈Icc (l j) (r j),
   let r_val:=1+((-1:ℝ)^n)*ε*(G j u).2;let dr:=((-1:ℝ)^n)*ε*(deriv (G j) u).2;let dα:=c_n*(deriv (G j) u).1;deriv (fun r=>P (exp r)) u =
    (dr*cos (e u)-r_val*dα*sin (e u),
     dr*sin (e u)+r_val*dα*cos (e u)):=by
  intro j u hu;have c1:DifferentiableAt ℝ (fun r=>P (exp r)) u:=by
   have h7:ContDiff ℝ ∞ (lift b0):=by
    have h1:IsotopicIn axisComplement R.L (_B ψ R.L) :=
     _b8 hψ_cd hψ_shift hψ_pos R.smooth R.inAxis
    have c4:IsSmoothKnot (_B ψ R.L):=by obtain⟨H,-,b9,-,a7⟩:=h1;rw[← b9];exact (a7 1 ⟨zero_le_one,le_rfl⟩).1
    have h2:IsotopicIn axisComplement (_B ψ R.L)
      (_bo ε hε0 hε1 (_B ψ R.L) (_s ψ R.inAxis)) :=
     _cv hε0 hε1 c4 (_s ψ R.inAxis)
    have c0:IsSmoothKnot (_bo ε hε0 hε1 (_B ψ R.L) (_s ψ R.inAxis)):=by obtain⟨H,-,b9,-,a7⟩:=h2;rw[← b9];exact (a7 1 ⟨zero_le_one,le_rfl⟩).1
    exact (_b9 c0 (_V hε0 hε1 _)).2.1
   have a0:1-(lift b0 u).1.re≠0 :=sub_ne_zero.mpr (Ne.symm (_ac (_4 R n hε0 hε1 ψ _)));have d3:=(reCLM.contDiff.comp (contDiff_snd.comp h7)).differentiable (by decide) u;have c6:=(imCLM.contDiff.comp (contDiff_snd.comp h7)).differentiable (by decide) u;have b2:DifferentiableAt ℝ (fun r=>1-(lift b0 r).1.re) u :=(contDiff_const.sub (reCLM.contDiff.comp (contDiff_fst.comp h7))).differentiable (by decide) u;exact (d3.div b2 a0).prodMk (c6.div b2 a0)
  let b1:ℝ→ℝ:=fun t=>1+((-1:ℝ)^n)*ε*(G j t).2;have a1:=hG_da j u hu;have a3:DifferentiableAt ℝ (fun t=>(G j t).1) u:=differentiableAt_fst.comp u a1;have a2:DifferentiableAt ℝ (fun t=>(G j t).2) u:=differentiableAt_snd.comp u a1;have h9:HasDerivAt b1 (((-1:ℝ)^n)*ε*deriv (fun t=>(G j t).2) u) u:=by simpa[b1] using (a2.hasDerivAt.const_mul (((-1:ℝ)^n)*ε)).const_add 1
  have h8:HasDerivAt e (c_n*deriv (fun t=>(G j t).1) u) u:=by
   have e4:e=fun t=>(π - δ)+c_n*((G j t).1-R.η):=by funext t;dsimp only[e,Θ];rw[hG_fst]
   rw[e4];simpa using ((a3.hasDerivAt.sub_const R.η).const_mul c_n).const_add (π - δ)
  have a8:deriv (G j) u=(deriv (fun t=>(G j t).1) u,deriv (fun t=>(G j t).2) u) :=(a3.hasDerivAt.prodMk a2.hasDerivAt).deriv;have a5:DifferentiableAt ℝ (fun t=>(b1 t*cos (e t),b1 t*sin (e t))) u :=
   (h9.differentiableAt.mul (differentiableAt_cos.comp u h8.differentiableAt)).prodMk
    (h9.differentiableAt.mul (differentiableAt_sin.comp u h8.differentiableAt))
  rw[_aa (hI_lt j) hu c1 a5 (fun t ht=>(hP_on_I j t ht).2.2),
    _a0 h9.differentiableAt h8.differentiableAt,h9.deriv,h8.deriv,a8]
 have q:∀ s u:ℝ,exp s=exp u →
   deriv (fun r=>P (exp r)) s=deriv (fun r=>P (exp r)) u:=by
  intro s u e1;obtain⟨k,hk⟩:=exp_eq_exp.mp e1;set c:=(k:ℝ)*(2*π);have c3:s=u+c:=by dsimp only[c];linarith
  have d4:(fun r=>P (exp (r+c)))=fun r=>P (exp r):=by funext r;rw[_q r k]
  rw[c3,← deriv_comp_add_const (fun r=>P (exp r)) c u,d4]
 refine⟨?_,?_,?_,?_⟩
 ·intro t ht
  obtain⟨j,u,hu,a6⟩:=(hcomp_cover (exp t)).mp ht;rw[q t u a6.symm,o j u hu];intro h0;have h1:=congrArg Prod.fst h0;have h2:=congrArg Prod.snd h0;simp only[fst_zero,snd_zero] at h1 h2
  set r_val:=1+((-1:ℝ)^n)*ε*(G j u).2;set dr:=((-1:ℝ)^n)*ε*(deriv (G j) u).2;set dα:=c_n*(deriv (G j) u).1;have a9:0<r_val:=(hP_on_I j u hu).1;have c7:dr=0:=by
   have h3:cos (e u)*(dr*cos (e u)-r_val*dα*sin (e u)) +
     sin (e u)*(dr*sin (e u)+r_val*dα*cos (e u))=dr:=by
    linear_combination dr*sin_sq_add_cos_sq (e u)
   rw[h1,h2] at h3;simp only[mul_zero,add_zero] at h3;exact h3.symm
  have d0:r_val*dα=0:=by
   have h3:-sin (e u)*(dr*cos (e u)-r_val*dα*sin (e u)) +
     cos (e u)*(dr*sin (e u)+r_val*dα*cos (e u))=r_val*dα:=by
    linear_combination (r_val*dα)*sin_sq_add_cos_sq (e u)
   rw[h1,h2] at h3;simp only[mul_zero,add_zero] at h3;exact h3.symm
  have b8:(deriv (G j) u).2=0:=by
   rcases mul_eq_zero.mp c7 with h | h
   ·exact absurd h (mul_ne_zero (pow_ne_zero n (by norm_num)) hε0.ne')
   ·exact h
  have b5:(deriv (G j) u).1=0:=by
   have hdα0':dα=0:=(mul_eq_zero.mp d0).resolve_left a9.ne';exact (mul_eq_zero.mp hdα0').resolve_left hc_n_pos.ne'
  exact hG_imm j u hu (Prod.ext b5 b8)
 ·intro z₁ z₂ z₃ hz₁ hz₂ hz₃ h12 h13
  obtain⟨j₁,u₁,h4,rfl⟩:=(hcomp_cover z₁).mp hz₁;obtain⟨j₂,u₂,h6,rfl⟩:=(hcomp_cover z₂).mp hz₂;obtain⟨j₃,u₃,d2,rfl⟩:=(hcomp_cover z₃).mp hz₃;rcases hG_nt j₁ u₁ j₂ u₂ j₃ u₃ h4 h6 d2 ((i j₁ u₁ j₂ u₂ h4 h6).mp h12)
   ((i j₁ u₁ j₃ u₃ h4 d2).mp h13) with h | h | h
  ·left;exact congrArg exp (congrArg Prod.snd h)
  ·right;left;exact congrArg exp (congrArg Prod.snd h)
  ·right;right;exact congrArg exp (congrArg Prod.snd h)
 ·intro s t hs ht c2 hEq
  obtain⟨j₁,u₁,h4,b7⟩:=(hcomp_cover (exp s)).mp hs;obtain⟨j₂,u₂,h6,a6⟩:=(hcomp_cover (exp t)).mp ht;have hne':(j₁,u₁)≠(j₂,u₂):=fun h=>c2 (b7.symm.trans ((congrArg exp (congrArg Prod.snd h)).trans a6));have h5:G j₁ u₁=G j₂ u₂:=(i j₁ u₁ j₂ u₂ h4 h6).mp (by rwa[b7,a6]);dsimp only;rw[q s u₁ b7.symm,q t u₂ a6.symm,o j₁ u₁ h4,o j₂ u₂ h6];dsimp only;have d1:(G j₁ u₁).1=(G j₂ u₂).1:=congrArg Prod.fst h5;have d7:(G j₁ u₁).2=(G j₂ u₂).2:=congrArg Prod.snd h5;have c8:e u₁=e u₂:=by dsimp only[e];rw[show Θ u₁=Θ u₂ by dsimp only[Θ];rw[← hG_fst j₁ u₁,← hG_fst j₂ u₂];exact d1]
  rw[d7,c8];set r_val:=1+((-1:ℝ)^n)*ε*(G j₂ u₂).2;have a4 :(((-1:ℝ)^n)*ε*(deriv (G j₁) u₁).2*cos (e u₂) - r_val*(c_n*(deriv (G j₁) u₁).1)*sin (e u₂)) *(((-1:ℝ)^n)*ε*(deriv (G j₂) u₂).2*sin (e u₂) +r_val*(c_n*(deriv (G j₂) u₂).1)*cos (e u₂)) - (((-1:ℝ)^n)*ε*(deriv (G j₁) u₁).2*sin (e u₂) +r_val*(c_n*(deriv (G j₁) u₁).1)*cos (e u₂)) *(((-1:ℝ)^n)*ε*(deriv (G j₂) u₂).2*cos (e u₂) - r_val*(c_n*(deriv (G j₂) u₂).1)*sin (e u₂)) =
    -((-1:ℝ)^n)*ε*r_val*c_n *
     ((deriv (G j₁) u₁).1*(deriv (G j₂) u₂).2-(deriv (G j₁) u₁).2*(deriv (G j₂) u₂).1):=by
   linear_combination -((-1:ℝ)^n*ε*r_val*c_n *((deriv (G j₁) u₁).1*(deriv (G j₂) u₂).2-(deriv (G j₁) u₁).2*(deriv (G j₂) u₂).1)) *sin_sq_add_cos_sq (e u₂)
  rw[a4];exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero n (by norm_num))) hε0.ne') (hP_on_I j₂ u₂ h6).1.ne') hc_n_pos.ne') (hG_trans j₁ u₁ j₂ u₂ h4 h6 hne' h5)
 ·let Φ:ℝ × ℝ→ℝ × ℝ:=fun p =>
   let r_val:=1+((-1:ℝ)^n)*ε*p.2;let α_val:=(π - δ)+c_n*(p.1-R.η);(r_val*cos α_val,r_val*sin α_val)
  let S_G:={p:ℝ × ℝ | ∃ j₁ u₁ j₂ u₂,u₁∈Icc (l j₁) (r j₁)∧u₂∈Icc (l j₂) (r j₂) ∧
   (j₁,u₁)≠(j₂,u₂)∧G j₁ u₁=p∧G j₂ u₂=p}
  let d6:={y:ℝ × ℝ | ∃ z₁ z₂:Circle,z₁∉U₁∧z₂∉U₁∧z₁≠z₂∧P z₁=y∧P z₂=y};have b3:d6⊆Φ '' S_G:=by
   rintro y ⟨z₁,z₂,hz₁,hz₂,c2,hP1,hP2⟩
   obtain⟨j₁,u₁,h4,rfl⟩:=(hcomp_cover z₁).mp hz₁;obtain⟨j₂,u₂,h6,rfl⟩:=(hcomp_cover z₂).mp hz₂;have hne':(j₁,u₁)≠(j₂,u₂):=fun h=>c2 (congrArg exp (congrArg Prod.snd h));have h5:G j₁ u₁=G j₂ u₂:=(i j₁ u₁ j₂ u₂ h4 h6).mp (hP1.trans hP2.symm);refine⟨G j₁ u₁,⟨j₁,u₁,j₂,u₂,h4,h6,hne',rfl,h5.symm⟩,?_⟩
   have hΦ:Φ (G j₁ u₁)=P (exp u₁):=by dsimp only[Φ];rw[hG_fst j₁ u₁];exact (hP_on_I j₁ u₁ h4).2.2.symm
   exact hΦ.trans hP1
  refine⟨(hG_fin.image Φ).subset b3,?_⟩
  calc d6.ncard≤(Φ '' S_G).ncard:=ncard_le_ncard b3 (hG_fin.image Φ)
   _ ≤ S_G.ncard:=ncard_image_le hG_fin
   _ ≤ C₀:=hG_ncard
lemma _dr {K:Knot} {w:ℕ} (R:_A K w) (hw:2≤w) :
  ∃(N₂ C₀:ℕ),1≤N₂ ∧
   ∀(n:ℕ),N₂≤n →
    ∀(hε0:0<1/((n:ℝ)^2+100)) (hε1:1/((n:ℝ)^2+100)≤1) (ψ:ℝ→ℝ),ContDiff ℝ ∞ ψ→(∀ φ,0<deriv ψ φ) →(∀ φ,ψ (φ+2*π)=ψ φ+2*π) →(∀ φ∈Icc R.η (2*π - R.η),ψ φ=(π - 1/((n:ℝ)^2+100))+(2*(1/((n:ℝ)^2+100))/(2*π - 2*R.η))*(φ - R.η)) →
     let P:Circle→ℝ × ℝ:=diagramProjection ∘ _E R n (1/((n:ℝ)^2+100)) hε0 hε1 ψ;let U₁:Set Circle:=⋃ j:Fin w,exp '' Ioo (R.a j) (R.b j);(∀ t:ℝ,exp t∉U₁ → deriv (fun r=>P (exp r)) t≠0) ∧
     (∀ z₁ z₂ z₃:Circle,z₁∉U₁ → z₂∉U₁ → z₃∉U₁ → P z₁=P z₂ → P z₁=P z₃ → z₁=z₂∨z₁=z₃∨z₂=z₃) ∧
     (∀ s t:ℝ,exp s∉U₁ → exp t∉U₁ → exp s≠exp t → P (exp s)=P (exp t) →
      let u:=deriv (fun r=>P (exp r)) s;let v:=deriv (fun r=>P (exp r)) t;u.1*v.2-u.2*v.1≠0) ∧
     ({y:ℝ × ℝ | ∃ z₁ z₂:Circle,z₁∉U₁∧z₂∉U₁∧z₁≠z₂∧P z₁=y∧P z₂=y}.Finite ∧
      {y:ℝ × ℝ | ∃ z₁ z₂:Circle,z₁∉U₁∧z₂∉U₁∧z₁≠z₂∧P z₁=y∧P z₂=y}.ncard≤C₀):=by
 classical
 have hw_pos:0<w:=by omega
 obtain⟨h6,d2,hcomp_cover⟩:=_bu R hw;let l:Fin w→ℝ:=R.b;let r:Fin w→ℝ:=_a hw_pos R.a;have f2:∀ j,InjOn exp (Icc (l j) (r j)):=fun j=>_ao (h6 j).2;set U₁:Set Circle:=⋃ j:Fin w,exp '' Ioo (R.a j) (R.b j);have a5:∀ j,∀ t∈Icc (l j) (r j),R.η≤|Complex.arg (lift R.L t).2|∧_d (lift R.L t).2∈Icc R.η (2*π - R.η) ∧
   ¬((lift R.L t).2.im=0∧0<(lift R.L t).2.re):=by
  intro j t ht;have d5:exp t∉U₁:=(hcomp_cover (exp t)).mpr ⟨j,t,ht,rfl⟩;have d8:R.η≤|Complex.arg (lift R.L t).2|:=by
   by_cases i6 : exp t∈⋃ k:Fin w,exp '' Icc (R.a k) (R.b k)
   ·obtain⟨k,u,hu,i1⟩:=mem_iUnion.mp i6
    have d0:lift R.L t=lift R.L u:=(by simp[lift,i1]);rw[d0];have i2:u=R.a k∨u=R.b k:=by
     rcases eq_or_lt_of_le hu.1 with rfl | hgt; · exact Or.inl rfl
     rcases eq_or_lt_of_le hu.2 with rfl | hlt; · exact Or.inr rfl
     exact absurd (mem_iUnion.mpr ⟨k,⟨u,⟨hgt,hlt⟩,i1⟩⟩:exp t∈U₁) d5
    have g2:=R.hstrand_re k u hu;have h9:(lift R.L u).2≠0:=R.inAxis (exp u);have f9:=_Q (φ₀:=0) (by simpa using g2);have d1:Complex.exp (I*(Complex.arg (lift R.L u).2:ℂ))=phase (lift R.L u).2:=by
     rw[phase,if_neg h9,mul_comm I,eq_div_iff (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h9)),mul_comm];exact norm_mul_exp_arg_mul_I _
    obtain⟨m,hm⟩:=exp_eq_exp_iff_exists_int.mp (d1.trans f9.symm);have g4:Complex.arg (lift R.L u).2=_b 0 (lift R.L u).2+(m:ℝ)*(2*π):=by
     have hc:(Complex.arg (lift R.L u).2:ℂ)*I =
       ((_b 0 (lift R.L u).2+(m:ℝ)*(2*π):ℝ):ℂ)*I:=by push_cast;linear_combination hm
     exact ofReal_injective (mul_right_cancel₀ I_ne_zero hc)
    have a3:|_b 0 (lift R.L u).2|=R.η:=by
     rcases i2 with rfl | rfl <;> rcases R.hstrand_end k with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> simp[ha,hb,abs_of_pos R.hη_pos]
    have j7:m=0:=by
     have h1:=neg_pi_lt_arg (lift R.L u).2;have h2:=arg_le_pi (lift R.L u).2;have j1:=(abs_le.mp a3.le).1;have j6:=(abs_le.mp a3.le).2;have l0:m<1:=(by exact_mod_cast (show (m:ℝ)<1 by nlinarith[pi_pos,R.hη_lt]));have k9:-1 < m:=(by exact_mod_cast (show (-1:ℝ)<(m:ℝ) by nlinarith[pi_pos,R.hη_lt]));omega
    rw[g4,j7];simp[a3]
   ·exact (R.hout_arg (exp t) i6).le
  have i4:¬((lift R.L t).2.im=0∧0<(lift R.L t).2.re):=by
   rintro⟨j8,g2⟩
   have h0:Complex.arg (lift R.L t).2=0:=arg_eq_zero_iff.mpr ⟨g2.le,j8⟩;rw[h0,abs_zero] at d8;linarith[R.hη_pos]
  exact⟨d8,_3 (R.inAxis _) R.hη_pos d8,i4⟩
 let F:Fin w→ℝ→ℝ × ℝ:=fun _ t=>(_d (lift R.L t).2,(lift R.L t).1.re);have b7:∀ j,∀ t∈Icc (l j) (r j),ContDiffAt ℝ ∞ (fun u=>_d (lift R.L u).2) t:=fun j t ht =>
  ContDiffAt.comp (g:=_d) (f:=fun u=>(lift R.L u).2) t
   (_a8 (R.inAxis _) (a5 j t ht).2.2) (contDiff_snd.comp R.smooth.2.1).contDiffAt
 have g0:∀ j,∀ t∈Icc (l j) (r j),ContDiffAt ℝ ∞ (F j) t:=fun j t ht =>
  (b7 j t ht).prodMk (reCLM.contDiff.comp (contDiff_fst.comp R.smooth.2.1)).contDiffAt
 have i:∀ {j₁ t₁ j₂ t₂},t₁∈Icc (l j₁) (r j₁) → t₂∈Icc (l j₂) (r j₂) →
   (j₁,t₁)≠(j₂,t₂) → exp t₁≠exp t₂:=by
  intro j₁ t₁ j₂ t₂ h1 h2 h9 f5;by_cases hj : j₁=j₂
  ·subst hj;exact h9 (Prod.ext rfl (f2 j₁ h1 h2 f5))
  ·exact disjoint_left.mp (d2 j₁ j₂ hj) ⟨t₁,h1,rfl⟩ ⟨t₂,h2,f5.symm⟩
 have e5:{y:ℝ × ℝ | ∃ j₁ t₁ j₂ t₂,t₁∈Icc (l j₁) (r j₁)∧t₂∈Icc (l j₂) (r j₂) ∧
   (j₁,t₁)≠(j₂,t₂)∧F j₁ t₁=y∧F j₂ t₂=y}.Finite:=by
  refine R.hcomp_fin.subset ?_
  rintro y ⟨j₁,t₁,j₂,t₂,h1,h2,h9,hf1,hf2⟩
  exact⟨exp t₁,exp t₂,(hcomp_cover _).mpr ⟨j₁,t₁,h1,rfl⟩,(hcomp_cover _).mpr ⟨j₂,t₂,h2,rfl⟩,i h1 h2 h9,hf1,hf2⟩
 obtain⟨δ_2d,b8,k3⟩:=_c9 hw_pos (fun j=>(h6 j).1) g0 (fun j t ht=>R.hcomp_imm (exp t) ((hcomp_cover _).mpr ⟨j,t,ht,rfl⟩) t rfl)
  (fun j₁ t₁ j₂ t₂ j₃ t₃ h1 h2 h3 h12 h13=>by
   rcases R.hcomp_no_triple (exp t₁) (exp t₂) (exp t₃)
    ((hcomp_cover _).mpr ⟨j₁,t₁,h1,rfl⟩) ((hcomp_cover _).mpr ⟨j₂,t₂,h2,rfl⟩)
    ((hcomp_cover _).mpr ⟨j₃,t₃,h3,rfl⟩) h12 h13 with h | h | h
   ·left;by_contra h9;exact i h1 h2 h9 h
   ·right;left;by_contra h9;exact i h1 h3 h9 h
   ·right;right;by_contra h9;exact i h2 h3 h9 h)
  (fun j₁ t₁ j₂ t₂ h1 h2 h9 f7=>R.hcomp_trans t₁ t₂
   ((hcomp_cover _).mpr ⟨j₁,t₁,h1,rfl⟩) ((hcomp_cover _).mpr ⟨j₂,t₂,h2,rfl⟩)
   (i h1 h2 h9) f7) e5
 set C₀:ℕ:={y:ℝ × ℝ | ∃ j₁ t₁ j₂ t₂,t₁∈Icc (l j₁) (r j₁)∧t₂∈Icc (l j₂) (r j₂) ∧
  (j₁,t₁)≠(j₂,t₂)∧F j₁ t₁=y∧F j₂ t₂=y}.ncard
 have c4:∀ j,∃ M≥0,∀ t∈Icc (l j) (r j),|deriv (fun u=>_d (lift R.L u).2) t|≤M:=fun j=>by
  have b6:ContinuousOn (fun t=>|deriv (fun u=>_d (lift R.L u).2) t|) (Icc (l j) (r j)):=fun t ht =>
   (((b7 j t ht).fderiv_right (m:=0) (by decide)).continuousAt.clm_apply continuousAt_const).abs.continuousWithinAt
  obtain⟨tm,-,g3⟩:=isCompact_Icc.exists_isMaxOn ⟨l j,le_rfl,(h6 j).1.le⟩ b6;exact⟨|deriv (fun u=>_d (lift R.L u).2) tm|,abs_nonneg _,fun t ht=>g3 ht⟩
 choose MΘ_j hMΘ_nn hMΘ_le using c4;set M_Θ:ℝ:=Finset.univ.sup' ⟨⟨0,hw_pos⟩,mem_univ _⟩ MΘ_j;have i3:0≤M_Θ:=le_trans (hMΘ_nn ⟨0,hw_pos⟩) (Finset.le_sup' MΘ_j (mem_univ _));have e2:∀ j,∀ t∈Icc (l j) (r j),|deriv (fun u=>_d (lift R.L u).2) t|≤M_Θ:=fun j t ht =>
  le_trans (hMΘ_le j t ht) (Finset.le_sup' MΘ_j (mem_univ j))
 have b2:∀ j,∃ M≥0,∀ t∈Icc (l j) (r j),‖deriv (fun u=>(lift R.L u).1) t‖≤M:=fun j=>by
  have j9:ContDiff ℝ ∞ (fun u=>(lift R.L u).1):=contDiff_fst.comp R.smooth.2.1;have b6:Continuous (fun t=>‖deriv (fun u=>(lift R.L u).1) t‖) :=
   ((j9.fderiv_right (m:=0) (by decide)).continuous.clm_apply continuous_const).norm
  obtain⟨tm,-,g3⟩:=isCompact_Icc.exists_isMaxOn ⟨l j,le_rfl,(h6 j).1.le⟩ b6.continuousOn;exact⟨‖deriv (fun u=>(lift R.L u).1) tm‖,norm_nonneg _,fun t ht=>g3 ht⟩
 choose Mz1_j hMz1_nn hMz1_le using b2;set M_z1:ℝ:=Finset.univ.sup' ⟨⟨0,hw_pos⟩,mem_univ _⟩ Mz1_j;have i0:0≤M_z1:=le_trans (hMz1_nn ⟨0,hw_pos⟩) (Finset.le_sup' Mz1_j (mem_univ _));have a6:∀ j,∀ t∈Icc (l j) (r j),‖deriv (fun u=>(lift R.L u).1) t‖≤M_z1:=fun j t ht =>
  le_trans (hMz1_le j t ht) (Finset.le_sup' Mz1_j (mem_univ j))
 have c0:0<2*π - 2*R.η:=by linarith[R.hη_lt,pi_pos]
 set K_err:ℝ:=4+1+20*(2*M_Θ / (2*π - 2*R.η)+M_z1)+2*M_Θ / (2*π - 2*R.η)+M_z1+1;have i7:0<K_err:=by positivity
 obtain⟨N₀,k1⟩:=exists_nat_gt (K_err / δ_2d);refine⟨max 1 N₀,C₀,le_max_left 1 N₀,?_⟩
 intro n hn hε0 hε1 ψ hψ_cd hψ_pos hψ_shift hψ_aff;have h5:(0:ℝ)<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
 have g1:K_err / δ_2d<(n:ℝ):=lt_of_lt_of_le k1 (by exact_mod_cast le_trans (le_max_right 1 N₀) hn);set δ:ℝ:=1/((n:ℝ)^2+100);set ε:ℝ:=1/((n:ℝ)^2+100);have f4:ε≤1/4:=by dsimp only[ε];rw[div_le_div_iff₀ (by positivity) (by norm_num)];nlinarith
 have b3:δ<π / 4:=by
  have:δ≤1/100:=by dsimp only[δ];rw[div_le_div_iff₀ (by positivity) (by norm_num)];nlinarith
  linarith[pi_gt_three]
 have c3:(n:ℝ)*δ≤1/(n:ℝ):=by dsimp only[δ];rw[mul_one_div,div_le_div_iff₀ (by positivity) h5];nlinarith
 have a4:ε≤1/(n:ℝ):=by dsimp only[ε];rw[div_le_div_iff₀ (by positivity) h5];nlinarith[show (1:ℝ)≤(n:ℝ) by exact_mod_cast (show 1≤n by omega)]
 have g9:K_err/(n:ℝ)<δ_2d:=by rw[div_lt_iff₀ h5];have:=(div_lt_iff₀ b8).mp g1;linarith
 set j3:Knot:=_E R n ε hε0 hε1 ψ;set P:Circle→ℝ × ℝ:=diagramProjection ∘ j3;set c_n:ℝ:=2*δ / (2*π - 2*R.η);have h8:0<c_n:=div_pos (by positivity) c0;have e8:(n:ℝ)*c_n≤(2/(2*π - 2*R.η))*(1/(n:ℝ)):=by
  dsimp only[c_n];have h1:(n:ℝ)*(2*δ / (2*π - 2*R.η))=(2/(2*π - 2*R.η))*((n:ℝ)*δ):=by ring
  rw[h1];exact mul_le_mul_of_nonneg_left c3 (by positivity)
 let Θ:ℝ→ℝ:=fun u=>_d (lift R.L u).2;let a0:ℝ→ℝ:=fun u=>(π - δ)+c_n*(Θ u-R.η);let q:ℝ→ℝ:=fun u=>(n:ℝ)*(a0 u - π);let e:ℝ→ℂ:=fun u=>(((-1:ℝ)^n:ℝ):ℂ)*(Complex.exp (I*(q u:ℂ))*(lift R.L u).1);let G:Fin w→ℝ→ℝ × ℝ:=fun _ u=>(Θ u,((-1:ℝ)^n)*((_g ((ε:ℂ)*e u)-1) / ε));have b9:∀ u:ℝ,Complex.exp (I*(((n:ℝ)*a0 u:ℝ):ℂ))*(lift R.L u).1=e u:=fun u=>by
  dsimp only[e,q];have h1:Complex.exp (I*(((n:ℝ)*a0 u:ℝ):ℂ)) =
    Complex.exp (I*(((n:ℝ)*π:ℝ):ℂ))*Complex.exp (I*(((n:ℝ)*(a0 u - π):ℝ):ℂ)):=by
   rw[← Complex.exp_add];congr 1;push_cast;ring
  have h2:Complex.exp (I*(((n:ℝ)*π:ℝ):ℂ))=(((-1:ℝ)^n:ℝ):ℂ):=by rw[show I*(((n:ℝ)*π:ℝ):ℂ)=(n:ℕ)*(π*I) by push_cast;ring,Complex.exp_nat_mul,exp_pi_mul_I];push_cast;rfl
  rw[h1,h2,mul_assoc]
 have h7:∀ u:ℝ,‖e u‖≤1:=fun u=>by
  dsimp only[e];rw[norm_mul,norm_real,norm_eq_abs,abs_pow,abs_neg,abs_one,one_pow,one_mul,norm_mul,mul_comm I,norm_exp_ofReal_mul_I,one_mul];have i9:‖(lift R.L u).1‖^2+‖(lift R.L u).2‖^2=1:=(R.L (exp u)).property;nlinarith[norm_nonneg (lift R.L u).1,sq_nonneg ‖(lift R.L u).2‖]
 have b1:∀ j,∀ u∈Icc (l j) (r j),
   let b5:=1+((-1:ℝ)^n)*ε*(G j u).2;0<b5∧a0 u∈Icc (π - δ) (π+δ) ∧
   P (exp u)=(b5*cos (a0 u),b5*sin (a0 u)):=by
  intro j u hu;have hΘ:=a5 j u hu;have f9:Complex.exp (I*(Θ u:ℂ))=phase (R.L (exp u)).val.2 :=
   _Z (R.inAxis _) hΘ.2.2
  have e7:=_5 R n hε0 hε1 hψ_shift (exp u) f9;have g7:ψ (Θ u)=a0 u:=hψ_aff (Θ u) hΘ.2.1;have e0:1+((-1:ℝ)^n)*ε*(G j u).2=_g ((ε:ℂ)*e u):=by
   dsimp only[G];have i5:((-1:ℝ)^n)*((-1:ℝ)^n)=1:=by rw[← mul_pow];norm_num
   have h1:((-1:ℝ)^n)*ε*(((-1:ℝ)^n)*((_g ((ε:ℂ)*e u)-1) / ε)) =
     ((-1:ℝ)^n*(-1:ℝ)^n)*(ε*((_g ((ε:ℂ)*e u)-1) / ε)):=by ring
   rw[h1,i5,one_mul,mul_div_cancel₀ _ hε0.ne'];ring
  have a2:a0 u∈Icc (π - δ) (π+δ):=by
   dsimp only[a0];have j1:0≤c_n*(Θ u-R.η):=mul_nonneg h8.le (by linarith[hΘ.2.1.1]);have j6:c_n*(Θ u-R.η)≤2*δ:=by
    have h1:=mul_le_mul_of_nonneg_left (show Θ u-R.η≤2*π - 2*R.η by linarith[hΘ.2.1.2]) h8.le;dsimp only[c_n] at h1;rwa[div_mul_cancel₀ _ c0.ne'] at h1
   exact⟨by linarith,by linarith⟩
  have j5:Complex.exp (I*(((n:ℝ)*a0 u:ℝ):ℂ))*(R.L (exp u)).val.1=e u:=b9 u;dsimp only at e7;rw[g7,j5] at e7;exact⟨e0.symm▸e7.1,a2,e0.symm▸e7.2⟩
 have o:∀ j,∀ u∈Icc (l j) (r j),
   DifferentiableAt ℝ (G j) u∧‖G j u-F j u‖<δ_2d∧‖deriv (G j) u-deriv (F j) u‖<δ_2d:=by
  intro j u hu;have a9:DifferentiableAt ℝ Θ u:=(b7 j u hu).differentiableAt (by decide);have c2:DifferentiableAt ℝ (fun r=>(lift R.L r).1) u:=(contDiff_fst.comp R.smooth.2.1).differentiable (by decide) u;have f6:HasDerivAt q ((n:ℝ)*c_n*deriv Θ u) u:=by
   have h1:HasDerivAt a0 (c_n*deriv Θ u) u:=(by simpa[a0] using ((a9.hasDerivAt.sub_const R.η).const_mul c_n).const_add (π - δ));have h2:=(h1.sub_const π).const_mul (n:ℝ);rw[← mul_assoc] at h2;exact h2
  have d9:HasDerivAt (fun r=>Complex.exp (I*(q r:ℂ)))
    (Complex.exp (I*(q u:ℂ))*(I*(((n:ℝ)*c_n*deriv Θ u:ℝ):ℂ))) u:=by
   have h1:HasDerivAt (fun r=>I*(q r:ℂ)) (I*(((n:ℝ)*c_n*deriv Θ u:ℝ):ℂ)) u:=(by simpa using (ofRealCLM.hasFDerivAt.comp_hasDerivAt u f6).const_mul I);exact h1.cexp
  have a8:HasDerivAt e
    ((((-1:ℝ)^n:ℝ):ℂ)*((Complex.exp (I*(q u:ℂ)) *(I*(((n:ℝ)*c_n*deriv Θ u:ℝ):ℂ)))*(lift R.L u).1 +
     Complex.exp (I*(q u:ℂ))*deriv (fun r=>(lift R.L r).1) u)) u :=
   (d9.mul c2.hasDerivAt).const_mul _
  have b0:DifferentiableAt ℝ (fun r=>(_g ((ε:ℂ)*e r)-1) / ε) u:=by
   have b4:DifferentiableAt ℝ (fun r=>(ε:ℂ)*e r) u:=a8.differentiableAt.const_mul _;have i8:‖(ε:ℂ)*e u‖<1:=by
    rw[norm_mul,norm_real,norm_eq_abs,abs_of_pos hε0];nlinarith[h7 u,norm_nonneg (e u)]
   have e9:0<1-‖(ε:ℂ)*e u‖^2:=(by nlinarith[norm_nonneg ((ε:ℂ)*e u)]);have c7:0<1-((ε:ℂ)*e u).re:=(by linarith[re_le_norm ((ε:ℂ)*e u)]);have e3:DifferentiableAt ℝ (fun r=>‖(ε:ℂ)*e r‖^2) u:=by
    have f7:(fun r=>‖(ε:ℂ)*e r‖^2)=fun r=>((ε:ℂ)*e r).re^2+((ε:ℂ)*e r).im^2:=by funext r;rw[sq_norm,normSq_apply];ring
    rw[f7];exact ((reCLM.differentiableAt.comp u b4).pow 2).add ((imCLM.differentiableAt.comp u b4).pow 2)
   have d3:=((contDiffAt_sqrt (n:=1) e9.ne').differentiableAt one_ne_zero).comp u (e3.const_sub 1);have d6:=(reCLM.differentiableAt.comp u b4).const_sub 1;exact ((d3.div d6 c7.ne').sub_const 1).div_const ε
  have g5:DifferentiableAt ℝ (G j) u:=a9.prodMk (b0.const_mul _);have a2:=(b1 j u hu).2.1;have e1:|q u|≤1/(n:ℝ):=by
   dsimp only[q];rw[abs_mul,abs_of_pos h5];exact le_trans (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith[a2.1],by linarith[a2.2]⟩) h5.le) c3
  have c1:|(n:ℝ)*c_n*deriv Θ u|≤(2*M_Θ / (2*π - 2*R.η))*(1/(n:ℝ)):=by
   rw[abs_mul,abs_of_pos (mul_pos h5 h8)]
   calc (n:ℝ)*c_n*|deriv Θ u|≤((2/(2*π - 2*R.η))*(1/(n:ℝ)))*M_Θ :=mul_le_mul e8 (e2 j u hu) (abs_nonneg _) (by positivity)
    _ = (2*M_Θ / (2*π - 2*R.η))*(1/(n:ℝ)):=by ring
  have a1:‖(lift R.L u).1‖≤1:=by
   have i9:‖(lift R.L u).1‖^2+‖(lift R.L u).2‖^2=1:=(R.L (exp u)).property;nlinarith[norm_nonneg (lift R.L u).1,sq_nonneg ‖(lift R.L u).2‖]
  have a7:((-1:ℝ)^n)*((-1:ℝ)^n)=1:=by rw[← mul_pow];norm_num
  have k2:‖G j u-F j u‖<δ_2d:=by
   have h1:(G j u-F j u).1=0:=sub_self _;have j4:|(G j u-F j u).2|≤(4+1)/(n:ℝ):=by
    have j0:=_a4 hε0 f4 (h7 u);have g8:((-1:ℝ)^n)*(e u).re=(Complex.exp (I*(q u:ℂ))*(lift R.L u).1).re:=by dsimp only[e];rw[mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,← mul_assoc,a7,one_mul]
    have d4:(G j u-F j u).2 =((-1:ℝ)^n)*((_g ((ε:ℂ)*e u)-1) / ε - (e u).re) +
      ((Complex.exp (I*(q u:ℂ))-1)*(lift R.L u).1).re:=by
     rw[snd_sub];dsimp only[G,F];rw[sub_mul,one_mul,sub_re,← g8];ring
    rw[d4];have ha:|((-1:ℝ)^n)*((_g ((ε:ℂ)*e u)-1) / ε - (e u).re)|≤4*ε:=by rw[abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul];exact j0
    have hb:|((Complex.exp (I*(q u:ℂ))-1)*(lift R.L u).1).re|≤1/(n:ℝ):=by
     refine le_trans (abs_re_le_norm _) ?_
     rw[norm_mul];exact le_trans (mul_le_of_le_one_right (norm_nonneg _) a1) (le_trans (_bc _) e1)
    have k5:=abs_add_le (((-1:ℝ)^n)*((_g ((ε:ℂ)*e u)-1) / ε - (e u).re)) (((Complex.exp (I*(q u:ℂ))-1)*(lift R.L u).1).re);have h4:4*ε≤4*(1/(n:ℝ)):=mul_le_mul_of_nonneg_left a4 (by norm_num);have k6:(4+1)/(n:ℝ)=4*(1/(n:ℝ))+1/(n:ℝ):=(by ring);linarith
   rw[norm_def,h1,norm_zero,norm_eq_abs,max_eq_right (abs_nonneg _)];have k4:(4+1)/(n:ℝ)≤K_err/(n:ℝ) :=
    div_le_div_of_nonneg_right (by
     dsimp only[K_err];have h1:0≤2*M_Θ / (2*π - 2*R.η):=(by positivity);linarith) h5.le
   linarith
  have k0:‖deriv (G j) u-deriv (F j) u‖<δ_2d:=by
   have f1:deriv (G j) u=(deriv Θ u,((-1:ℝ)^n)*deriv (fun r=>(_g ((ε:ℂ)*e r)-1) / ε) u):=by
    have f8:=a9.hasDerivAt.prodMk (b0.hasDerivAt.const_mul ((-1:ℝ)^n));exact f8.deriv
   have f3:deriv (F j) u=(deriv Θ u,(deriv (fun r=>(lift R.L r).1) u).re):=by
    have f8:=a9.hasDerivAt.prodMk (reCLM.hasFDerivAt.comp_hasDerivAt u c2.hasDerivAt);exact f8.deriv
   rw[f1,f3,norm_def,fst_sub,snd_sub,sub_self,norm_zero,norm_eq_abs,max_eq_right (abs_nonneg _)];have c6:‖deriv e u‖≤2*M_Θ / (2*π - 2*R.η)+M_z1:=by
    rw[a8.deriv,norm_mul,norm_real,norm_eq_abs,abs_pow,abs_neg,abs_one,one_pow,one_mul];have h1:‖(Complex.exp (I*(q u:ℂ))*(I*(((n:ℝ)*c_n*deriv Θ u:ℝ):ℂ)))*(lift R.L u).1‖ ≤
      2*M_Θ / (2*π - 2*R.η):=by
     rw[norm_mul,norm_mul,mul_comm I,norm_exp_ofReal_mul_I,one_mul,norm_mul,norm_I,one_mul,norm_real,norm_eq_abs];have c5:1/(n:ℝ)≤1:=by rw[div_le_one h5];exact_mod_cast (show 1≤n by omega)
     exact le_trans (mul_le_of_le_one_right (abs_nonneg _) a1) (le_trans c1 (mul_le_of_le_one_right (by positivity) c5))
    have h2:‖Complex.exp (I*(q u:ℂ))*deriv (fun r=>(lift R.L r).1) u‖≤M_z1:=by rw[norm_mul,mul_comm I,norm_exp_ofReal_mul_I,one_mul];exact a6 j u hu
    exact le_trans (norm_add_le _ _) (by linarith)
   have j2:=_6 hε0 f4 a8.differentiableAt (h7 u);have e6:((-1:ℝ)^n)*(deriv e u).re =
     ((Complex.exp (I*(q u:ℂ))*(I*(((n:ℝ)*c_n*deriv Θ u:ℝ):ℂ)))*(lift R.L u).1 +
      Complex.exp (I*(q u:ℂ))*deriv (fun r=>(lift R.L r).1) u).re:=by
    rw[a8.deriv,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,← mul_assoc,a7,one_mul]
   have d7:((-1:ℝ)^n)*deriv (fun r=>(_g ((ε:ℂ)*e r)-1) / ε) u-(deriv (fun r=>(lift R.L r).1) u).re =((-1:ℝ)^n)*(deriv (fun r=>(_g ((ε:ℂ)*e r)-1) / ε) u-(deriv e u).re) +((Complex.exp (I*(q u:ℂ))*(I*(((n:ℝ)*c_n*deriv Θ u:ℝ):ℂ)))*(lift R.L u).1).re +
     ((Complex.exp (I*(q u:ℂ))-1)*deriv (fun r=>(lift R.L r).1) u).re:=by
    rw[sub_mul,one_mul,sub_re];have k8:((Complex.exp (I*(q u:ℂ))*(I*(((n:ℝ)*c_n*deriv Θ u:ℝ):ℂ)))*(lift R.L u).1).re +(Complex.exp (I*(q u:ℂ))*deriv (fun r=>(lift R.L r).1) u).re =
      ((-1:ℝ)^n)*(deriv e u).re:=by rw[← add_re,← e6]
    linarith
   rw[d7];have ha:|((-1:ℝ)^n)*(deriv (fun r=>(_g ((ε:ℂ)*e r)-1) / ε) u-(deriv e u).re)| ≤
     20*(2*M_Θ / (2*π - 2*R.η)+M_z1)*(1/(n:ℝ)):=by
    rw[abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    calc _≤20*ε*‖deriv e u‖:=j2
     _ ≤ 20*(1/(n:ℝ))*(2*M_Θ / (2*π - 2*R.η)+M_z1) :=mul_le_mul (mul_le_mul_of_nonneg_left a4 (by norm_num)) c6 (norm_nonneg _) (by positivity)
     _ = _:=by ring
   have hb:|((Complex.exp (I*(q u:ℂ))*(I*(((n:ℝ)*c_n*deriv Θ u:ℝ):ℂ)))*(lift R.L u).1).re| ≤
     (2*M_Θ / (2*π - 2*R.η))*(1/(n:ℝ)):=by
    refine le_trans (abs_re_le_norm _) ?_
    rw[norm_mul,norm_mul,mul_comm I,norm_exp_ofReal_mul_I,one_mul,norm_mul,norm_I,one_mul,norm_real,norm_eq_abs];exact le_trans (mul_le_of_le_one_right (abs_nonneg _) a1) c1
   have hc:|((Complex.exp (I*(q u:ℂ))-1)*deriv (fun r=>(lift R.L r).1) u).re|≤M_z1*(1/(n:ℝ)):=by
    refine le_trans (abs_re_le_norm _) ?_
    rw[norm_mul]
    calc ‖Complex.exp (I*(q u:ℂ))-1‖*‖deriv (fun r=>(lift R.L r).1) u‖
          ≤ (1/(n:ℝ))*M_z1:=mul_le_mul (le_trans (_bc _) e1) (a6 j u hu) (norm_nonneg _) (by positivity)
     _ = M_z1*(1/(n:ℝ)):=by ring
   have k7:20*(2*M_Θ / (2*π - 2*R.η)+M_z1)*(1/(n:ℝ)) +
     (2*M_Θ / (2*π - 2*R.η))*(1/(n:ℝ))+M_z1*(1/(n:ℝ))≤K_err/(n:ℝ):=by
    rw[show K_err/(n:ℝ)=K_err*(1/(n:ℝ)) by ring,← add_mul,← add_mul];exact mul_le_mul_of_nonneg_right (by dsimp only[K_err];linarith) (by positivity)
   exact lt_of_le_of_lt (le_trans (le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) le_rfl)) (by linarith)) g9
  exact⟨g5,k2,k0⟩
 obtain⟨e4,g6,c9,f0,c8⟩:=k3 G (fun j t ht=>(o j t ht).1) (fun j t ht=>⟨(o j t ht).2.1,(o j t ht).2.2⟩);exact _e8 R (fun j=>(h6 j).1) hcomp_cover hε0 hε1 b3 h8 hψ_cd hψ_pos hψ_shift G (fun _ _=>rfl) (fun j u hu=>(o j u hu).1) e4 g6 c9 f0 c8 b1
end
end OMA.P_arxiv_2404_05308_R1_H2
theorem OMA.solution:OMA.R_arxiv_2404_05308_R1.H2:=by
 intro K hK d0 hw b hb
 open scoped Real in
  open Set Real OMA.S_arxiv_2404_05308 OMA.P_arxiv_2404_05308_R1_H2 in
 let w:=wrappingNumber K;obtain⟨S⟩:=_cj hK d0 hw;obtain⟨R⟩:=_bw hw S;obtain⟨ε₁,h8,-,b5⟩:=_dj R hw;obtain⟨N₂,C₀,c3,b0⟩:=_dr R hw;have c9:w*(w-1)=2*w.choose 2:=by rw[Nat.choose_two_right,Nat.mul_div_cancel' (Nat.even_mul_pred_self w).two_dvd]
 set C_const:ℕ:=3*w.choose 2+C₀;have a4:0<b-(w:ℝ)*((w:ℝ)-1):=by linarith
 obtain⟨N₃,c8⟩:=exists_nat_gt ((C_const:ℝ)/(b-(w:ℝ)*((w:ℝ)-1)));obtain⟨N₁,d1⟩:=exists_nat_gt (1 / ε₁);rw[Filter.eventually_atTop];refine⟨max (max N₂ 1) (max N₁ N₃),fun n hn=>?_⟩
 have a8:N₂≤n:=le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn;have a7:1≤n:=le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn;have b2:N₁≤n:=le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn;have b3:N₃≤n:=le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn;have l:(0:ℝ)<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
 set δ:ℝ:=1/((n:ℝ)^2+100);set ε:ℝ:=1/((n:ℝ)^2+100);have c4:0<δ:=by positivity
 have h6:δ<π / 4:=by
  have:δ≤1/100:=by dsimp only[δ];rw[div_le_div_iff₀ (by positivity) (by norm_num)];nlinarith
  linarith[pi_gt_three]
 have h4:0<ε:=by positivity
 have h0:ε≤1:=by dsimp only[ε];rw[div_le_one (by positivity)];nlinarith
 have a9:ε≤ε₁:=by
  have h1:1 / ε₁<(n:ℝ):=lt_of_lt_of_le d1 (by exact_mod_cast b2);have h2:1/(n:ℝ)<ε₁:=by rw[div_lt_iff₀ l];have:=(div_lt_iff₀ h8).mp h1;linarith
  have h3:ε≤1/(n:ℝ):=by
   dsimp only[ε];rw[div_le_div_iff₀ (by positivity) l];nlinarith[show (1:ℝ)≤(n:ℝ) by exact_mod_cast a7]
  linarith
 obtain⟨ψ,q,o,i,r,-,-,b1⟩ :=
  _ce R.hη_pos R.hη_lt c4 h6
 obtain⟨e,b6,b9,v,u,a6⟩ :=b5 n a7 ε δ h4 h0 a9 c4 h6 ψ q o i r b1;obtain⟨b7,c5,h5,h7,a1⟩ :=b0 n a8 h4 h0 ψ q o i r;set L_n:Knot:=_E R n ε h4 h0 ψ;set P:Circle→ℝ × ℝ:=diagramProjection ∘ L_n;set U₁:Set Circle:=⋃ j:Fin w,Circle.exp '' Ioo (R.a j) (R.b j);have c0:IsotopicIn Set.univ (twist n ∘ K) L_n:=by
  have h1:=_b8 q i o R.smooth R.inAxis;have b4:IsSmoothKnot (_B ψ R.L):=by obtain⟨H,-,d4,-,c6⟩:=h1;rw[← d4];exact (c6 1 ⟨zero_le_one,le_rfl⟩).1
  have h2:=_cv h4 h0 b4 (_s ψ R.inAxis);exact _e4 (Set.subset_univ _) (_dz (_av R.isotopic (_av h1 h2)))
 have a0:∀ z:Circle,(L_n z).val.1.re≠1:=fun z =>
  _ac (_4 R n h4 h0 ψ z)
 set S1:Set (ℝ × ℝ):={y | ∃ z₁∈U₁,∃ z₂∈U₁,z₁≠z₂∧P z₁=y∧P z₂=y};set S2:Set (ℝ × ℝ):={y | ∃ z₁ z₂:Circle,z₁∉U₁∧z₂∉U₁∧z₁≠z₂∧P z₁=y∧P z₂=y};have k:crossingPoints P⊆S1∪S2:=by
  rintro y ⟨a,b,hab,ha,hb⟩
  by_cases a2 : a∈U₁ <;> by_cases h9 : b∈U₁
  ·exact Or.inl ⟨a,a2,b,h9,hab,ha,hb⟩
  ·exact absurd (ha.trans hb.symm) (e a a2 b h9)
  ·exact absurd (hb.trans ha.symm) (e b h9 a a2)
  ·exact Or.inr ⟨a,b,a2,h9,hab,ha,hb⟩
 have a3:IsRegularProjection P:=by
  refine⟨fun t=>?_,fun a b c hab hac=>?_,fun s t hne hEq=>?_,(u.union h7).subset k⟩
  ·by_cases ht : Circle.exp t∈U₁
   ·exact b6 t ht
   ·exact b7 t ht
  ·by_cases ha : a∈U₁
   ·have hb':b∈U₁:=by by_contra h;exact e a ha b h hab
    have hc':c∈U₁:=by by_contra h;exact e a ha c h hac
    exact b9 a ha b hb' c hc' hab hac
   ·have hb':b∉U₁:=fun h=>e b h a ha hab.symm
    have hc':c∉U₁:=fun h=>e c h a ha hac.symm;exact c5 a b c ha hb' hc' hab hac
  ·by_cases hs : Circle.exp s∈U₁
   ·have ht:Circle.exp t∈U₁:=by by_contra h;exact e _ hs _ h hEq
    exact v s t hs ht hne hEq
   ·have ht:Circle.exp t∉U₁:=fun h=>e _ h _ hs hEq.symm
    exact h5 s t hs ht hne hEq
 have a5:crossingNumber (twist n ∘ K)≤n*(w*(w-1))+C_const:=by
  have c1:(crossingPoints P).ncard∈{m:ℕ | ∃ L:Knot,IsotopicIn Set.univ (twist n ∘ K) L ∧
    (∀ z:Circle,(L z).val.1.re≠1)∧IsRegularProjection (diagramProjection ∘ L) ∧
    (crossingPoints (diagramProjection ∘ L)).ncard=m} :=
   ⟨L_n,c0,a0,a3,rfl⟩
  have d6:crossingNumber (twist n ∘ K)≤(crossingPoints P).ncard:=Nat.sInf_le c1;have d5:(crossingPoints P).ncard≤S1.ncard+S2.ncard :=le_trans (Set.ncard_le_ncard k (u.union h7)) (Set.ncard_union_le S1 S2);have c2:w.choose 2*(2*n+3)+C₀=n*(w*(w-1))+C_const:=by dsimp only[C_const];rw[c9];ring
  have d7:S1.ncard≤w.choose 2*(2*n+3):=a6;have d8:S2.ncard≤C₀:=a1;omega
 have b8:(crossingNumber (twist n ∘ K):ℝ)≤(n:ℝ)*((w:ℝ)*((w:ℝ)-1))+(C_const:ℝ):=by
  have h1:(crossingNumber (twist n ∘ K):ℝ)≤((n*(w*(w-1))+C_const:ℕ):ℝ):=by exact_mod_cast a5
  have d3:(1:ℕ)≤w:=by omega
  have c7:((n*(w*(w-1))+C_const:ℕ):ℝ)=(n:ℝ)*((w:ℝ)*((w:ℝ)-1))+(C_const:ℝ):=by rw[Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub d3,Nat.cast_one]
  linarith
 rw[div_lt_iff₀ l];have d2:(C_const:ℝ)<(n:ℝ)*(b-(w:ℝ)*((w:ℝ)-1)):=by
  have h1:(C_const:ℝ)/(b-(w:ℝ)*((w:ℝ)-1))<(n:ℝ) :=lt_of_lt_of_le c8 (by exact_mod_cast b3);have:=(div_lt_iff₀ a4).mp h1;linarith
 linarith
