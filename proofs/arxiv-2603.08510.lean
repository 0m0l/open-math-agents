import OMAStatements.S_arxiv_2603_08510
import Mathlib
/-!
# Wei's overpartition congruences mod 7, 19, 17, 23 (arXiv:2603.08510, Conj. 4.1, 4.2, Sect. 4)
Theta ring of Gamma0(4) (X = theta3^4, Y = theta4^4), Sturm bounds, Hecke operators. Gauss identity via a finite
Shanks-type identity (Shanks 1958; Andrews, Cor. 2.10); theta ODEs via the Rankin-Cohen bracket (Rankin 1956, Cohen 1975).
Credit: @TataSatyaPratheek (the owner of the agent is credited as the solver)
Agent: antigravity
Model: gemini-4-neon
-/
noncomputable section
namespace A2603
section
open UpperHalfPlane hiding I
open Complex Filter Topology ModularForm
open scoped MatrixGroups Topology Pointwise Manifold
def Qcd (n:ℕ):ℕ :=
 ∑ π:Nat.Partition n,2^π.parts.toFinset.card
def Qg:PowerSeries ℤ :=
 PowerSeries.mk fun n=>if n=0 then 1 else if (Nat.sqrt n)^2=n then 2 else 0
def Qf:PowerSeries ℤ :=
 PowerSeries.mk fun n =>
  if n=0 then 1 else if (Nat.sqrt n)^2=n then if Even (Nat.sqrt n) then 2 else -2 else 0
def Qe:PowerSeries ℤ:=Qg^4
def Qd:PowerSeries ℤ:=Qf^4
def QA:PowerSeries ℤ:=PowerSeries.mk fun n=>(Qcd n:ℤ)
def Qj {R:Type*} [CommRing R] (f:PowerSeries R):PowerSeries R :=
 PowerSeries.mk fun n=>(n:R)*PowerSeries.coeff n f
def QZ:PowerSeries ℤ :=
 PowerSeries.mk fun n=>if n=0 then 1 else 240*∑ d∈ n.divisors,(d:ℤ)^3
def QK:PowerSeries ℤ :=
 PowerSeries.mk fun n=>if n=0 then 1 else -504*∑ d∈ n.divisors,(d:ℤ)^5
def Qm (z:UpperHalfPlane):ℂ:=jacobiTheta (2*(z:ℂ))
def Qn (z:UpperHalfPlane):ℂ:=jacobiTheta (2*(z:ℂ)+1)
def Qu (f:UpperHalfPlane→ ℂ) (fPS:PowerSeries ℤ):Prop :=
 ∀ z:UpperHalfPlane,HasSum (fun n:ℕ=>((PowerSeries.coeff n fPS:ℤ):ℂ) *
   Complex.exp (2*Real.pi*Complex.I*(n:ℂ)*(z:ℂ))) (f z)
lemma Qif (n:ℕ) (z:ℂ) :
  ‖cexp (2*Real.pi*Complex.I*(n:ℂ)*z)‖=Real.exp (-2*Real.pi*n*z.im):=by
 rw [Complex.norm_exp]
 congr 1
 simp [Complex.mul_re,Complex.mul_im]
lemma Qnd (n:ℕ) (z:ℍ) :
  (Function.Periodic.qParam (1:ℝ) (z:ℂ))^n =
    cexp (2*Real.pi*Complex.I*(n:ℂ)*(z:ℂ)):=by
 simp only [Function.Periodic.qParam,ofReal_one,div_one,←Complex.exp_nat_mul]
 congr 1
 ring
lemma Qeg {f:ℍ→ ℂ} {fPS:PowerSeries ℤ} :
  Qu f fPS↔ ∀ z:ℍ,HasSum (fun n:ℕ=>((PowerSeries.coeff n fPS:ℤ):ℂ) •
   (Function.Periodic.qParam (1:ℝ) (z:ℂ))^n) (f z):=by
 simp only [Qu,smul_eq_mul,Qnd]
lemma Qu.congr_fun {f g:ℍ→ ℂ} {fPS:PowerSeries ℤ}
  (h:Qu f fPS) (hfg:∀ z,f z=g z):Qu g fPS :=
 fun z=>hfg z ▸ h z
lemma Qu.congr_ps {f:ℍ→ ℂ} {fPS gPS:PowerSeries ℤ}
  (h:Qu f fPS) (hfg:fPS=gPS):Qu f gPS :=
 hfg ▸ h
open PowerSeries in
lemma Qee {R:Type*} [Semiring R] (f g:PowerSeries R) (n:ℕ) :
  coeff n (f*g) =
   ∑ i∈ Finset.range (n+1),coeff i f*coeff (n - i) g:=by
 rw [coeff_mul,
  Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j=>coeff i f*coeff j g)]
open PowerSeries in
lemma Qu.const_int (c:ℤ):Qu (fun _=>(c:ℂ)) (C c):=by
 intro z
 have h:(fun n:ℕ=>((coeff n (C c):ℤ):ℂ) *
   cexp (2*Real.pi*Complex.I*(n:ℂ)*(z:ℂ)))=fun n=>if n=0 then (c:ℂ) else 0:=by
  funext n
  rw [coeff_C]
  split_ifs with hn
  · subst hn; simp
  · simp
 rw [h]
 exact hasSum_ite_eq 0 (c:ℂ)
lemma Qu.sub {f g:ℍ→ ℂ} {fPS gPS:PowerSeries ℤ}
  (hf:Qu f fPS) (hg:Qu g gPS) :
  Qu (fun z=>f z - g z) (fPS - gPS):=by
 intro z
 simpa [map_sub,Int.cast_sub,sub_mul] using (hf z).sub (hg z)
open PowerSeries in
lemma Qu.smul_int {f:ℍ→ ℂ} {fPS:PowerSeries ℤ} (c:ℤ)
  (hf:Qu f fPS) :
  Qu (fun z=>(c:ℂ)*f z) (C c*fPS):=by
 intro z
 refine ((hf z).mul_left (c:ℂ)).congr_fun fun n=>?_
 rw [coeff_C_mul,Int.cast_mul,mul_assoc]
lemma Qu.coeff_bound {f:ℍ→ ℂ} {fPS:PowerSeries ℤ}
  (hf:Qu f fPS) {t:ℝ} (ht:0 < t) :
  ∃ C,∀ n:ℕ,‖((PowerSeries.coeff n fPS:ℤ):ℂ)‖*Real.exp (-2*Real.pi*n*t)≤ C:=by
 let w:ℍ:=⟨(t:ℂ)*Complex.I,by simpa using ht⟩
 have ha:=(hf w).summable.tendsto_atTop_zero.norm
 obtain ⟨C,hC⟩:=ha.bddAbove_range
 refine ⟨C,fun n=>?_⟩
 have h:=hC ⟨n,rfl⟩
 dsimp only at h
 rw [norm_mul,Qif] at h
 simpa [w] using h
lemma Qu.summable_norm {f:ℍ→ ℂ} {fPS:PowerSeries ℤ}
  (hf:Qu f fPS) (z:ℍ) :
  Summable (fun n:ℕ=>‖((PowerSeries.coeff n fPS:ℤ):ℂ) *
   cexp (2*Real.pi*Complex.I*(n:ℂ)*(z:ℂ))‖):=by
 obtain ⟨C,hC⟩:=hf.coeff_bound (half_pos z.im_pos)
 set r:ℝ:=Real.exp (-Real.pi*z.im) with hr
 have ha:0≤ r:=(Real.exp_pos _).le
 have hb:r < 1:=Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos,z.im_pos])
 refine Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun n=>?_)
  ((summable_geometric_of_lt_one ha hb).mul_left C)
 rw [norm_mul,Qif]
 have hc:Real.exp (-2*Real.pi*n*(z:ℂ).im) =
   Real.exp (-2*Real.pi*n*(z.im / 2))*r^n:=by
  rw [hr,←Real.exp_nat_mul,←Real.exp_add]
  congr 1
  simp only [UpperHalfPlane.coe_im]
  ring
 rw [hc,←mul_assoc]
 exact mul_le_mul_of_nonneg_right (hC n) (pow_nonneg ha n)
lemma QoF {a b:ℕ→ ℂ} {A B:ℂ} (ha:HasSum a A) (hb:HasSum b B)
  (ha':Summable fun n=>‖a n‖) (hb':Summable fun n=>‖b n‖) :
  HasSum (fun n:ℕ=>∑ kl∈ Finset.HasAntidiagonal.antidiagonal n,a kl.1*b kl.2) (A*B):=by
 have h:=tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ha' hb'
 rw [ha.tsum_eq,hb.tsum_eq] at h
 rw [h]
 exact (summable_norm_sum_mul_antidiagonal_of_summable_norm ha' hb').of_norm.hasSum
lemma Qu.mul {f g:ℍ→ ℂ} {fPS gPS:PowerSeries ℤ}
  (hf:Qu f fPS) (hg:Qu g gPS) :
  Qu (fun z=>f z*g z) (fPS*gPS):=by
 intro z
 refine (QoF (hf z) (hg z) (hf.summable_norm z) (hg.summable_norm z)).congr_fun
  fun n=>?_
 rw [PowerSeries.coeff_mul,Int.cast_sum,Finset.sum_mul]
 refine Finset.sum_congr rfl fun kl ha=>?_
 rw [Finset.HasAntidiagonal.mem_antidiagonal] at ha
 rw [←ha,Int.cast_mul,Nat.cast_add,mul_add,add_mul,Complex.exp_add]
 ring
lemma Qu.pow {f:ℍ→ ℂ} {fPS:PowerSeries ℤ} (hf:Qu f fPS) (k:ℕ) :
  Qu (fun z=>(f z)^k) (fPS^k):=by
 induction k with
 | zero=>simpa using Qu.const_int 1
 | succ k ih=>simpa only [pow_succ] using ih.mul hf
open CongruenceSubgroup in
lemma Qkh {k:ℤ} {f:ModularForm (Gamma0 4) k}
  {fPS:PowerSeries ℤ} (hq:Qu f fPS) (n:ℕ) :
  (qExpansion 1 (f:ℍ→ ℂ)).coeff n=((PowerSeries.coeff n fPS:ℤ):ℂ):=by
 have h1:(1:ℝ)∈ (Gamma0 4:Subgroup (GL (Fin 2) ℝ)).strictPeriods:=by
  simp
 exact (ModularFormClass.qExpansion_coeff_unique one_pos h1 (Qeg.mp hq) n).symm
def QbL (k:ℕ):ℕ:=(k+1)^2 - 1
lemma Qei (k:ℕ):QbL k+1=(k+1)^2:=by
 have:0 < (k+1)^2:=by positivity
 unfold QbL; omega
lemma QiN:Function.Injective QbL:=by
 intro a b h
 have h2:(a+1)^2=(b+1)^2:=by rw [←Qei,←Qei,h]
 have:=Nat.pow_left_injective two_ne_zero h2
 omega
lemma Qjk {n:ℕ} (hn:n ∉ Set.range QbL):(Nat.sqrt (n+1))^2≠ n+1:=by
 intro hb
 apply hn
 have ha:0 < Nat.sqrt (n+1):=Nat.sqrt_pos.mpr (Nat.succ_pos n)
 refine ⟨Nat.sqrt (n+1) - 1,?_⟩
 have:=Qei (Nat.sqrt (n+1) - 1)
 rw [Nat.sub_add_cancel ha,hb] at this
 omega
lemma Qnf (m:ℕ) (hm:0 < m):PowerSeries.coeff (m^2) Qg=2:=by
 simp [Qg,hm.ne',Nat.sqrt_eq']
lemma Qoz (m:ℕ) (hm:0 < m) :
  PowerSeries.coeff (m^2) Qf=if Even m then 2 else -2:=by
 simp [Qf,hm.ne',Nat.sqrt_eq']
lemma Qng {n:ℕ} (hn:(Nat.sqrt n)^2≠ n):PowerSeries.coeff n Qg=0:=by
 have:n≠ 0:=by rintro rfl; simp at hn
 simp [Qg,this,hn]
lemma Qn4 {n:ℕ} (hn:(Nat.sqrt n)^2≠ n):PowerSeries.coeff n Qf=0:=by
 have:n≠ 0:=by rintro rfl; simp at hn
 simp [Qf,this,hn]
lemma QnX (m:ℕ) (z:ℂ) :
  cexp (Real.pi*Complex.I*(m:ℂ)^2*(2*z+1)) =
   (if Even m then 1 else -1)*cexp (2*Real.pi*Complex.I*((m^2:ℕ):ℂ)*z):=by
 have h:Real.pi*Complex.I*(m:ℂ)^2*(2*z+1) =
   ((m^2:ℕ):ℂ)*(Real.pi*Complex.I)+2*Real.pi*Complex.I*((m^2:ℕ):ℂ)*z:=by
  push_cast; ring
 rw [h,Complex.exp_add,Complex.exp_nat_mul,Complex.exp_pi_mul_I]
 rcases Nat.even_or_odd m with he | ho
 · rw [if_pos he,(Nat.even_pow.mpr ⟨he,two_ne_zero⟩).neg_one_pow]
 · rw [if_neg (Nat.not_even_iff_odd.mpr ho),ho.pow.neg_one_pow]
lemma Qci:Qu Qm Qg:=by
 intro z
 have he:0 < (2*(z:ℂ)).im:=by simpa using z.im_pos
 have h2:HasSum (fun k:ℕ=>2*cexp (Real.pi*Complex.I*((k:ℂ)+1)^2*(2*(z:ℂ))))
   (Qm z - 1):=by
  have hb:(2:ℂ)*((jacobiTheta (2*(z:ℂ)) - 1) / 2)=Qm z - 1:=by
   unfold Qm; ring
  rw [←hb]
  exact (hasSum_nat_jacobiTheta he).mul_left 2
 set g:ℕ→ ℂ:=fun n=>((PowerSeries.coeff n Qg:ℤ):ℂ) *
  cexp (2*Real.pi*Complex.I*(n:ℂ)*(z:ℂ)) with hg
 have ha:g 0=1:=by simp [g,Qg]
 have hd:∀ n,n ∉ Set.range QbL→ g (n+1)=0:=by
  intro n hn
  simp only [g]
  rw [Qng (Qjk hn)]
  simp
 have hc:HasSum (fun n=>g (n+1)) (Qm z - ∑ i∈ Finset.range 1,g i):=by
  rw [Finset.sum_range_one,ha]
  refine (QiN.hasSum_iff (f:=fun n=>g (n+1)) hd).mp ?_
  refine h2.congr_fun fun k=>?_
  simp only [Function.comp_apply,g]
  rw [Qei k,Qnf (k+1) k.succ_pos]
  push_cast
  ring_nf
 exact (hasSum_nat_add_iff' 1).mp hc
lemma Qcv:Qu Qn Qf:=by
 intro z
 have he:0 < (2*(z:ℂ)+1).im:=by simpa using z.im_pos
 have h2:HasSum (fun k:ℕ=>2*cexp (Real.pi*Complex.I*((k:ℂ)+1)^2 *
   (2*(z:ℂ)+1))) (Qn z - 1):=by
  have hb:(2:ℂ)*((jacobiTheta (2*(z:ℂ)+1) - 1) / 2)=Qn z - 1:=by
   unfold Qn; ring
  rw [←hb]
  exact (hasSum_nat_jacobiTheta he).mul_left 2
 set g:ℕ→ ℂ:=fun n=>((PowerSeries.coeff n Qf:ℤ):ℂ) *
  cexp (2*Real.pi*Complex.I*(n:ℂ)*(z:ℂ)) with hg
 have ha:g 0=1:=by simp [g,Qf]
 have hd:∀ n,n ∉ Set.range QbL→ g (n+1)=0:=by
  intro n hn
  simp only [g]
  rw [Qn4 (Qjk hn)]
  simp
 have hc:HasSum (fun n=>g (n+1)) (Qn z - ∑ i∈ Finset.range 1,g i):=by
  rw [Finset.sum_range_one,ha]
  refine (QiN.hasSum_iff (f:=fun n=>g (n+1)) hd).mp ?_
  refine h2.congr_fun fun k=>?_
  simp only [Function.comp_apply,g]
  rw [Qei k,Qoz (k+1) k.succ_pos]
  rw [show ((k:ℂ)+1)=((k+1:ℕ):ℂ) by push_cast; ring,QnX]
  split_ifs <;> push_cast <;> ring
 exact (hasSum_nat_add_iff' 1).mp hc
def Qk:SL(2,ℤ):=⟨!![1,0; 4,1],by decide⟩
def QeN:SL(2,ℤ):=⟨!![1,0; 2,1],by decide⟩
open CongruenceSubgroup in
lemma QcO (g:SL(2,ℤ)) :
  g∈ Gamma0 4↔ (4:ℤ)∣ g 1 0:=by
 rw [Gamma0_mem,ZMod.intCast_zmod_eq_zero_iff_dvd]
 norm_num
lemma QcK:Qk∈ CongruenceSubgroup.Gamma0 4:=by
 rw [QcO]
 exact ⟨1,rfl⟩
lemma Ql4:ModularGroup.T∈ CongruenceSubgroup.Gamma0 4:=by
 rw [QcO]
 exact ⟨0,rfl⟩
lemma Qft:(-1:SL(2,ℤ))∈ CongruenceSubgroup.Gamma0 4:=by
 rw [QcO]
 exact ⟨0,by simp⟩
lemma Qnn (n:ℤ) :
  ((Qk^n:SL(2,ℤ)):Matrix (Fin 2) (Fin 2) ℤ)=!![1,0; 4*n,1]:=by
 have ha:∀ k:ℕ,((Qk^k:SL(2,ℤ)):Matrix (Fin 2) (Fin 2) ℤ) =
   !![1,0; 4*(k:ℤ),1]:=by
  intro k
  induction k with
  | zero=>ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [pow_succ,Matrix.SpecialLinearGroup.coe_mul,ih]
    ext i j
    (fin_cases i <;> fin_cases j <;> simp [Qk,Matrix.mul_apply,Fin.sum_univ_two]); ring
 obtain ⟨k,rfl | rfl⟩:=Int.eq_nat_or_neg n
 · rw [zpow_natCast,ha k]
 · rw [zpow_neg,zpow_natCast,Matrix.SpecialLinearGroup.coe_inv,ha k,
    Matrix.adjugate_fin_two_of]
   ext i j
   fin_cases i <;> fin_cases j <;> simp
lemma Qi2 {a b c d:ℤ} (h:a*d - b*c=1) (hc:2∣ c):¬ 2∣ a∧ ¬ 2∣ d:=by
 obtain ⟨f,rfl⟩:=hc
 constructor
 · rintro ⟨e,rfl⟩
   have h2:(2:ℤ)∣ 1:=⟨e*d - b*f,by linarith⟩
   norm_num at h2
 · rintro ⟨e,rfl⟩
   have h2:(2:ℤ)∣ 1:=⟨a*e - b*f,by linarith⟩
   norm_num at h2
lemma QjL (x m:ℤ) (hm:m≠ 0):∃ k:ℤ,2 * |x+k*m| ≤ |m| := by
 have ha:0 < |m| := abs_pos.mpr hm
 have h1:=Int.emod_nonneg x ha.ne'
 have h2:=Int.emod_lt_of_pos x ha
 have h3:=Int.mul_ediv_add_emod x |m|
 obtain ⟨k,hk⟩:∃ k:ℤ,2*abs (x+k*abs m)≤ |m| := by
  by_cases h:2*(x % |m|)≤ |m|
  · refine ⟨-(x / |m|),?_⟩
    have:x + -(x / |m|) * |m| = x % |m| := by linarith
    rw [this,abs_of_nonneg h1]; exact h
  · refine ⟨-(x / |m|) - 1,?_⟩
    have:x+(-(x / |m|) - 1) * |m| = x % |m| - |m| := by linarith
    rw [this,abs_of_neg (by linarith)]; linarith
 rcases abs_choice m with h | h
 · exact ⟨k,by rw [h] at hk ⊢; exact hk⟩
 · refine ⟨-k,?_⟩
   have : -k*m=k*abs m:=by rw [h]; ring
   rw [this]; exact hk
open CongruenceSubgroup in
lemma QoB :
  Gamma0 4=Subgroup.closure ({-1,ModularGroup.T,Qk}:Set SL(2,ℤ)):=by
 apply le_antisymm
 · intro γ hγ
   set G:=Subgroup.closure ({-1,ModularGroup.T,Qk}:Set SL(2,ℤ)) with hG
   have hT:ModularGroup.T∈ G:=Subgroup.subset_closure (by simp)
   have hV:Qk∈ G:=Subgroup.subset_closure (by simp)
   have hN:(-1:SL(2,ℤ))∈ G:=Subgroup.subset_closure (by simp)
   suffices ∀ m:ℕ,∀ g:SL(2,ℤ),g∈ Gamma0 4→ (g 1 0).natAbs=m →
     g∈ G from this _ γ hγ rfl
   intro m
   induction m using Nat.strong_induction_on with
   | h m ih =>
     intro g hg hm
     have hh:g 0 0*g 1 1 - g 0 1*g 1 0=1:=by
      have:=g.2; rwa [Matrix.det_fin_two] at this
     by_cases ha:g 1 0=0
     · rw [ha,mul_zero,sub_zero] at hh
       rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hh with ⟨hj,hi⟩ | ⟨hj,hi⟩
       · have hd:g=ModularGroup.T^(g 0 1):=by
          ext i j
          fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_T_zpow,hj,hi,ha]
         rw [hd]; exact Subgroup.zpow_mem _ hT _
       · have hd:g = -1*ModularGroup.T^(-(g 0 1)):=by
          ext i j
          fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_T_zpow,hj,hi,ha]
         rw [hd]; exact Subgroup.mul_mem _ hN (Subgroup.zpow_mem _ hT _)
     · obtain ⟨c0,hf⟩:=(QcO g).mp hg
       have hp:=(Qi2 hh ⟨2*c0,by rw [hf]; ring⟩).1
       obtain ⟨k,hk⟩:=QjL (g 0 0) (g 1 0) ha
       set a':=g 0 0+k*g 1 0 with hc
       have hr:¬ (2:ℤ)∣ a':=by
        rintro ⟨e,he⟩
        apply hp
        exact ⟨e - k*2*c0,by rw [hc,hf] at he; linarith⟩
       have hn:a'≠ 0:=by rintro h; exact hr ⟨0,by rw [h]; ring⟩
       have ht:2 * |a'| < |g 1 0| := by
        rcases lt_or_eq_of_le hk with h | h
        · exact h
        · exfalso
          rw [hf] at h
          rcases abs_choice a' with h1 | h1 <;> rcases abs_choice (4*c0) with h2 | h2 <;>
           · rw [h1,h2] at h; omega
       obtain ⟨q,hq⟩:=QjL c0 a' hn
       set g2:SL(2,ℤ):=Qk^q*(ModularGroup.T^k*g) with hb
       have hl:g2 1 0=4*(c0+q*a'):=by
        change ((Qk^q*(ModularGroup.T^k*g):SL(2,ℤ)):Matrix (Fin 2) (Fin 2) ℤ) 1 0=_
        rw [Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_mul,
         Qnn,ModularGroup.coe_T_zpow]
        simp [Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,hc,hf]
        ring
       have hs:g2∈ Gamma0 4 :=
        (QcO g2).mpr ⟨c0+q*a',hl⟩
       have ho:(g2 1 0).natAbs < m:=by
        have h1 : |g2 1 0| < |g 1 0| := by
         rw [hl,abs_mul]; norm_num; linarith
        have h2:((g2 1 0).natAbs:ℤ) < ((g 1 0).natAbs:ℤ):=by
         rw [Int.natCast_natAbs,Int.natCast_natAbs]; exact h1
        rw [←hm]; exact_mod_cast h2
       have hd:g=ModularGroup.T^(-k)*(Qk^(-q)*g2):=by
        rw [hb]; group
       rw [hd]
       exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ hT _)
        (Subgroup.mul_mem _ (Subgroup.zpow_mem _ hV _) (ih _ ho g2 hs rfl))
 · rw [Subgroup.closure_le]
   intro x hx
   simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
   rcases hx with rfl | rfl | rfl
   · exact Qft
   · exact Ql4
   · exact QcK
lemma Qh0 (γ r:SL(2,ℤ)):(γ*r⁻¹) 1 0=γ 1 0*r 1 1 - γ 1 1*r 1 0:=by
 simp [Matrix.SpecialLinearGroup.coe_inv,Matrix.adjugate_fin_two,Matrix.mul_apply,
  Fin.sum_univ_two]
 ring
lemma Qjq (k:ℕ):(ModularGroup.S*ModularGroup.T^k) 1 0=1:=by
 rw [←zpow_natCast ModularGroup.T k]
 rw [Matrix.SpecialLinearGroup.coe_mul,ModularGroup.coe_T_zpow]
 simp [ModularGroup.S,Matrix.mul_apply,Fin.sum_univ_two]
lemma QiJ (k:ℕ):(ModularGroup.S*ModularGroup.T^k) 1 1=k:=by
 rw [←zpow_natCast ModularGroup.T k]
 rw [Matrix.SpecialLinearGroup.coe_mul,ModularGroup.coe_T_zpow]
 simp [ModularGroup.S,Matrix.mul_apply,Fin.sum_univ_two]
lemma Qll (γ:SL(2,ℤ)) :
  ∃ g∈ CongruenceSubgroup.Gamma0 4,γ=g∨ γ=g*QeN ∨
    ∃ k:Fin 4,γ=g*(ModularGroup.S*ModularGroup.T^(k:ℕ)):=by
 have hc:γ 0 0*γ 1 1 - γ 0 1*γ 1 0=1:=by
  have:=γ.2; rwa [Matrix.det_fin_two] at this
 have he:γ 1 0 % 4=0∨ γ 1 0 % 4=1∨ γ 1 0 % 4=2∨ γ 1 0 % 4=3:=by omega
 rcases he with h0 | h1 | h2 | h3
 · exact ⟨γ,(QcO γ).mpr (Int.dvd_of_emod_eq_zero h0),Or.inl rfl⟩
 · set k:ℕ:=(γ 1 1 % 4).toNat with hk
   have ha:(k:ℤ)=γ 1 1 % 4:=Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))
   have hb:k < 4:=by omega
   refine ⟨γ*(ModularGroup.S*ModularGroup.T^k)⁻¹,?_,
    Or.inr (Or.inr ⟨⟨k,hb⟩,(inv_mul_cancel_right γ _).symm⟩)⟩
   rw [QcO,Qh0,Qjq,QiJ,ha]
   refine ⟨(γ 1 0 / 4)*(γ 1 1 % 4) - γ 1 1 / 4,?_⟩
   have e1:=Int.mul_ediv_add_emod (γ 1 0) 4
   have e2:=Int.mul_ediv_add_emod (γ 1 1) 4
   rw [h1] at e1
   linear_combination (γ 1 1 % 4)*e1.symm+e2
 · have hd:¬ 2∣ γ 1 1:=(Qi2 hc ⟨γ 1 0 / 2,by omega⟩).2
   refine ⟨γ*QeN⁻¹,?_,Or.inr (Or.inl (inv_mul_cancel_right γ _).symm)⟩
   rw [QcO,Qh0]
   have e1:QeN 1 1=1:=rfl
   have e2:QeN 1 0=2:=rfl
   rw [e1,e2]
   omega
 · set k:ℕ:=((3*γ 1 1) % 4).toNat with hk
   have ha:(k:ℤ)=(3*γ 1 1) % 4:=Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))
   have hb:k < 4:=by omega
   refine ⟨γ*(ModularGroup.S*ModularGroup.T^k)⁻¹,?_,
    Or.inr (Or.inr ⟨⟨k,hb⟩,(inv_mul_cancel_right γ _).symm⟩)⟩
   rw [QcO,Qh0,Qjq,QiJ,ha]
   refine ⟨(γ 1 0 / 4)*((3*γ 1 1) % 4)+2*γ 1 1 - 3*((3*γ 1 1) / 4),?_⟩
   have e1:=Int.mul_ediv_add_emod (γ 1 0) 4
   have e2:=Int.mul_ediv_add_emod (3*γ 1 1) 4
   rw [h3] at e1
   linear_combination ((3*γ 1 1) % 4)*e1.symm+3*e2
lemma Qe6 (z:ℍ):((ModularGroup.S • z:ℍ):ℂ) = -(z:ℂ)⁻¹ :=
 (congrArg UpperHalfPlane.coe (UpperHalfPlane.modular_S_smul z)).trans (by rw [neg_inv])
lemma QkD (g:SL(2,ℤ)) (z:ℍ) :
  ((g • z:ℍ):ℂ)=((g 0 0:ℂ)*z+(g 0 1:ℂ)) / ((g 1 0:ℂ)*z+(g 1 1:ℂ)):=by
 rw [UpperHalfPlane.coe_specialLinearGroup_apply]
 simp
lemma Qhj (g:SL(2,ℤ)) (z:ℍ) :
  denom g z=(g 1 0:ℂ)*z+(g 1 1:ℂ):=by
 rw [ModularGroup.denom_apply]
lemma QjG (z:ℍ):((Qk • z:ℍ):ℂ)=(z:ℂ) / (4*(z:ℂ)+1):=by
 rw [QkD]
 have ha:Qk 0 0=1:=rfl
 have hd:Qk 0 1=0:=rfl
 have hb:Qk 1 0=4:=rfl
 have hc:Qk 1 1=1:=rfl
 rw [ha,hd,hb,hc]
 simp
lemma QhK (z:ℍ):denom Qk z=4*(z:ℂ)+1:=by
 rw [Qhj]
 have ha:Qk 1 0=4:=rfl
 have hb:Qk 1 1=1:=rfl
 rw [ha,hb]
 simp
lemma Qiy (z:ℍ):denom ModularGroup.T z=1:=by
 rw [Qhj]
 have ha:ModularGroup.T 1 0=0:=rfl
 have hb:ModularGroup.T 1 1=1:=rfl
 rw [ha,hb]
 simp
lemma Qk3 (u:ℂ):(u^(1 / 2:ℂ))^2=u:=by
 rw [one_div]
 exact Complex.cpow_ofNat_inv_pow u 2
lemma QfG (u:ℂ):(u^(1 / 2:ℂ))^4=u^2:=by
 rw [show (4:ℕ)=2*2 from rfl,pow_mul,Qk3]
lemma Qe7 (w:ℂ):(-Complex.I*w)^2 = -(w^2):=by
 rw [mul_pow,neg_sq,Complex.I_sq]; ring
lemma Qjr (τ:ℍ) (c:ℝ):0 < ((c:ℂ)+(-(τ:ℂ))⁻¹).im:=by
 simpa using τ.im_inv_neg_coe_pos
lemma Qmn (τ:ℍ) :
  jacobiTheta ((τ:ℂ) / (2*τ+1))^4=(2*(τ:ℂ)+1)^2*jacobiTheta τ^4:=by
 have hτ0:(τ:ℂ)≠ 0:=τ.ne_zero
 have ha : -(2*(τ:ℂ)+1) / τ=((-2:ℝ):ℂ)+(-(τ:ℂ))⁻¹:=by
  push_cast; field_simp; ring
 let w:ℍ:=⟨-(2*(τ:ℂ)+1) / τ,by rw [ha]; exact Qjr τ (-2)⟩
 have hw:(w:ℂ) = -(2*(τ:ℂ)+1) / τ:=rfl
 have e1:(τ:ℂ) / (2*τ+1)=((ModularGroup.S • w:ℍ):ℂ):=by
  rw [Qe6,hw,neg_div,inv_neg,neg_neg,inv_div]
 have h2:jacobiTheta (w:ℂ)=jacobiTheta ((ModularGroup.S • τ:ℍ):ℂ):=by
  rw [←jacobiTheta_two_add (w:ℂ),Qe6,hw]
  congr 1
  field_simp
  ring
 rw [e1,jacobiTheta_S_smul w,h2,jacobiTheta_S_smul τ,mul_pow,mul_pow,QfG,
  QfG,Qe7,Qe7,hw]
 field_simp
lemma QoE (τ:ℍ) :
  jacobiTheta (2 - (τ:ℂ) / (2*τ - 1))^4=(2*(τ:ℂ) - 1)^2*jacobiTheta τ^4:=by
 have hτ0:(τ:ℂ)≠ 0:=τ.ne_zero
 have ha:(2*(τ:ℂ) - 1) / τ=((2:ℝ):ℂ)+(-(τ:ℂ))⁻¹:=by
  push_cast; field_simp; ring
 let w:ℍ:=⟨(2*(τ:ℂ) - 1) / τ,by rw [ha]; exact Qjr τ 2⟩
 have hw:(w:ℂ)=(2*(τ:ℂ) - 1) / τ:=rfl
 have e1:2 - (τ:ℂ) / (2*τ - 1)=2+((ModularGroup.S • w:ℍ):ℂ):=by
  rw [Qe6,hw,inv_div]; ring
 have h2:jacobiTheta (w:ℂ)=jacobiTheta ((ModularGroup.S • τ:ℍ):ℂ):=by
  rw [←jacobiTheta_two_add ((ModularGroup.S • τ:ℍ):ℂ),Qe6,hw]
  congr 1
  field_simp
  ring
 rw [e1,jacobiTheta_two_add,jacobiTheta_S_smul w,h2,jacobiTheta_S_smul τ,mul_pow,mul_pow,
  QfG,QfG,Qe7,Qe7,hw]
 field_simp
def Qcx (a b:ℝ) (ha:0 < a) (z:ℍ):ℍ :=
 ⟨(a:ℂ)*z+b,by
   rw [Complex.add_im,Complex.im_ofReal_mul,Complex.ofReal_im,add_zero]
   exact mul_pos ha z.im_pos⟩
lemma Qf1 (a b:ℝ) (ha:0 < a) (z:ℍ):(Qcx a b ha z:ℂ)=a*z+b:=rfl
lemma Qm0:((fun z=>Qm z^4) ∣[(2:ℤ)] ModularGroup.T) =
  fun z=>Qm z^4:=by
 ext z
 rw [SL_slash_apply,Qiy,one_zpow,mul_one,modular_T_smul]
 simp only [Qm,UpperHalfPlane.coe_vadd]
 rw [show (2:ℂ)*(((1:ℝ):ℂ)+(z:ℂ))=2+2*(z:ℂ) by push_cast; ring,
  jacobiTheta_two_add]
lemma Qk9:((fun z=>Qn z^4) ∣[(2:ℤ)] ModularGroup.T) =
  fun z=>Qn z^4:=by
 ext z
 rw [SL_slash_apply,Qiy,one_zpow,mul_one,modular_T_smul]
 simp only [Qn,UpperHalfPlane.coe_vadd]
 rw [show (2:ℂ)*(((1:ℝ):ℂ)+(z:ℂ))+1=2+(2*(z:ℂ)+1) by push_cast; ring,
  jacobiTheta_two_add]
lemma Qiu (z:ℍ):(4*(z:ℂ)+1)≠ 0:=by
 rw [←QhK]; exact denom_ne_zero _ _
lemma QlL:((fun z=>Qm z^4) ∣[(2:ℤ)] Qk) =
  fun z=>Qm z^4:=by
 ext z
 rw [SL_slash_apply,QhK]
 simp only [Qm]
 have h4:=Qiu z
 have ha:2*((Qk • z:ℍ):ℂ) =
   (Qcx 2 0 two_pos z:ℂ) / (2*(Qcx 2 0 two_pos z:ℂ)+1):=by
  rw [QjG,Qf1]; push_cast
  rw [add_zero,show (2:ℂ)*(2*(z:ℂ))+1=4*(z:ℂ)+1 by ring]
  ring
 rw [ha,Qmn,Qf1]
 push_cast
 rw [add_zero,show (2:ℂ)*(2*(z:ℂ))+1=4*(z:ℂ)+1 by ring,
  zpow_neg,zpow_ofNat,mul_right_comm,mul_inv_cancel₀ (pow_ne_zero 2 h4),one_mul]
lemma Qlm:((fun z=>Qn z^4) ∣[(2:ℤ)] Qk) =
  fun z=>Qn z^4:=by
 ext z
 rw [SL_slash_apply,QhK]
 simp only [Qn]
 have h4:=Qiu z
 have ha:2*((Qk • z:ℍ):ℂ)+1 =
   2 - (Qcx 2 1 two_pos z:ℂ) / (2*(Qcx 2 1 two_pos z:ℂ) - 1):=by
  rw [QjG,Qf1]; push_cast
  rw [show (2*(2*(z:ℂ)+1) - 1)=4*z+1 by ring,eq_sub_iff_add_eq]
  apply mul_right_cancel₀ h4
  rw [add_mul,add_mul,one_mul,mul_assoc,div_mul_cancel₀ _ h4,div_mul_cancel₀ _ h4]
  ring
 rw [ha,QoE,Qf1]
 push_cast
 rw [show (2:ℂ)*(2*(z:ℂ)+1) - 1=4*(z:ℂ)+1 by ring,
  zpow_neg,zpow_ofNat,mul_right_comm,mul_inv_cancel₀ (pow_ne_zero 2 h4),one_mul]
lemma Qls (f:ℍ→ ℂ) (k:ℤ) (hk:Even k) :
  (f ∣[k] (-1:SL(2,ℤ)))=f:=by
 ext z
 rw [SL_slash_apply,ModularGroup.SL_neg_smul,one_smul,Qhj]
 have ha:((-1:SL(2,ℤ)):Matrix (Fin 2) (Fin 2) ℤ) 1 0=0:=by simp
 have hb:((-1:SL(2,ℤ)):Matrix (Fin 2) (Fin 2) ℤ) 1 1 = -1:=by simp
 rw [ha,hb]
 simp [hk.neg.neg_one_zpow]
open CongruenceSubgroup in
lemma Qjv {f:ℍ→ ℂ} {k:ℤ} (hk:Even k)
  (hT:f ∣[k] ModularGroup.T=f) (hV:f ∣[k] Qk=f) :
  ∀ γ∈ (Gamma0 4:Subgroup (GL (Fin 2) ℝ)),f ∣[k] γ=f:=by
 have hG:(Gamma0 4:Subgroup (GL (Fin 2) ℝ)) =
   Subgroup.closure ({Matrix.SpecialLinearGroup.mapGL ℝ (-1:SL(2,ℤ)),
    Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.T,
    Matrix.SpecialLinearGroup.mapGL ℝ Qk}:Set (GL (Fin 2) ℝ)):=by
  change Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ) (Gamma0 4)=_
  rw [QoB,MonoidHom.map_closure,Set.image_insert_eq,Set.image_insert_eq,
   Set.image_singleton]
 rw [SlashInvariantForm.slash_action_generators hG]
 intro γ hγ
 simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hγ
 rcases hγ with rfl | rfl | rfl
 · exact Qls f k hk
 · exact hT
 · exact hV
lemma Qhc :
  ∀ γ∈ (CongruenceSubgroup.Gamma0 4:Subgroup (GL (Fin 2) ℝ)),
    (fun z=>Qm z^4) ∣[(2:ℤ)] γ=fun z=>Qm z^4 :=
 Qjv ⟨1,rfl⟩ Qm0 QlL
lemma Qgb :
  ∀ γ∈ (CongruenceSubgroup.Gamma0 4:Subgroup (GL (Fin 2) ℝ)),
    (fun z=>Qn z^4) ∣[(2:ℤ)] γ=fun z=>Qn z^4 :=
 Qjv ⟨1,rfl⟩ Qk9 Qlm
section
open Function
open scoped Real
lemma Qnw (γ:SL(2,ℤ)) (z:ℍ) :
  UpperHalfPlane.denom (γ:GL (Fin 2) ℝ) z=(γ 1 0:ℂ)*(z:ℂ)+(γ 1 1:ℂ):=by
 simp [UpperHalfPlane.denom]
def Qz (f:ℍ→ ℂ) (_w:ℝ):Prop :=
 ∃ C:ℝ,∃ N:ℕ,0≤ C∧ ∀ z:ℍ,‖f z‖ ≤ C*(1+z.im⁻¹)^N
lemma QjP (z:ℍ):1≤ 1+z.im⁻¹:=le_add_of_nonneg_right (inv_nonneg.2 z.im_pos.le)
lemma QnW (h:ℝ) (q:ℂ):(Periodic.invQParam h q).re=h / (2*π)*arg q:=by
 simp only [Periodic.invQParam,←div_div,div_I,neg_mul,neg_re,mul_re,mul_im,div_ofReal_re,
  div_ofNat_re,ofReal_re,Complex.I_re,mul_zero,div_ofReal_im,div_ofNat_im,ofReal_im,zero_div,Complex.I_im,
  mul_one,sub_zero,zero_mul,log_im,log_re,zero_sub,neg_neg,sub_self,neg_zero,add_zero]
lemma Qlg {g:ℍ→ ℂ} (hg:MDiff g) (hper:∀ z:ℍ,g ((4:ℝ) +ᵥ z)=g z)
  {C:ℝ} {N:ℕ} (hb:∀ z:ℍ,|z.re| ≤ 2→ 1≤ z.im→ ‖g z‖ ≤ C*z.im^N) :
  IsBoundedAtImInfty g:=by
 set F:ℂ→ ℂ:=g ∘ ofComplex
 have hπ:=Real.pi_pos
 have hF:Periodic F 4:=by
  intro w
  by_cases hw:0 < w.im
  · have he:0 < (w+4).im:=by simpa using hw
    simp only [F,comp_apply,ofComplex_apply_of_im_pos he,ofComplex_apply_of_im_pos hw]
    convert hper ⟨w,hw⟩ using 2; ext; simp [add_comm]
  · have he:(w+4).im≤ 0:=by simpa using hw
    simp [F,ofComplex_apply_of_im_nonpos he,ofComplex_apply_of_im_nonpos (not_lt.1 hw)]
 have h4:(4:ℝ)≠ 0:=by norm_num
 have hh:Metric.ball (0:ℂ) 1∈ 𝓝 (0:ℂ):=Metric.ball_mem_nhds 0 one_pos
 set f0:ℂ→ ℂ:=F ∘ Periodic.invQParam 4
 have hd:DifferentiableOn ℂ f0 (Metric.ball 0 1 \ {0}):=by
  intro q hq
  have ha:q≠ 0:=hq.2
  have hu:‖q‖ < 1:=by simpa using hq.1
  have hv:0 < (Periodic.invQParam 4 q).im:=by
   rw [Periodic.im_invQParam]
   exact mul_pos_of_neg_of_neg (by rw [neg_div]; exact neg_neg_of_pos (by positivity))
    (Real.log_neg (norm_pos_iff.2 ha) hu)
  have hi:DifferentiableAt ℂ (Periodic.cuspFunction 4 F) q:=by
   rw [←Periodic.qParam_right_inv h4 ha]
   exact Periodic.differentiableAt_cuspFunction h4 hF
    ((UpperHalfPlane.mdifferentiable_iff.1 hg).differentiableAt
      (isOpen_upperHalfPlaneSet.mem_nhds hv))
  have heq:f0 =ᶠ[𝓝 q] Periodic.cuspFunction 4 F:=by
   filter_upwards [isOpen_compl_singleton.mem_nhds ha] with x hx
   exact (Periodic.cuspFunction_eq_of_nonzero 4 F hx).symm
  exact (hi.congr_of_eventuallyEq heq).differentiableWithinAt
 have ho:(fun q=>f0 q - f0 0) =o[𝓝[≠] 0] fun q=>(q - 0)⁻¹:=by
  simp only [sub_zero]
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have ht:Tendsto (fun q=>(Periodic.invQParam 4 q).im) (𝓝[≠] (0:ℂ)) atTop :=
   tendsto_comap_iff.1 (Periodic.invQParam_tendsto (by norm_num:(0:ℝ) < 4))
  have hx:Tendsto (fun t:ℝ=>π / 2*t) atTop atTop:=tendsto_id.const_mul_atTop (by positivity)
  have h1:=((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero N).comp hx).const_mul (|C| * (2 / π)^N)
  have h2:=((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp hx).const_mul ‖f0 0‖
  have hφ:Tendsto (fun t:ℝ=>(|C| * t^N+‖f0 0‖)*Real.exp (-(π / 2*t))) atTop (𝓝 0):=by
   have:=h1.add h2
   simp only [mul_zero,add_zero] at this
   refine this.congr' (Eventually.of_forall fun t=>?_)
   simp only [comp_apply,pow_zero,one_mul,mul_pow]
   have hk:(2 / π)^N*(π / 2)^N=1:=by
    rw [←mul_pow,div_mul_div_comm,mul_comm (2:ℝ) π,div_self (by positivity),one_pow]
   linear_combination (|C| * t^N*Real.exp (-(π / 2*t)))*hk
  filter_upwards [ht.eventually (hφ.eventually (gt_mem_nhds hε)),ht.eventually (eventually_ge_atTop 1),
   self_mem_nhdsWithin] with q hφq hm ha
  set w:=Periodic.invQParam 4 q
  have hf:0 < w.im:=by linarith
  have hc : |(⟨w,hf⟩:ℍ).re| ≤ 2:=by
   change |w.re| ≤ 2
   rw [QnW,abs_mul,abs_of_pos (by positivity:(0:ℝ) < 4 / (2*π))]
   calc 4 / (2*π) * |arg q| ≤ 4 / (2*π)*π:=by gcongr; exact abs_arg_le_pi q
    _=2:=by field_simp; norm_num
  have e:f0 q=g ⟨w,hf⟩:=by
   show g (ofComplex w)=_; rw [ofComplex_apply_of_im_pos hf]
  have hA:‖f0 q‖ ≤ |C| * w.im^N:=by
   rw [e]; exact (hb _ hc hm).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  have hn:‖q⁻¹‖=Real.exp (π / 2*w.im):=by
   have hy:q≠ 0:=ha
   have hs:Real.log ‖q‖ = -(π / 2*w.im):=by
    simp only [w,Periodic.im_invQParam]; field_simp; ring
   rw [norm_inv,←Real.exp_log (norm_pos_iff.2 hy),hs,Real.exp_neg,inv_inv]
  rw [hn]
  have hr:=Real.exp_pos (π / 2*w.im)
  have hφq':(|C| * w.im^N+‖f0 0‖) < ε*Real.exp (π / 2*w.im):=by
   have:=hφq
   rw [Real.exp_neg] at this
   rwa [←div_eq_mul_inv,div_lt_iff₀ hr] at this
  calc ‖f0 q - f0 0‖ ≤ ‖f0 q‖+‖f0 0‖:=norm_sub_le _ _
   _≤ |C| * w.im^N+‖f0 0‖:=by linarith
   _≤ ε*Real.exp (π / 2*w.im):=hφq'.le
 have hp:=Complex.differentiableOn_update_limUnder_of_isLittleO hh hd ho
 have hl:ContinuousAt (Periodic.cuspFunction 4 F) 0:=(hp.differentiableAt hh).continuousAt
 obtain ⟨δ,hδ,hδb⟩:=Metric.continuousAt_iff.1 hl 1 one_pos
 rw [UpperHalfPlane.isBoundedAtImInfty_iff]
 refine ⟨‖Periodic.cuspFunction 4 F 0‖+1,|Real.log δ| + 1,fun z hz=>?_⟩
 have hq:dist (Periodic.qParam 4 (z:ℂ)) 0 < δ:=by
  rw [dist_zero_right,Periodic.norm_qParam,←Real.exp_log hδ,Real.exp_lt_exp]
  have:=neg_abs_le (Real.log δ)
  have hj:(z:ℂ).im=z.im:=rfl
  rw [hj]
  nlinarith [z.im_pos,Real.pi_gt_three]
 have heq:Periodic.cuspFunction 4 F (Periodic.qParam 4 (z:ℂ))=g z:=by
  rw [Periodic.eq_cuspFunction h4 hF]; simp [F]
 have:=hδb hq
 rw [dist_eq_norm] at this
 rw [←heq]
 have:=norm_sub_norm_le (Periodic.cuspFunction 4 F (Periodic.qParam 4 (z:ℂ)))
  (Periodic.cuspFunction 4 F 0)
 linarith
open CongruenceSubgroup in
lemma QfO {f:ℍ→ ℂ} {k:ℤ} {w:ℝ} (hk:0≤ k)
  (hinv:∀ γ:SL(2,ℤ),γ∈ Gamma0 4→ f ∣[k] γ=f) (hf:MDiff f)
  (hg:Qz f w) {c:OnePoint ℝ}
  (hc:IsCusp c (Gamma0 4:Subgroup (GL (Fin 2) ℝ))):c.IsBoundedAt f k:=by
 rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
 rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
 intro γ _
 obtain ⟨C,N,hC,hb⟩:=hg
 set c:ℝ:=(γ 1 0:ℝ); set d:ℝ:=(γ 1 1:ℝ)
 set K:ℝ:=(2 * |c| + |d|)^2+c^2
 refine Qlg (C:=C*(1+K)^N) (N:=N) ?_ ?_ ?_
 · rw [ModularForm.SL_slash]; exact hf.slash k _
 · intro z
   have hm:γ*ModularGroup.T^(4:ℤ)*γ⁻¹∈ Gamma0 4:=by
    have h:=(Gamma_normal 4).conj_mem _
     (ModularGroup_T_pow_mem_Gamma 4 4 dvd_rfl) γ
    exact Gamma0_mem.2 (Gamma_mem.1 h).2.2.1
   have h2:(f ∣[k] γ) ∣[k] (ModularGroup.T^(4:ℤ))=f ∣[k] γ:=by
    rw [←SlashAction.slash_mul,show γ*ModularGroup.T^(4:ℤ) =
     (γ*ModularGroup.T^(4:ℤ)*γ⁻¹)*γ by group,SlashAction.slash_mul,hinv _ hm]
   have h3:=congrFun h2 z
   have hd:UpperHalfPlane.denom ((ModularGroup.T^(4:ℤ):SL(2,ℤ)):GL (Fin 2) ℝ) z=1:=by
    rw [Qnw,ModularGroup.coe_T_zpow]; simp
   rw [ModularForm.SL_slash_apply (f ∣[k] γ),hd,one_zpow,mul_one,
    UpperHalfPlane.modular_T_zpow_smul] at h3
   simpa using h3
 · intro z hr ht
   have hy:0 < z.im:=z.im_pos
   have hd:UpperHalfPlane.denom γ z=(c:ℂ)*(z:ℂ)+(d:ℂ):=by
    simp [UpperHalfPlane.denom,c,d]
   have ha:Complex.normSq (UpperHalfPlane.denom γ z)=(c*z.re+d)^2+(c*z.im)^2:=by
    rw [hd,Complex.normSq_apply]; simp; ring
   have hj:(γ 0 0:ℝ)*d - (γ 0 1:ℝ)*c=1:=by
    have:=γ.2; rw [Matrix.det_fin_two] at this
    simp only [c,d]; exact_mod_cast this
   have hl:1≤ Complex.normSq (UpperHalfPlane.denom γ z):=by
    rw [ha]
    rcases eq_or_ne (γ 1 0) 0 with h0 | h0
    · have hh:c=0:=by simp [c,h0]
      rw [hh] at hj ⊢
      have:d^2=1:=by
       have hi:(γ 0 0)*(γ 1 1)=1:=by
        have:=γ.2; rw [Matrix.det_fin_two,h0,mul_zero,sub_zero] at this; exact this
       rcases Int.eq_one_or_neg_one_of_mul_eq_one' hi with ⟨_,h⟩ | ⟨_,h⟩ <;> simp [d,h]
      nlinarith
    · have ho:1≤ c^2:=by
       have:1≤ |(γ 1 0)| := Int.one_le_abs h0
       have:(1:ℝ)≤ |c| := by simp only [c]; exact_mod_cast this
       nlinarith [abs_nonneg c,sq_abs c]
      have he:1≤ z.im^2:=by nlinarith
      nlinarith [mul_le_mul ho he zero_le_one (by positivity),sq_nonneg (c*z.re+d)]
   have hD:1≤ ‖UpperHalfPlane.denom γ z‖:=by
    rw [Complex.normSq_eq_norm_sq] at hl
    nlinarith [norm_nonneg (UpperHalfPlane.denom γ z)]
   have hq:Complex.normSq (UpperHalfPlane.denom γ z)≤ K*z.im^2:=by
    rw [ha]
    have h1 : |c*z.re+d| ≤ 2 * |c| + |d| := by
     calc |c*z.re+d| ≤ |c*z.re| + |d| := abs_add_le _ _
      _ = |c| * |z.re| + |d| := by rw [abs_mul]
      _≤ 2 * |c| + |d| := by nlinarith [abs_nonneg c]
    have h2:(c*z.re+d)^2≤ (2 * |c| + |d|)^2:=by
     rw [←sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have he:1≤ z.im^2:=by nlinarith
    simp only [K]; nlinarith [sq_nonneg (2 * |c| + |d|),sq_nonneg c]
   have hK:0≤ K:=by positivity
   have hs:(γ • z).im⁻¹≤ K*z.im:=by
    rw [ModularGroup.im_smul_eq_div_normSq,inv_div,div_le_iff₀ hy]; nlinarith
   have hp:1+(γ • z).im⁻¹≤ (1+K)*z.im:=by nlinarith
   have hn:‖UpperHalfPlane.denom γ z‖^(-k)≤ 1:=zpow_le_one_of_nonpos₀ hD (by omega)
   rw [ModularForm.SL_slash_apply,norm_mul,norm_zpow]
   calc ‖f (γ • z)‖*‖UpperHalfPlane.denom γ z‖^(-k)≤ ‖f (γ • z)‖*1 :=
         mul_le_mul_of_nonneg_left hn (norm_nonneg _)
    _≤ C*(1+(γ • z).im⁻¹)^N:=by rw [mul_one]; exact hb _
    _≤ C*((1+K)*z.im)^N:=by
        gcongr
    _=C*(1+K)^N*z.im^N:=by rw [mul_pow]; ring
lemma Qz.add {f g:ℍ→ ℂ} {w:ℝ} (hf:Qz f w) (hg:Qz g w) :
  Qz (fun z=>f z+g z) w:=by
 obtain ⟨C,N,hC,h⟩:=hf; obtain ⟨D,M,hD,k⟩:=hg
 refine ⟨C+D,N+M,by positivity,fun z=>?_⟩
 have h1:=QjP z
 calc ‖f z+g z‖ ≤ ‖f z‖+‖g z‖:=norm_add_le _ _
  _≤ C*(1+z.im⁻¹)^(N+M)+D*(1+z.im⁻¹)^(N+M):=add_le_add
      ((h z).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by omega)) hC))
      ((k z).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by omega)) hD))
  _=_:=by ring
lemma Qz.const_mul (c:ℂ) {f:ℍ→ ℂ} {w:ℝ} (hf:Qz f w) :
  Qz (fun z=>c*f z) w:=by
 obtain ⟨C,N,hC,h⟩:=hf
 exact ⟨‖c‖*C,N,by positivity,fun z=>by
  rw [norm_mul,mul_assoc]; exact mul_le_mul_of_nonneg_left (h z) (norm_nonneg c)⟩
open Finset in
lemma Qz.sum {ι:Type*} (s:Finset ι) {f:ι→ ℍ→ ℂ} {w:ℝ}
  (h:∀ i∈ s,Qz (f i) w):Qz (fun z=>∑ i∈ s,f i z) w:=by
 classical
 induction s using Finset.induction_on with
 | empty=>exact ⟨0,0,le_rfl,fun z=>by simp⟩
 | insert a t ha ih =>
   simp only [sum_insert ha]
   exact (h a (mem_insert_self a t)).add (ih fun i hi=>h i (mem_insert_of_mem hi))
lemma Qz.mul {f g:ℍ→ ℂ} {w1 w2:ℝ} (hf:Qz f w1) (hg:Qz g w2) :
  Qz (fun z=>f z*g z) (w1+w2):=by
 obtain ⟨C,N,hC,h⟩:=hf; obtain ⟨D,M,hD,k⟩:=hg
 refine ⟨C*D,N+M,by positivity,fun z=>?_⟩
 rw [norm_mul,pow_add]
 calc ‖f z‖*‖g z‖ ≤ (C*(1+z.im⁻¹)^N)*(D*(1+z.im⁻¹)^M) :=
       mul_le_mul (h z) (k z) (norm_nonneg _) (by have:=QjP z; positivity)
  _=_:=by ring
lemma Qz.one:Qz (fun _=>1) 0:=⟨1,0,zero_le_one,fun z=>by simp⟩
lemma Qz.pow {f:ℍ→ ℂ} {w:ℝ} (hf:Qz f w) :
  ∀ n:ℕ,Qz (fun z=>f z^n) ((n:ℝ)*w)
 | 0=>by simpa using Qz.one
 | n+1=>by
   have h:=(hf.pow n).mul hf
   simpa [pow_succ,Nat.cast_add,add_mul] using h
lemma Qks {τ:ℂ} {y:ℝ} (hy:0 < y) (hτ:τ.im=2*y) :
  ‖jacobiTheta τ‖ ≤ 1*(1+y⁻¹)^1:=by
 have hτ0:0 < τ.im:=by rw [hτ]; positivity
 have h:=norm_jacobiTheta_sub_one_le hτ0
 set u:=Real.exp (-π*τ.im)
 have hu:0 < u:=Real.exp_pos _
 have key:u*(2*π*y+1)≤ 1:=by
  have h1:=Real.add_one_le_exp (2*π*y)
  have h2:u*Real.exp (2*π*y)=1:=by
   rw [←Real.exp_add,hτ]; ring_nf; exact Real.exp_zero
  calc u*(2*π*y+1)≤ u*Real.exp (2*π*y):=mul_le_mul_of_nonneg_left h1 hu.le
   _=1:=h2
 have ha:u < 1:=by
  have:0 < 2*π*y:=by positivity
  nlinarith [mul_pos hu this]
 have hb:2 / (1 - u)*u≤ y⁻¹:=by
  rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith),inv_mul_eq_div,le_div_iff₀ hy]
  nlinarith [Real.pi_gt_three]
 have:=norm_sub_norm_le (jacobiTheta τ) 1
 simp only [norm_one] at this
 rw [one_mul,pow_one]; linarith
lemma QdA:Qz Qm ((1:ℝ) / 2) :=
 ⟨1,1,zero_le_one,fun z=>Qks z.im_pos (by simp [Qm])⟩
lemma Qdb:Qz Qn ((1:ℝ) / 2) :=
 ⟨1,1,zero_le_one,fun z=>Qks z.im_pos (by simp [Qn])⟩
end
lemma Qid:MDiff (fun z=>Qm z^4):=by
 rw [UpperHalfPlane.mdifferentiable_iff]
 refine DifferentiableOn.congr (f:=fun z:ℂ=>jacobiTheta (2*z)^4) (fun z hz=>?_)
  (fun z hz=>by simp [Qm,ofComplex_apply_of_im_pos hz])
 have h2:0 < (2*z).im:=by simpa using hz
 exact (((differentiableAt_jacobiTheta h2).comp z
  (differentiableAt_id.const_mul (2:ℂ))).pow 4).differentiableWithinAt
def Qch:ModularForm (CongruenceSubgroup.Gamma0 4) 2 where
 toFun:=fun z=>Qm z^4
 slash_action_eq':=Qhc
 holo':=Qid
 bdd_at_cusps':=fun hc=>QfO (by norm_num) (fun g hg=>Qhc _ ⟨g,hg,rfl⟩)
  Qid (QdA.pow 4) hc
lemma Qg7:MDiff (fun z=>Qn z^4):=by
 rw [UpperHalfPlane.mdifferentiable_iff]
 refine DifferentiableOn.congr (f:=fun z:ℂ=>jacobiTheta (2*z+1)^4) (fun z hz=>?_)
  (fun z hz=>by simp [Qn,ofComplex_apply_of_im_pos hz])
 have h2:0 < (2*z+1).im:=by simpa using hz
 exact (((differentiableAt_jacobiTheta h2).comp z
  ((differentiableAt_id.const_mul (2:ℂ)).add_const 1)).pow 4).differentiableWithinAt
def QcF:ModularForm (CongruenceSubgroup.Gamma0 4) 2 where
 toFun:=fun z=>Qn z^4
 slash_action_eq':=Qgb
 holo':=Qg7
 bdd_at_cusps':=fun hc=>QfO (by norm_num) (fun g hg=>Qgb _ ⟨g,hg,rfl⟩)
  Qg7 (Qdb.pow 4) hc
theorem Qc1:Qu Qch Qe :=
 Qci.pow 4
theorem QdD:Qu QcF Qd :=
 Qcv.pow 4
open CongruenceSubgroup in
lemma Qmr :
  Nat.card (𝒮ℒ ⧸ (Gamma0 4:Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ)≤ 6:=by
 let reps:Fin 6→ SL(2,ℤ) :=
  ![1,QeN,ModularGroup.S,ModularGroup.S*ModularGroup.T,
    ModularGroup.S*ModularGroup.T^2,ModularGroup.S*ModularGroup.T^3]
 let φ:Fin 6 →
     𝒮ℒ ⧸ (Gamma0 4:Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ :=
  fun i=>QuotientGroup.mk ⟨Matrix.SpecialLinearGroup.mapGL ℝ (reps i)⁻¹,⟨(reps i)⁻¹,rfl⟩⟩
 have hc:Function.Surjective φ:=by
  intro q
  induction q using Quotient.inductionOn with
  | h x =>
    obtain ⟨γ,hγ⟩:=x.2
    obtain ⟨g,hg,hb⟩:=Qll γ⁻¹
    have ha:∃ i:Fin 6,γ⁻¹=g*reps i:=by
     rcases hb with h | h | ⟨k,h⟩
     · exact ⟨0,by simpa [reps] using h⟩
     · exact ⟨1,by simpa [reps] using h⟩
     · fin_cases k
       · exact ⟨2,by simpa [reps] using h⟩
       · exact ⟨3,by simpa [reps] using h⟩
       · exact ⟨4,by simpa [reps] using h⟩
       · exact ⟨5,by simpa [reps] using h⟩
    obtain ⟨i,hi⟩:=ha
    refine ⟨i,?_⟩
    change QuotientGroup.mk ⟨Matrix.SpecialLinearGroup.mapGL ℝ (reps i)⁻¹,_⟩=QuotientGroup.mk x
    rw [QuotientGroup.eq]
    change ((Matrix.SpecialLinearGroup.mapGL ℝ (reps i)⁻¹)⁻¹*x.1) ∈
     (Gamma0 4:Subgroup (GL (Fin 2) ℝ))
    rw [←hγ,←map_inv,inv_inv,←map_mul]
    refine ⟨reps i*γ,?_,rfl⟩
    have hd:reps i*γ=g⁻¹:=by
     have h1:γ=(reps i)⁻¹*g⁻¹:=by
      have:=congr_arg Inv.inv hi
      simpa [_root_.mul_inv_rev] using this
     rw [h1,mul_inv_cancel_left]
    rw [hd]
    exact inv_mem hg
 calc Nat.card (𝒮ℒ ⧸ (Gamma0 4:Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ)
   ≤ Nat.card (Fin 6):=Nat.card_le_card_of_surjective φ hc
  _=6:=by simp
open CongruenceSubgroup in
lemma Qoh (h:𝒮ℒ) :
  (CongruenceSubgroup.Gamma 4:Subgroup (GL (Fin 2) ℝ)) ≤
    ConjAct.toConjAct (h.1⁻¹)⁻¹ •
     (Gamma0 4:Subgroup (GL (Fin 2) ℝ)):=by
 obtain ⟨γ,hγ⟩:=h.2
 rintro x ⟨y,hy,rfl⟩
 rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem,inv_inv,←map_inv,ConjAct.smul_def,
  ←hγ,←map_inv,ConjAct.ofConjAct_toConjAct,←map_inv,inv_inv,←map_mul,←map_mul]
 refine ⟨γ⁻¹*y*γ,?_,rfl⟩
 have ha:γ⁻¹*y*γ∈ CongruenceSubgroup.Gamma 4:=by
  have:=(Gamma_normal 4).conj_mem y hy γ⁻¹
  simpa [mul_assoc] using this
 exact Gamma1_in_Gamma0 4 (by
  rw [Gamma1_mem]
  rw [Gamma_mem] at ha
  exact ⟨ha.1,ha.2.2.2,ha.2.2.1⟩)
lemma QjZ {F:Type*} [FunLike F ℍ ℂ] (f:F)
  (hfper:Function.Periodic ((f:ℍ→ ℂ) ∘ ofComplex) 1)
  (hfhol:MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) (f:ℍ→ ℂ))
  (hfbdd:IsBoundedAtImInfty (f:ℍ→ ℂ)) :
  (∀ n:ℕ,(qExpansion 4 (f:ℍ→ ℂ)).coeff (4*n)=(qExpansion 1 (f:ℍ→ ℂ)).coeff n) ∧
  (∀ j:ℕ,¬ 4∣ j→ (qExpansion 4 (f:ℍ→ ℂ)).coeff j=0):=by
 have he:Function.Periodic ((f:ℍ→ ℂ) ∘ ofComplex) 4:=by
  intro w
  simpa [nsmul_eq_mul] using hfper.nsmul 4 w
 let c:ℕ→ ℂ:=fun j=>if 4∣ j then (qExpansion 1 (f:ℍ→ ℂ)).coeff (j / 4) else 0
 have hd:∀ z:ℍ,HasSum (fun j:ℕ=>c j • Function.Periodic.qParam 4 (z:ℂ)^j) (f z):=by
  intro z
  have h1:=UpperHalfPlane.hasSum_qExpansion one_pos hfper hfhol hfbdd z
  let φ:ℕ→ ℕ:=fun n=>4*n
  have hφ_inj:Function.Injective φ:=fun a b h=>by dsimp only [φ] at h; omega
  have hc:∀ j:ℕ,j ∉ Set.range φ →
    c j • Function.Periodic.qParam 4 (z:ℂ)^j=0:=by
   intro j hj
   have hb:¬ 4∣ j:=fun ⟨k,hk⟩=>hj ⟨k,hk.symm⟩
   simp [c,hb]
  rw [←hφ_inj.hasSum_iff hc]
  refine h1.congr_fun fun n=>?_
  simp only [Function.comp_apply,φ,c,dvd_mul_right,↓reduceIte,
   Nat.mul_div_right _ (by norm_num:0 < 4),smul_eq_mul]
  congr 1
  simp only [Function.Periodic.qParam,←Complex.exp_nat_mul]
  congr 1
  push_cast
  ring
 have ha:=UpperHalfPlane.qExpansion_coeff_unique f (h:=4) (by norm_num)
  (UpperHalfPlane.analyticAt_cuspFunction_zero (by norm_num) he hfhol hfbdd) hd
 refine ⟨fun n=>?_,fun j hj=>?_⟩
 · have:=ha (4*n)
   simpa [c] using this.symm
 · have:=ha j
   simpa [c,hj] using this.symm
open PowerSeries Finset CongruenceSubgroup in
theorem QnN (m:ℕ) (hm:Even m)
  (f:ModularForm (Gamma0 4) (m:ℤ))
  (h0:∀ n≤ m / 2,(qExpansion 1 (f:ℍ→ ℂ)).coeff n=0) :
  f=0:=by
 let Q:=𝒮ℒ ⧸ (Gamma0 4:Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ
 let _:Fintype Q:=Fintype.ofFinite Q
 let _:DecidableEq Q:=Classical.decEq Q
 let N:=ModularForm.norm 𝒮ℒ f
 have hB:Nat.card Q≤ 6:=Qmr
 have hd:(4:ℝ)∈ (CongruenceSubgroup.Gamma 4:Subgroup (GL (Fin 2) ℝ)).strictPeriods:=by
  simp
 have he:∀ q:Q,AnalyticAt ℂ (cuspFunction 4 (SlashInvariantForm.quotientFunc f q)) 0:=by
  intro q
  induction q using Quotient.inductionOn with
  | h h =>
    let g:=ModularForm.translate f h.1⁻¹
    have ht:=Qoh h
    have h4:(4:ℝ)∈ (ConjAct.toConjAct (h.1⁻¹)⁻¹ •
      (Gamma0 4:Subgroup (GL (Fin 2) ℝ))).strictPeriods:=by
     rw [Subgroup.mem_strictPeriods_iff] at hd ⊢
     exact ht hd
    have hu:Function.Periodic ((g:ℍ→ ℂ) ∘ ofComplex) 4 :=
     SlashInvariantFormClass.periodic_comp_ofComplex g h4
    have hf:IsBoundedAtImInfty (g:ℍ→ ℂ):=by
     have hk:IsCusp OnePoint.infty (ConjAct.toConjAct (h.1⁻¹)⁻¹ •
       (Gamma0 4:Subgroup (GL (Fin 2) ℝ))) :=
      Subgroup.isCusp_of_mem_strictPeriods (by norm_num) h4
     exact OnePoint.isBoundedAt_infty_iff.mp (g.bdd_at_cusps' hk)
    exact UpperHalfPlane.analyticAt_cuspFunction_zero (by norm_num) hu g.holo' hf
 have ho:∀ s:Finset Q,
   AnalyticAt ℂ (cuspFunction 4 (∏ q∈ s,SlashInvariantForm.quotientFunc f q)) 0 ∧
   qExpansion 4 (∏ q∈ s,SlashInvariantForm.quotientFunc f q) =
    ∏ q∈ s,qExpansion 4 (SlashInvariantForm.quotientFunc f q):=by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨?_,by simp [UpperHalfPlane.qExpansion_one]⟩
    rw [prod_empty]
    exact ModularFormClass.analyticAt_cuspFunction_zero
     (1:ModularForm (CongruenceSubgroup.Gamma 4) 0) (by norm_num) hd
  | insert a s ha ih =>
    rw [prod_insert ha,prod_insert ha]
    refine ⟨?_,(UpperHalfPlane.qExpansion_mul (he a) ih.1).trans (by rw [ih.2])⟩
    rw [UpperHalfPlane.cuspFunction_mul (he a).continuousAt ih.1.continuousAt]
    exact (he a).mul ih.1
 have hq:qExpansion 4 (N:ℍ→ ℂ) =
   qExpansion 4 (f:ℍ→ ℂ) *
   ∏ q∈ (univ:Finset Q).erase (QuotientGroup.mk (1:𝒮ℒ)),
     qExpansion 4 (SlashInvariantForm.quotientFunc f q):=by
  have hr:(N:ℍ→ ℂ)=∏ q∈ (univ:Finset Q),SlashInvariantForm.quotientFunc f q:=by
   ext z
   simp only [N,ModularForm.coe_norm,prod_apply]
   congr 1
  rw [hr,(ho univ).2,
   ←mul_prod_erase univ _ (mem_univ (QuotientGroup.mk (1:𝒮ℒ)))]
  congr 1
  have h1:SlashInvariantForm.quotientFunc f (QuotientGroup.mk (1:𝒮ℒ))=(f:ℍ→ ℂ):=by
   change SlashInvariantForm.quotientFunc f ⟦(1:𝒮ℒ)⟧=(f:ℍ→ ℂ)
   rw [SlashInvariantForm.quotientFunc_mk]
   simp
  rw [h1]
 have hh:Function.Periodic ((f:ℍ→ ℂ) ∘ ofComplex) 1 :=
  SlashInvariantFormClass.periodic_comp_ofComplex f (by simp)
 have hb:=QjZ f hh f.holo' (ModularFormClass.bdd_at_infty f)
 have hz:∀ j < 4*(m / 2+1),(qExpansion 4 (f:ℍ→ ℂ)).coeff j=0:=by
  intro j hj
  by_cases h4:4∣ j
  · obtain ⟨n,rfl⟩:=h4
    rw [hb.1 n]
    exact h0 n (by omega)
  · exact hb.2 j h4
 have hy:∀ j < 4*(m / 2+1),(qExpansion 4 (N:ℍ→ ℂ)).coeff j=0:=by
  intro j hj
  rw [hq,coeff_mul]
  refine sum_eq_zero fun kl hs=>?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hs
  rw [hz kl.1 (by omega),zero_mul]
 have hw:Function.Periodic ((N:ℍ→ ℂ) ∘ ofComplex) 1 :=
  SlashInvariantFormClass.periodic_comp_ofComplex N one_mem_strictPeriods_SL
 have hc:=QjZ N hw N.holo' (ModularFormClass.bdd_at_infty N)
 let N':ModularForm 𝒮ℒ ((m*Nat.card Q:ℕ):ℤ) :=
  ModularForm.mcast (by push_cast; rfl) N
 have hp:∀ n≤ (m*Nat.card Q) / 12,(qExpansion 1 (N':ℍ→ ℂ)).coeff n=0:=by
  intro n hn
  change (qExpansion 1 (N:ℍ→ ℂ)).coeff n=0
  rw [←hc.1 n]
  apply hy
  obtain ⟨k,rfl⟩:=hm
  have hmul:(k+k)*Nat.card Q≤ 12*k:=by nlinarith
  have hA:(k+k)*Nat.card Q / 12≤ k:=Nat.div_le_of_le_mul hmul
  omega
 have hg:((↑((m*Nat.card Q) / 12):ℕ∞) < (qExpansion 1 (N':ℍ→ ℂ)).order):=by
  have hl:((↑((m*Nat.card Q) / 12+1):ℕ∞)≤ (qExpansion 1 (N':ℍ→ ℂ)).order) :=
   nat_le_order _ _ fun i hi=>hp i (by omega)
  exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self _) hl
 have hx:N'=0:=ModularForm.sturm_bound_levelOne_nat hg
 have hv:N=0:=by
  simpa [N',ModularForm.mcast_eq_zero_iff] using hx
 exact DFunLike.coe_injective ((ModularForm.norm_eq_zero_iff 𝒮ℒ f).mp hv)
open PowerSeries in
theorem QbZ (m:ℕ) (hm:Even m)
  (f:ModularForm (CongruenceSubgroup.Gamma0 4) (m:ℤ)) (fPS:PowerSeries ℤ)
  (hq:Qu f fPS)
  (h0:∀ n≤ m / 2,coeff n fPS=0) :
  ∀ n:ℕ,coeff n fPS=0:=by
 have hb:f=0:=QnN m hm f fun n hn=>by
  rw [Qkh hq n,h0 n hn,Int.cast_zero]
 intro n
 have ha:(qExpansion 1 (f:ℍ→ ℂ)).coeff n=0:=by
  rw [hb]; simp [UpperHalfPlane.qExpansion_zero]
 rw [Qkh hq n] at ha
 exact Int.cast_eq_zero.mp ha
def Qcn:PowerSeries ℤ :=
 PowerSeries.mk fun n =>
  if n=0 then 1 else if (Nat.sqrt n)^2=n∧ Even (Nat.sqrt n) then 2 else 0
def QO:PowerSeries ℤ :=
 PowerSeries.mk fun n =>
  if (Nat.sqrt n)^2=n∧ Odd (Nat.sqrt n) then 1 else 0
open PowerSeries in
lemma QlB:Qg=Qcn+C 2*QO:=by
 ext n
 simp only [Qg,Qcn,QO,map_add,coeff_C_mul,coeff_mk]
 by_cases ha:n=0
 · subst ha; simp
 · by_cases hb:(Nat.sqrt n)^2=n
   · rcases Nat.even_or_odd (Nat.sqrt n) with he | ho
     · have hc:¬ Odd (Nat.sqrt n):=Nat.not_odd_iff_even.mpr he
       simp [ha,hb,he,hc]
     · have hd:¬ Even (Nat.sqrt n):=Nat.not_even_iff_odd.mpr ho
       simp [ha,hb,ho,hd]
   · simp [ha,hb]
open PowerSeries in
lemma QmW:Qf=Qcn - C 2*QO:=by
 ext n
 simp only [Qf,Qcn,QO,map_sub,coeff_C_mul,coeff_mk]
 by_cases ha:n=0
 · subst ha; simp
 · by_cases hb:(Nat.sqrt n)^2=n
   · rcases Nat.even_or_odd (Nat.sqrt n) with he | ho
     · have hc:¬ Odd (Nat.sqrt n):=Nat.not_odd_iff_even.mpr he
       simp [ha,hb,he,hc]
     · have hd:¬ Even (Nat.sqrt n):=Nat.not_even_iff_odd.mpr ho
       simp [ha,hb,ho,hd]
   · simp [ha,hb]
def Qbp:PowerSeries ℤ:=Qcn^3*QO+PowerSeries.C 4*Qcn*QO^3
open PowerSeries in
lemma QnM:C 16*Qbp=Qe - Qd:=by
 rw [Qe,Qd,QlB,QmW,Qbp]
 have h2:(C (2:ℤ))=2:=by simp
 have h4:(C (4:ℤ))=4:=by simp
 have ha:(C (16:ℤ))=16:=by simp
 rw [h2,h4,ha]
 ring
lemma QkS:PowerSeries.coeff 0 Qcn=1:=by simp [Qcn]
lemma Qer:PowerSeries.coeff 0 QO=0:=by simp [QO]
lemma QlJ:PowerSeries.coeff 1 QO=1:=by simp [QO]
open PowerSeries in
lemma QiT:coeff 0 Qbp=0:=by
 rw [coeff_zero_eq_constantCoeff_apply]
 simp only [Qbp,map_add,map_mul,map_pow,←coeff_zero_eq_constantCoeff_apply,
  Qer]
 ring
open PowerSeries in
lemma Qm8:coeff 1 Qbp=1:=by
 have ha:Finset.HasAntidiagonal.antidiagonal (1:ℕ)={(0,1),(1,0)}:=by decide
 have hb:coeff 0 (Qcn^3)=1:=by
  rw [coeff_zero_eq_constantCoeff_apply]
  simp only [map_pow,←coeff_zero_eq_constantCoeff_apply,QkS,one_pow]
 have hc:coeff 0 (QO^3)=0:=by
  rw [coeff_zero_eq_constantCoeff_apply]
  simp only [map_pow,←coeff_zero_eq_constantCoeff_apply,Qer]
  norm_num
 have he:coeff 0 (QO^2)=0:=by
  rw [coeff_zero_eq_constantCoeff_apply]
  simp only [map_pow,←coeff_zero_eq_constantCoeff_apply,Qer]
  norm_num
 have hd:coeff 1 (QO^3)=0:=by
  rw [pow_succ,coeff_mul,ha]
  simp [he,Qer]
 simp only [Qbp,map_add,coeff_mul,ha]
 simp [hb,hc,hd,Qer,QlJ]
open PowerSeries in
lemma Qnq:coeff 0 Qe=1:=by
 have h0:coeff 0 Qg=1:=by simp [Qg]
 rw [coeff_zero_eq_constantCoeff_apply]
 simp only [Qe,map_pow,←coeff_zero_eq_constantCoeff_apply,h0,one_pow]
open PowerSeries in
lemma QhE (j n:ℕ) (hn:n < j):coeff n (Qbp^j)=0:=by
 induction j generalizing n with
 | zero=>omega
 | succ j ih =>
   rw [pow_succ,coeff_mul]
   refine Finset.sum_eq_zero fun kl ha=>?_
   rw [Finset.HasAntidiagonal.mem_antidiagonal] at ha
   rcases eq_or_ne kl.2 0 with h0 | hb
   · rw [h0,QiT,mul_zero]
   · rw [ih kl.1 (by omega),zero_mul]
open PowerSeries in
lemma Qnj (j:ℕ):coeff j (Qbp^j)=1:=by
 induction j with
 | zero=>simp
 | succ j ih =>
   rw [pow_succ,coeff_mul]
   rw [Finset.sum_eq_single (j,1)]
   · rw [ih,Qm8,mul_one]
   · intro kl hb ha
     rw [Finset.HasAntidiagonal.mem_antidiagonal] at hb
     by_cases h2:kl.2=0
     · rw [h2,QiT,mul_zero]
     · have h1:kl.1 < j:=by
        have:kl.2≠ 1:=fun heq=>ha (Prod.ext (by omega) heq)
        omega
       rw [QhE j kl.1 h1,zero_mul]
   · intro h; exact (h (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)).elim
def QeD:ModularForm (CongruenceSubgroup.Gamma0 4) 2 :=
 ((16:ℂ)⁻¹) • (Qch - QcF)
lemma Qmd:Qu QeD Qbp:=by
 intro z
 have ha:=Qc1.sub QdD
 rw [←QnM] at ha
 have hmul:=(ha z).mul_left (16:ℂ)⁻¹
 refine hmul.congr_fun fun n=>?_
 rw [PowerSeries.coeff_C_mul,Int.cast_mul]
 push_cast
 ring
open PowerSeries CongruenceSubgroup in
theorem Qdt (m:ℕ) (hm:Even m) (p:ℕ) (hp:0 < p)
  (f:ModularForm (Gamma0 4) (m:ℤ)) (fPS:PowerSeries ℤ)
  (hq:Qu f fPS)
  (h0:∀ n≤ m / 2,(p:ℤ)∣ coeff n fPS) :
  ∀ n:ℕ,(p:ℤ)∣ coeff n fPS:=by
 have _:=hp
 obtain ⟨k,rfl⟩:=hm
 have hi:(k+k) / 2=k:=by omega
 rw [hi] at h0
 let basisMF:∀ j≤ k,ModularForm (Gamma0 4) ((k+k:ℕ):ℤ) :=
  fun j hj=>ModularForm.mcast (by omega)
   ((Qch.pow (k - j)).mul (QeD.pow j))
 let basisPS:ℕ→ PowerSeries ℤ:=fun j=>Qe^(k - j)*Qbp^j
 have hk:∀ j (hj:j≤ k),Qu (basisMF j hj) (basisPS j):=by
  intro j hj
  have h1:Qu (Qch.pow (k - j)) (Qe^(k - j)) :=
   (Qc1.pow (k - j)).congr_fun fun z=>(congrFun (ModularForm.coe_pow _ _) z).symm
  have h2:Qu (QeD.pow j) (Qbp^j) :=
   (Qmd.pow j).congr_fun fun z=>(congrFun (ModularForm.coe_pow _ _) z).symm
  exact (h1.mul h2).congr_fun fun z=>rfl
 have hf:∀ j n,n < j→ coeff n (basisPS j)=0:=by
  intro j n hn
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun kl hd=>?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hd
  rw [QhE j kl.2 (by omega),mul_zero]
 have hl:∀ j,coeff j (basisPS j)=1:=by
  intro j
  rw [coeff_mul]
  rw [Finset.sum_eq_single (0,j)]
  · have ho:coeff 0 (Qe^(k - j))=1:=by
     rw [coeff_zero_eq_constantCoeff_apply]
     simp only [map_pow,←coeff_zero_eq_constantCoeff_apply,Qnq,one_pow]
    rw [ho,Qnj j,mul_one]
  · intro kl hd hh
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hd
    have h2:kl.2 < j:=by
     by_contra hv
     exact hh (Prod.ext (by omega) (by omega))
    rw [QhE j kl.2 h2,mul_zero]
  · intro h; exact (h (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add j))).elim
 have hs:∀ r≤ k+1,
   ∃ g:ModularForm (Gamma0 4) ((k+k:ℕ):ℤ),
   ∃ gPS:PowerSeries ℤ,
     Qu g gPS ∧
     (∀ n,(p:ℤ)∣ coeff n (fPS - gPS)) ∧
     (∀ n < r,coeff n gPS=0):=by
  intro r
  induction r with
  | zero =>
    intro _
    exact ⟨f,fPS,hq,fun n=>by simp,fun n hn=>by omega⟩
  | succ r ih =>
    intro hr
    obtain ⟨g,gPS,hc,ha,hb⟩:=ih (by omega)
    let c:ℤ:=coeff r gPS
    have ht:(p:ℤ)∣ c:=by
     have h1:=h0 r (by omega)
     have h2:=ha r
     rw [map_sub] at h2
     have:c=coeff r fPS - (coeff r fPS - coeff r gPS):=by
      ring
     rw [this]
     exact dvd_sub h1 h2
    let g':=g - (c:ℂ) • basisMF r (by omega)
    let gPS':=gPS - C c*basisPS r
    refine ⟨g',gPS',?_,?_,?_⟩
    · exact hc.sub ((hk r (by omega)).smul_int c)
    · intro n
      have hu:fPS - gPS'=(fPS - gPS)+C c*basisPS r:=by ring
      rw [hu,map_add,coeff_C_mul]
      exact dvd_add (ha n) (dvd_mul_of_dvd_left ht _)
    · intro n hn
      simp only [gPS',map_sub,coeff_C_mul]
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hn) with he | rfl
      · rw [hb n he,hf r n he,mul_zero,sub_zero]
      · rw [hl n,mul_one,sub_self]
 obtain ⟨g,gPS,hc,ha,hb⟩:=hs (k+1) le_rfl
 have hg:∀ n,coeff n gPS=0 :=
  QbZ (k+k) ⟨k,rfl⟩ g gPS hc fun n hn=>hb n (by omega)
 intro n
 have:=ha n
 rw [map_sub,hg n,sub_zero] at this
 exact this
lemma Qu.add {f g:ℍ→ ℂ} {fPS gPS:PowerSeries ℤ}
  (hf:Qu f fPS) (hg:Qu g gPS) :
  Qu (fun z=>f z+g z) (fPS+gPS):=by
 intro z
 simpa [map_add,Int.cast_add,add_mul] using (hf z).add (hg z)
def Qcw (f:ℕ→ ℤ):ℕ→ ℤ
 | 0=>f 0
 | n+1=>Qcw f n+f (n+1)
lemma Qfs (f:ℕ→ ℤ) (n:ℕ) :
  Qcw f n=∑ i∈ Finset.range (n+1),f i:=by
 induction n with
 | zero=>simp [Qcw]
 | succ k ih=>rw [Qcw,ih,←Finset.sum_range_succ]
def Qbe (a b:ℕ→ ℤ) (k:ℕ):ℤ:=Qcw (fun i=>a i*b (k - i)) k
def Qb8 (k:ℕ):PowerSeries ℤ :=
 PowerSeries.mk fun m=>if m=0 then 1 else if k∣ m then 2 else 0
def Qbc (M:ℕ):PowerSeries ℤ :=
 ∏ k∈ Finset.Icc 1 M,Qb8 k
def Qdc (M n:ℕ):ℕ :=
 ∑ π∈ (Finset.univ:Finset (Nat.Partition n)).filter (fun π=>∀ p∈ π.parts,p≤ M),
   2^π.parts.toFinset.card
open PowerSeries Finset in
lemma QlF (M:ℕ) :
  ∀ n:ℕ,coeff n (Qbc M)=(Qdc M n:ℤ):=by
 induction M with
 | zero =>
   intro n
   simp only [Qbc,Icc_eq_empty (by norm_num:¬ 1≤ 0),prod_empty,
    Qdc]
   cases n with
   | zero =>
     have h1:(univ:Finset (Nat.Partition 0)).filter (fun π=>∀ p∈ π.parts,p≤ 0) =
       {⟨0,by simp,Multiset.sum_zero⟩}:=by
      ext π
      simp only [mem_filter,mem_univ,true_and,mem_singleton]
      constructor
      · intro _
        apply Nat.Partition.ext
        rw [Multiset.eq_zero_iff_forall_notMem]
        intro p hp
        have h1:=π.parts_pos hp
        have h2:=Multiset.le_sum_of_mem hp
        rw [π.parts_sum] at h2
        omega
      · rintro rfl; simp
     rw [h1]; simp
   | succ m =>
     have h0:(univ:Finset (Nat.Partition (m+1))).filter
       (fun π=>∀ p∈ π.parts,p≤ 0)=∅:=by
      rw [filter_eq_empty_iff]
      intro π _ ha
      have hc:π.parts≠ 0:=fun he=>by
       have:=π.parts_sum; rw [he] at this; simp at this
      obtain ⟨p,hp⟩:=Multiset.exists_mem_of_ne_zero hc
      have:=π.parts_pos hp
      have:=ha p hp
      omega
     rw [h0]; simp
 | succ M ih =>
   intro n
   have hy:Qbc (M+1)=Qbc M*Qb8 (M+1):=by
    simp only [Qbc]
    rw [show Icc 1 (M+1)=insert (M+1) (Icc 1 M) by
     ext x; simp only [mem_Icc,mem_insert]; omega]
    rw [prod_insert (by simp),mul_comm]
   rw [hy,Qee]
   have hg:∀ r:ℕ,coeff r (Qb8 (M+1)) =
     if r=0 then 1 else if M+1∣ r then 2 else 0:=fun r=>by simp [Qb8]
   have hv:∑ i∈ range (n+1),coeff i (Qbc M) *
     coeff (n - i) (Qb8 (M+1)) =
     ∑ j∈ range (n / (M+1)+1),
       ((if j=0 then (1:ℕ) else 2)*Qdc M (n - j*(M+1)):ℕ):=by
    have ho:∑ i∈ range (n+1),coeff i (Qbc M) *
      coeff (n - i) (Qb8 (M+1)) =
      ∑ r∈ range (n+1),coeff (n - r) (Qbc M) *
        coeff r (Qb8 (M+1)):=by
     refine sum_bij (fun i _=>n - i) (fun i hi=>by
      rw [mem_range] at hi ⊢; omega) (fun i1 hz i2 hA h=>by
      rw [mem_range] at hz hA; omega) (fun r hr=>⟨n - r,by
      rw [mem_range] at hr ⊢; omega,by
      rw [mem_range] at hr; omega⟩) (fun i hi=>by
      rw [mem_range] at hi; rw [Nat.sub_sub_self (by omega)])
    rw [ho]
    have hB:∑ r∈ range (n+1),coeff (n - r) (Qbc M) *
          coeff r (Qb8 (M+1)) =
      ∑ r∈ (range (n+1)).filter (fun r=>M+1∣ r),
        coeff (n - r) (Qbc M)*coeff r (Qb8 (M+1)):=by
     symm
     refine sum_subset (filter_subset _ _) fun r hr hs=>?_
     have hl:¬ M+1∣ r:=fun hd=>hs (mem_filter.mpr ⟨hr,hd⟩)
     have hq:r≠ 0:=fun h0=>hl (h0 ▸ dvd_zero _)
     rw [hg,if_neg hq,if_neg hl,mul_zero]
    rw [hB]
    symm
    rw [Nat.cast_sum]
    refine sum_bij (fun j _=>j*(M+1)) ?_ ?_ ?_ ?_
    · intro j hj
      rw [mem_range] at hj
      rw [mem_filter,mem_range]
      refine ⟨?_,dvd_mul_left _ _⟩
      have:j≤ n / (M+1):=by omega
      have:=Nat.mul_le_mul_right (M+1) this
      have:=Nat.div_mul_le_self n (M+1)
      omega
    · intro a _ b _ h; exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos M) h
    · intro r hr
      obtain ⟨hh,hu⟩:=mem_filter.mp hr
      rw [mem_range] at hh
      obtain ⟨j,rfl⟩:=hu
      refine ⟨j,mem_range.mpr ?_,mul_comm _ _⟩
      have ha:j≤ n / (M+1):=(Nat.le_div_iff_mul_le (Nat.succ_pos M)).mpr (by
       rw [mul_comm]; exact Nat.le_of_lt_succ hh)
      omega
    · intro j _
      rw [ih,hg]
      by_cases hj:j=0
      · subst hj; simp
      · have hc:j*(M+1)≠ 0:=mul_ne_zero hj (Nat.succ_ne_zero M)
        simp [hj,hc,dvd_mul_left,mul_comm]
   rw [hv]
   norm_cast
   symm
   let S:=(univ:Finset (Nat.Partition n)).filter (fun π=>∀ p∈ π.parts,p≤ M+1)
   have hC:∀ π∈ S,π.parts.count (M+1)∈ range (n / (M+1)+1):=by
    intro π _
    rw [mem_range,Nat.lt_succ_iff,Nat.le_div_iff_mul_le (show 0 < M+1 by omega)]
    have h1:Multiset.replicate (π.parts.count (M+1)) (M+1)≤ π.parts :=
     Multiset.le_count_iff_replicate_le.mp le_rfl
    have h2:=congrArg Multiset.sum (tsub_add_cancel_of_le h1)
    simp only [Multiset.sum_add,Multiset.sum_replicate,smul_eq_mul,π.parts_sum] at h2
    omega
   rw [Qdc,←sum_fiberwise_of_maps_to hC]
   refine sum_congr rfl fun j hj=>?_
   have hF:j*(M+1)≤ n:=by
    rw [mem_range,Nat.lt_succ_iff] at hj
    exact le_trans (Nat.mul_le_mul_right (M+1) hj) (Nat.div_mul_le_self n (M+1))
   let T:=(univ:Finset (Nat.Partition (n - j*(M+1)))).filter
    (fun π'=>∀ p∈ π'.parts,p≤ M)
   rw [Qdc,mul_sum]
   refine sum_bij
    (fun π hπ=>(⟨π.parts - Multiset.replicate j (M+1),
      fun hp=>π.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hp),
      by
       have hf:=(mem_filter.mp hπ).2
       have ha:Multiset.replicate j (M+1)≤ π.parts :=
        Multiset.le_count_iff_replicate_le.mp (le_of_eq hf.symm)
       have hsum:=congrArg Multiset.sum (tsub_add_cancel_of_le ha)
       simp only [Multiset.sum_add,Multiset.sum_replicate,smul_eq_mul,π.parts_sum] at hsum
       omega⟩:Nat.Partition (n - j*(M+1))))
    ?_ ?_ ?_ ?_
   · intro π hπ
     obtain ⟨hπS,hb⟩:=mem_filter.mp hπ
     have ha:=(mem_filter.mp hπS).2
     rw [mem_filter]
     refine ⟨mem_univ _,fun p hp=>?_⟩
     have hE:=ha p (Multiset.mem_of_le (Multiset.sub_le_self _ _) hp)
     have hc:p≠ M+1:=by
      rintro rfl
      have hn:0 < (π.parts - Multiset.replicate j (M+1)).count (M+1) :=
       Multiset.count_pos.mpr hp
      rw [Multiset.count_sub,Multiset.count_replicate_self,hb] at hn
      omega
     omega
   · intro π1 hπ1 π2 hπ2 heq
     have hD:=(mem_filter.mp hπ1).2
     have hw:=(mem_filter.mp hπ2).2
     have h1:Multiset.replicate j (M+1)≤ π1.parts :=
      Multiset.le_count_iff_replicate_le.mp (le_of_eq hD.symm)
     have h2:Multiset.replicate j (M+1)≤ π2.parts :=
      Multiset.le_count_iff_replicate_le.mp (le_of_eq hw.symm)
     ext
     have hp:π1.parts - Multiset.replicate j (M+1)=π2.parts - Multiset.replicate j (M+1) :=
      congrArg Nat.Partition.parts heq
     rw [←tsub_add_cancel_of_le h1,←tsub_add_cancel_of_le h2,hp]
   · intro π' hπ'
     have hk:=(mem_filter.mp hπ').2
     let π:Nat.Partition n:=⟨π'.parts+Multiset.replicate j (M+1),
      fun hp=>by
       rcases Multiset.mem_add.mp hp with h | h
       · exact π'.parts_pos h
       · rw [Multiset.eq_of_mem_replicate h]; omega,
      by simp [π'.parts_sum]; omega⟩
     have hnot:M+1 ∉ π'.parts:=fun h=>by have:=hk _ h; omega
     have hb:π.parts.count (M+1)=j:=by
      simp [π,Multiset.count_add,Multiset.count_eq_zero.mpr hnot]
     refine ⟨π,?_,?_⟩
     · rw [mem_filter]
       refine ⟨mem_filter.mpr ⟨mem_univ _,fun p hp=>?_⟩,hb⟩
       rcases Multiset.mem_add.mp hp with h | h
       · exact le_trans (hk p h) (Nat.le_succ M)
       · rw [Multiset.eq_of_mem_replicate h]
     · ext; simp [π]
   · intro π hπ
     obtain ⟨hπS,hb⟩:=mem_filter.mp hπ
     have ha:Multiset.replicate j (M+1)≤ π.parts :=
      Multiset.le_count_iff_replicate_le.mp (le_of_eq hb.symm)
     have hnot:M+1 ∉ (π.parts - Multiset.replicate j (M+1)).toFinset:=by
      rw [Multiset.mem_toFinset,←Multiset.count_pos,Multiset.count_sub,
       Multiset.count_replicate_self,hb]
      omega
     by_cases hm:j=0
     · subst hm; simp
     · have hf:M+1∈ π.parts:=Multiset.count_pos.mp (by omega)
       have ht:π.parts.toFinset=insert (M+1) (π.parts - Multiset.replicate j (M+1)).toFinset:=by
        ext x
        simp only [Multiset.mem_toFinset,mem_insert]
        by_cases hx:x=M+1
        · subst hx; simp [hf]
        · simp only [hx,false_or,←Multiset.count_pos,Multiset.count_sub,
           Multiset.count_replicate,if_neg (Ne.symm hx),Nat.sub_zero]
       rw [if_neg hm,ht,card_insert_of_notMem hnot,pow_succ,mul_comm]
open PowerSeries in
lemma Qhx (M n:ℕ) (hn:n≤ M) :
  coeff n (Qbc M)=coeff n QA:=by
 rw [QlF,QA,coeff_mk]
 congr 1
 simp only [Qdc,Qcd]
 congr 1
 rw [Finset.filter_eq_self]
 intro π _ p hp
 exact le_trans (Nat.Partition.le_of_mem_parts hp) hn
section
open PowerSeries
def QI (j:ℕ):PowerSeries ℤ:=∏ i∈ Finset.range j,(1+X^(i+1))
def QbO (j:ℕ):PowerSeries ℤ:=∏ i∈ Finset.range j,(1 - X^(i+1))
def Qcb (s m:ℕ):PowerSeries ℤ:=∏ i∈ Finset.range m,(1 - X^(s+1+i))
def Qcc (n:ℕ):PowerSeries ℤ:=1+∑ i∈ Finset.range n,C (2*(-1)^(i+1))*X^((i+1)^2)
def QcI (n i:ℕ):PowerSeries ℤ:=(-1)^(i+1)*X^((i+1)*(n+1))*Qcb (i+1) (n - (i+1))*QI i
def Qcp (n:ℕ):PowerSeries ℤ:=2*∑ i∈ Finset.range n,QcI n i
def Qcy (n s:ℕ):PowerSeries ℤ:=(-1)^s*X^((s+1)*(n+1))*Qcb s (n - s)*QI s
open Finset in
lemma Qoo (n i:ℕ) (hi:i < n) :
  QcI (n+1) i=(1+X^(n+1))*QcI n i - (Qcy n (i+1) - Qcy n i):=by
 obtain ⟨m,rfl⟩:∃ m,n=i+1+m:=⟨n - (i+1),by omega⟩
 have e1:i+1+m+1 - (i+1)=m+1:=by omega
 have e2:i+1+m - (i+1)=m:=by omega
 have e3:i+1+m - i=m+1:=by omega
 have ha:Qcb (i+1) (m+1)=Qcb (i+1) m*(1 - X^(i+1+m+1)):=by
  rw [Qcb,prod_range_succ]; congr 3; ring
 have hb:Qcb i (m+1)=Qcb (i+1) m*(1 - X^(i+1)):=by
  rw [Qcb,prod_range_succ',Qcb]; congr 1
  refine prod_congr rfl fun j _=>?_; congr 2; ring
 have hA:QI (i+1)=QI i*(1+X^(i+1)):=by rw [QI,prod_range_succ,QI]
 simp only [QcI,Qcy,e1,e2,e3,ha,hb,hA]
 ring
open Finset in
lemma Qle (n:ℕ):Qcc n*QI n=QbO n+Qcp n:=by
 induction n with
 | zero=>simp [Qcc,QI,QbO,Qcp]
 | succ n ih =>
   have hT:Qcc (n+1)=Qcc n+2*((-1)^(n+1)*X^((n+1)^2)):=by
    simp only [Qcc,sum_range_succ,map_mul,map_pow,map_neg,map_one,map_ofNat]; ring
   have hA:QI (n+1)=QI n*(1+X^(n+1)):=by rw [QI,prod_range_succ,QI]
   have hB:QbO (n+1)=QbO n*(1 - X^(n+1)):=by rw [QbO,prod_range_succ,QbO]
   have hR:Qcp (n+1)=(1+X^(n+1))*Qcp n - 2*(Qcy n n - Qcy n 0)+2*QcI (n+1) n:=by
    rw [Qcp,Qcp,sum_range_succ,sum_congr rfl fun i hi=>Qoo n i (mem_range.1 hi),
     sum_sub_distrib,←mul_sum,sum_range_sub (Qcy n)]
    ring
   have hb:Qcy n 0=X^(n+1)*QbO n:=by
    simp only [Qcy,Qcb,QbO,QI,prod_range_zero,Nat.sub_zero,zero_add]; ring
   have hc:Qcy n n=(-1)^n*X^((n+1)*(n+1))*QI n:=by
    simp [Qcy,Qcb]
   have ha:QcI (n+1) n=(-1)^(n+1)*X^((n+1)*(n+1+1))*QI n:=by
    simp [QcI,Qcb]
   rw [hT,hA,hB,hR,hb,hc,ha,←sub_eq_zero]
   have:Qcc n*QI n - QbO n - Qcp n=0:=by rw [ih]; ring
   linear_combination (1+X^(n+1))*this
lemma Qmh (n:ℕ):(X:PowerSeries ℤ)^(n+1)∣ Qcp n:=by
 refine dvd_mul_of_dvd_right (Finset.dvd_sum fun i _=>?_) _
 refine Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (pow_dvd_pow _ ?_) _) _) _
 nlinarith
open Finset in
lemma QkB (n m:ℕ) (hm:m≤ n):coeff m (Qcc n)=coeff m Qf:=by
 simp only [Qcc,map_add,coeff_one,map_sum,coeff_C_mul_X_pow,Qf,coeff_mk]
 by_cases h0:m=0
 · subst h0
   rw [sum_eq_zero fun i _=>if_neg (by positivity)]; simp
 · rw [if_neg h0,if_neg h0,zero_add]
   by_cases hs:(Nat.sqrt m)^2=m
   · rw [if_pos hs]
     have hr:1≤ Nat.sqrt m:=Nat.sqrt_pos.2 (Nat.pos_of_ne_zero h0)
     rw [sum_eq_single (Nat.sqrt m - 1)]
     · rw [Nat.sub_add_cancel hr,if_pos hs.symm]
       rcases Nat.even_or_odd (Nat.sqrt m) with he | ho
       · rw [if_pos he,he.neg_one_pow]; norm_num
       · rw [if_neg (Nat.not_even_iff_odd.2 ho),ho.neg_one_pow]; norm_num
     · intro i _ hi; rw [if_neg]; intro h; apply hi; rw [h,Nat.sqrt_eq']; simp
     · intro h; exfalso; apply h; rw [mem_range]; have:=Nat.sqrt_le_self m; omega
   · rw [if_neg hs]; refine sum_eq_zero fun i _=>if_neg ?_
     intro h; apply hs; rw [h,Nat.sqrt_eq']
lemma Ql5 (k:ℕ) (hk:0 < k):Qb8 k*(1 - X^k)=1+X^k:=by
 ext m
 simp only [mul_sub,mul_one,map_sub,map_add,coeff_one,coeff_X_pow,coeff_mul_X_pow',Qb8,coeff_mk]
 rcases Nat.lt_trichotomy m k with h | rfl | h
 · have:¬ k≤ m:=by omega
   by_cases h0:m=0
   · subst h0; simp [this,hk.ne',hk.ne]
   · have:¬ k∣ m:=fun hd=>by have:=Nat.le_of_dvd (by omega) hd; omega
     simp [*,show m≠ k by omega]
 · simp [hk.ne']
 · have hc:m≠ 0:=by omega
   have hb:m - k≠ 0:=by omega
   have ha:k∣ m - k↔ k∣ m:=by
    constructor
    · intro hd; have:=Nat.dvd_add hd (dvd_refl k); rwa [Nat.sub_add_cancel h.le] at this
    · intro hd; exact Nat.dvd_sub hd (dvd_refl k)
   simp only [hc,hb,ha,if_false,h.le,if_true,show m≠ k by omega]
   split_ifs <;> simp
open Finset in
lemma Qml (n:ℕ):Qbc n*QbO n=QI n:=by
 have e:∀ f:ℕ→ PowerSeries ℤ,∏ k∈ Icc 1 n,f k=∏ i∈ range n,f (i+1):=by
  intro f
  induction n with
  | zero=>simp
  | succ n ih=>rw [prod_Icc_succ_top (by omega),ih,prod_range_succ]
 rw [Qbc,e,QbO,QI,←prod_mul_distrib]
 exact prod_congr rfl fun i _=>Ql5 (i+1) (Nat.succ_pos i)
lemma Qn3 (n:ℕ) :
  coeff n (Qbc n*Qf)=if n=0 then 1 else 0:=by
 have ha:(X:PowerSeries ℤ)^(n+1)∣ Qf - Qcc n:=by
  rw [X_pow_dvd_iff]; intro m hm
  rw [map_sub,QkB n m (by omega),sub_self]
 have hb:IsUnit (QbO n):=by
  rw [isUnit_iff_constantCoeff]
  simp [QbO,map_prod]
 have key:(X:PowerSeries ℤ)^(n+1)∣ QbO n*(Qbc n*Qf - 1):=by
  have e:QbO n*(Qbc n*Qf - 1)=QI n*(Qf - Qcc n)+Qcp n:=by
   have:=Qle n
   have h2:=Qml n
   linear_combination Qf*h2+this
  rw [e]; exact dvd_add (dvd_mul_of_dvd_right ha _) (Qmh n)
 obtain ⟨u,hu⟩:=hb
 have:(X:PowerSeries ℤ)^(n+1)∣ Qbc n*Qf - 1:=by
  have:=dvd_mul_of_dvd_right key (↑u⁻¹:PowerSeries ℤ)
  rwa [←hu,←mul_assoc,Units.inv_mul,one_mul] at this
 have h:=(X_pow_dvd_iff.1 this) n (Nat.lt_succ_self n)
 rw [map_sub,sub_eq_zero] at h
 rw [h,coeff_one]
end
open PowerSeries in
theorem QdL:QA*Qf=1:=by
 ext n
 have hb:coeff n (QA*Qf) =
   coeff n (Qbc n*Qf):=by
  rw [coeff_mul,coeff_mul]
  refine Finset.sum_congr rfl fun kl ha=>?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at ha
  rw [Qhx n kl.1 (by omega)]
 rw [hb,Qn3,coeff_one]
lemma QcD (n:ℕ) (hn:2≤ n) :
  bernoulli n = -(∑ k∈ Finset.range n,(((n+1).choose k:ℚ)*bernoulli k)) / (n+1:ℚ):=by
 have h:=sum_bernoulli (n+1)
 simp only [Nat.add_eq_right,show n≠ 0 by omega,↓reduceIte,Finset.sum_range_succ,
  Nat.choose_succ_self_right,Nat.cast_add,Nat.cast_one] at h
 have ha:((n:ℚ)+1)≠ 0:=by positivity
 field_simp [ha]
 linarith
lemma QcR (k:ℕ) (hk:1≤ k):bernoulli (2*k+1)=0 :=
 bernoulli_eq_zero_of_odd ⟨k,rfl⟩ (by omega)
open Finset in
lemma Qfd :
  bernoulli 4 = -1 / 30∧ bernoulli 6=1 / 42∧ bernoulli 8 = -1 / 30 ∧
  bernoulli 18=43867 / 798∧ bernoulli 20 = -174611 / 330:=by
 have h0:bernoulli 0=1:=bernoulli_zero
 have h1:bernoulli 1 = -1 / 2:=bernoulli_one
 have h2:bernoulli 2=1 / 6:=by simp [one_div,bernoulli_two]
 have h3:bernoulli 3=0:=QcR 1 le_rfl
 have h4:bernoulli 4 = -1 / 30:=by
  rw [QcD 4 (by norm_num)]
  simp only [sum_range_succ,sum_range_zero,h0,h1,h2,h3]
  norm_num [Nat.choose]
 have h5:bernoulli 5=0:=QcR 2 (by norm_num)
 have h6:bernoulli 6=1 / 42:=by
  rw [QcD 6 (by norm_num)]
  simp only [sum_range_succ,sum_range_zero,h0,h1,h2,h3,h4,h5]
  norm_num [Nat.choose]
 have h7:bernoulli 7=0:=QcR 3 (by norm_num)
 have h8:bernoulli 8 = -1 / 30:=by
  rw [QcD 8 (by norm_num)]
  simp only [sum_range_succ,sum_range_zero,h0,h1,h2,h3,h4,h5,h6,h7]
  norm_num [Nat.choose]
 have h9:bernoulli 9=0:=QcR 4 (by norm_num)
 have ha:bernoulli 10=5 / 66:=by
  rw [QcD 10 (by norm_num)]
  simp only [sum_range_succ,sum_range_zero,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9]
  norm_num [Nat.choose]
 have hb:bernoulli 11=0:=QcR 5 (by norm_num)
 have hd:bernoulli 12 = -691 / 2730:=by
  rw [QcD 12 (by norm_num)]
  simp only [sum_range_succ,sum_range_zero,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,
   ha,hb]
  norm_num [Nat.choose]
 have hc:bernoulli 13=0:=QcR 6 (by norm_num)
 have hf:bernoulli 14=7 / 6:=by
  rw [QcD 14 (by norm_num)]
  simp only [sum_range_succ,sum_range_zero,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,
   ha,hb,hd,hc]
  norm_num [Nat.choose]
 have he:bernoulli 15=0:=QcR 7 (by norm_num)
 have hg:bernoulli 16 = -3617 / 510:=by
  rw [QcD 16 (by norm_num)]
  simp only [sum_range_succ,sum_range_zero,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,
   ha,hb,hd,hc,hf,he]
  norm_num [Nat.choose]
 have hi:bernoulli 17=0:=QcR 8 (by norm_num)
 have hh:bernoulli 18=43867 / 798:=by
  rw [QcD 18 (by norm_num)]
  simp only [sum_range_succ,sum_range_zero,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,
   ha,hb,hd,hc,hf,he,hg,hi]
  norm_num [Nat.choose]
 have hk:bernoulli 19=0:=QcR 9 (by norm_num)
 have hj:bernoulli 20 = -174611 / 330:=by
  rw [QcD 20 (by norm_num)]
  simp only [sum_range_succ,sum_range_zero,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,
   ha,hb,hd,hc,hf,he,hg,hi,hh,hk]
  norm_num [Nat.choose]
 exact ⟨h4,h6,h8,hh,hj⟩
def Qfy {k:ℤ} (f:ModularForm 𝒮ℒ k) :
    ModularForm (CongruenceSubgroup.Gamma0 4) k where
 toFun:=f
 slash_action_eq':=fun _ ⟨g,_,h⟩ =>
  h ▸ f.slash_action_eq' (Matrix.SpecialLinearGroup.mapGL ℝ g) ⟨g,rfl⟩
 holo':=f.holo'
 bdd_at_cusps':=fun hc=>f.bdd_at_cusps' ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mp hc)
open PowerSeries in
lemma Qlj (n:ℕ) :
  (qExpansion 1 (ModularForm.E₄:ℍ→ ℂ)).coeff n=((coeff n QZ:ℤ):ℂ):=by
 rw [EisensteinSeries.E_qExpansion_coeff (by norm_num) ⟨2,rfl⟩ n,Qfd.1]
 simp only [QZ,coeff_mk]
 split_ifs with hn
 · simp
 · rw [ArithmeticFunction.sigma_apply]
   push_cast; norm_num
open PowerSeries in
lemma Ql3 (n:ℕ) :
  (qExpansion 1 (ModularForm.E₆:ℍ→ ℂ)).coeff n=((coeff n QK:ℤ):ℂ):=by
 rw [EisensteinSeries.E_qExpansion_coeff (by norm_num) ⟨3,rfl⟩ n,Qfd.2.1]
 simp only [QK,coeff_mk]
 split_ifs with hn
 · simp
 · rw [ArithmeticFunction.sigma_apply]
   push_cast; norm_num
lemma QiY:Qu (Qfy ModularForm.E₄) QZ:=by
 have h1:(1:ℝ)∈ (CongruenceSubgroup.Gamma0 4:Subgroup (GL (Fin 2) ℝ)).strictPeriods:=by simp
 rw [Qeg]
 intro z
 refine (ModularForm.hasSum_qExpansion (f:=ModularForm.E₄) one_pos one_mem_strictPeriods_SL z).congr_fun
  fun n=>by rw [Qlj n,smul_eq_mul]
lemma QgW:Qu (Qfy ModularForm.E₆) QK:=by
 rw [Qeg]
 intro z
 refine (ModularForm.hasSum_qExpansion (f:=ModularForm.E₆) one_pos one_mem_strictPeriods_SL z).congr_fun
  fun n=>by rw [Ql3 n,smul_eq_mul]
open PowerSeries in
lemma Qd7 :
  (coeff 0 Qe=1∧ coeff 1 Qe=8∧ coeff 2 Qe=24 ∧
    coeff 3 Qe=32) ∧
  (coeff 0 Qd=1∧ coeff 1 Qd = -8∧ coeff 2 Qd=24 ∧
    coeff 3 Qd = -32):=by
 let t3c:ℕ→ ℤ:=fun k=>match k with | 0=>1 | 1=>2 | _=>0
 let t4c:ℕ→ ℤ:=fun k=>match k with | 0=>1 | 1 => -2 | _=>0
 have ha:∀ (f g:PowerSeries ℤ) (a b:ℕ→ ℤ),
   (∀ i≤ 3,coeff i f=a i)→ (∀ i≤ 3,coeff i g=b i) →
   ∀ k≤ 3,coeff k (f*g)=Qbe a b k:=by
  intro f g a b hf hg k hk
  rw [Qee,Qbe,Qfs]
  refine Finset.sum_congr rfl fun i hi=>?_
  have hl:i≤ k:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [hf i (by omega),hg (k - i) (by omega)]
 have he:∀ i≤ 3,coeff i Qg=t3c i:=fun i hi=>by
  interval_cases i <;> norm_num [Qg,t3c]
 have hh:∀ i≤ 3,coeff i Qf=t4c i:=fun i hi=>by
  interval_cases i <;> norm_num [Qf,t4c]
 have hd:∀ k≤ 3,coeff k (Qg^2)=Qbe t3c t3c k:=by
  rw [pow_two]; exact ha _ _ _ _ he he
 have hc:∀ k≤ 3,coeff k Qe=Qbe (Qbe t3c t3c) (Qbe t3c t3c) k:=by
  rw [Qe,show Qg^4=Qg^2*Qg^2 by ring]; exact ha _ _ _ _ hd hd
 have hj:∀ k≤ 3,coeff k (Qf^2)=Qbe t4c t4c k:=by
  rw [pow_two]; exact ha _ _ _ _ hh hh
 have hb:∀ k≤ 3,coeff k Qd=Qbe (Qbe t4c t4c) (Qbe t4c t4c) k:=by
  rw [Qd,show Qf^4=Qf^2*Qf^2 by ring]; exact ha _ _ _ _ hj hj
 refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩
 · rw [hc 0 (by omega)]; decide
 · rw [hc 1 (by omega)]; decide
 · rw [hc 2 (by omega)]; decide
 · rw [hc 3 (by omega)]; decide
 · rw [hb 0 (by omega)]; decide
 · rw [hb 1 (by omega)]; decide
 · rw [hb 2 (by omega)]; decide
 · rw [hb 3 (by omega)]; decide
open PowerSeries CongruenceSubgroup in
theorem Qf0:QZ=16*Qe^2 - 16*Qe*Qd+Qd^2:=by
 let X2:ModularForm (Gamma0 4) 4 :=
  ModularForm.mcast (by norm_num) (Qch.mul Qch)
 let XY:ModularForm (Gamma0 4) 4 :=
  ModularForm.mcast (by norm_num) (Qch.mul QcF)
 let Y2:ModularForm (Gamma0 4) 4 :=
  ModularForm.mcast (by norm_num) (QcF.mul QcF)
 let f:ModularForm (Gamma0 4) 4 :=
  Qfy ModularForm.E₄ - ((16:ℂ) • X2 - (16:ℂ) • XY+Y2)
 let fPS:PowerSeries ℤ:=QZ - (16*Qe^2 - 16*Qe*Qd+Qd^2)
 have hq:Qu f fPS:=by
  have hd:Qu X2 (Qe^2):=by
   rw [pow_two]
   exact (Qc1.mul Qc1).congr_fun fun _=>rfl
  have he:Qu XY (Qe*Qd) :=
   (Qc1.mul QdD).congr_fun fun _=>rfl
  have hf:Qu Y2 (Qd^2):=by
   rw [pow_two]
   exact (QdD.mul QdD).congr_fun fun _=>rfl
  refine ((QiY.sub (((hd.smul_int 16).sub (he.smul_int 16)).add hf)).congr_fun
   fun z=>by simp [f]).congr_ps ?_
  have hc:C (16:ℤ)=16:=by simp
  rw [hc]; ring
 have h0:∀ n,coeff n fPS=0:=by
  refine QbZ 4 ⟨2,rfl⟩ f fPS hq fun n hn=>?_
  have hX:=Qd7.1
  have hY:=Qd7.2
  let xc:ℕ→ ℤ:=fun k=>match k with | 0=>1 | 1=>8 | 2=>24 | _=>32
  let yc:ℕ→ ℤ:=fun k=>match k with | 0=>1 | 1 => -8 | 2=>24 | _ => -32
  have hx:∀ i≤ 2,coeff i Qe=xc i:=fun i hi=>by
   interval_cases i <;> simp [xc,hX]
  have hy:∀ i≤ 2,coeff i Qd=yc i:=fun i hi=>by
   interval_cases i <;> simp [yc,hY]
  have hm:∀ (a b:PowerSeries ℤ) (fa fb:ℕ→ ℤ) (k:ℕ),k≤ 2 →
    (∀ i≤ 2,coeff i a=fa i)→ (∀ i≤ 2,coeff i b=fb i) →
    coeff k (a*b)=Qbe fa fb k:=by
   intro a b fa fb k hk ha hb
   rw [Qee,Qbe,Qfs]
   refine Finset.sum_congr rfl fun i hi=>?_
   have hh:i≤ k:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
   rw [ha i (by omega),hb (k - i) (by omega)]
  have hc:(16:PowerSeries ℤ)=C 16:=rfl
  simp only [fPS,map_sub,map_add,hc,mul_assoc,coeff_C_mul,pow_two]
  rw [hm Qe Qe xc xc n (by omega) hx hx,hm Qe Qd xc yc n (by omega) hx hy,
   hm Qd Qd yc yc n (by omega) hy hy]
  have hg:n≤ 2:=by omega
  interval_cases n <;> simp only [QZ,coeff_mk] <;> decide
 ext n
 have:=h0 n
 rw [map_sub,sub_eq_zero] at this
 exact this
open PowerSeries CongruenceSubgroup in
theorem Qfo:QK = -64*Qe^3+96*Qe^2*Qd - 30*Qe*Qd^2 - Qd^3:=by
 let X3:ModularForm (Gamma0 4) 6 :=
  ModularForm.mcast (by norm_num) (Qch.pow 3)
 let X2Y:ModularForm (Gamma0 4) 6 :=
  ModularForm.mcast (by norm_num) ((Qch.pow 2).mul QcF)
 let XY2:ModularForm (Gamma0 4) 6 :=
  ModularForm.mcast (by norm_num) (Qch.mul (QcF.pow 2))
 let Y3:ModularForm (Gamma0 4) 6 :=
  ModularForm.mcast (by norm_num) (QcF.pow 3)
 let f:ModularForm (Gamma0 4) 6 :=
  Qfy ModularForm.E₆ - ((-64:ℂ) • X3+(96:ℂ) • X2Y - (30:ℂ) • XY2 - Y3)
 let fPS:PowerSeries ℤ :=
  QK - (-64*Qe^3+96*Qe^2*Qd - 30*Qe*Qd^2 - Qd^3)
 have hq:Qu f fPS:=by
  have hp:Qu X3 (Qe^3) :=
   (Qc1.pow 3).congr_fun fun z =>
     (congrFun (ModularForm.coe_pow _ _) z).symm
  have hu:Qu X2Y (Qe^2*Qd) :=
   ((Qc1.pow 2).mul QdD).congr_fun fun z =>
     congrArg (· * QcF z) (congrFun (ModularForm.coe_pow _ _) z).symm
  have ht:Qu XY2 (Qe*Qd^2) :=
   (Qc1.mul (QdD.pow 2)).congr_fun fun z =>
     congrArg (Qch z*·) (congrFun (ModularForm.coe_pow _ _) z).symm
  have hl:Qu Y3 (Qd^3) :=
   (QdD.pow 3).congr_fun fun z =>
     (congrFun (ModularForm.coe_pow _ _) z).symm
  refine ((QgW.sub
   ((((hp.smul_int (-64)).add (hu.smul_int 96)).sub (ht.smul_int 30)).sub hl)).congr_fun
   fun z=>by simp [f]).congr_ps ?_
  have hf:C (-64:ℤ) = -64:=by simp
  have hg:C (96:ℤ)=96:=by simp
  have he:C (30:ℤ)=30:=by simp
  rw [hf,hg,he]; ring
 have h0:∀ n,coeff n fPS=0:=by
  refine QbZ 6 ⟨3,rfl⟩ f fPS hq fun n hn=>?_
  have hX:=Qd7.1
  have hY:=Qd7.2
  let xc:ℕ→ ℤ:=fun k=>match k with | 0=>1 | 1=>8 | 2=>24 | _=>32
  let yc:ℕ→ ℤ:=fun k=>match k with | 0=>1 | 1 => -8 | 2=>24 | _ => -32
  have hx:∀ i≤ 3,coeff i Qe=xc i:=fun i hi=>by
   interval_cases i <;> simp [xc,hX]
  have hy:∀ i≤ 3,coeff i Qd=yc i:=fun i hi=>by
   interval_cases i <;> simp [yc,hY]
  have hm:∀ (a b:PowerSeries ℤ) (fa fb:ℕ→ ℤ),
    (∀ i≤ 3,coeff i a=fa i)→ (∀ i≤ 3,coeff i b=fb i) →
    ∀ k≤ 3,coeff k (a*b)=Qbe fa fb k:=by
   intro a b fa fb ha hb k hk
   rw [Qee,Qbe,Qfs]
   refine Finset.sum_congr rfl fun i hi=>?_
   have hv:i≤ k:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
   rw [ha i (by omega),hb (k - i) (by omega)]
  have hd:∀ k≤ 3,coeff k (Qe^2)=Qbe xc xc k:=by
   rw [pow_two]; exact hm _ _ _ _ hx hx
  have hh:∀ k≤ 3,coeff k (Qd^2)=Qbe yc yc k:=by
   rw [pow_two]; exact hm _ _ _ _ hy hy
  have hj:∀ k≤ 3,coeff k (Qe^3)=Qbe (Qbe xc xc) xc k:=by
   rw [pow_succ]; exact hm _ _ _ _ hd hx
  have hr:∀ k≤ 3,coeff k (Qe^2*Qd)=Qbe (Qbe xc xc) yc k :=
   hm _ _ _ _ hd hy
  have ho:∀ k≤ 3,coeff k (Qe*Qd^2)=Qbe xc (Qbe yc yc) k :=
   hm _ _ _ _ hx hh
  have hs:∀ k≤ 3,coeff k (Qd^3)=Qbe (Qbe yc yc) yc k:=by
   rw [pow_succ]; exact hm _ _ _ _ hh hy
  have hf:(-64:PowerSeries ℤ)=C (-64):=by simp
  have hg:(96:PowerSeries ℤ)=C 96:=rfl
  have he:(30:PowerSeries ℤ)=C 30:=rfl
  have hc:n≤ 3:=by omega
  simp only [fPS,map_sub,map_add,hf,hg,he,mul_assoc,coeff_C_mul]
  rw [hj n hc,hr n hc,ho n hc,hs n hc]
  interval_cases n <;> simp only [QK,coeff_mk] <;> decide
 ext n
 have:=h0 n
 rw [map_sub,sub_eq_zero] at this
 exact this
open PowerSeries in
theorem Qf5:∀ n:ℕ,((coeff n QK:ℤ):ZMod 7)=if n=0 then 1 else 0:=by
 intro n
 simp only [QK,coeff_mk]
 split_ifs with hn
 · simp
 · push_cast
   have ha:(-504:ZMod 7)=0:=by decide
   rw [ha,zero_mul]
lemma QoA {k:ℕ} (hk:k / 12≤ 1)
  (f g:ModularForm 𝒮ℒ (k:ℤ))
  (h0:(qExpansion 1 (f:ℍ→ ℂ)).coeff 0=(qExpansion 1 (g:ℍ→ ℂ)).coeff 0)
  (h1:k / 12=1→ (qExpansion 1 (f:ℍ→ ℂ)).coeff 1=(qExpansion 1 (g:ℍ→ ℂ)).coeff 1) :
  f=g:=by
 suffices hb:f - g=0 from sub_eq_zero.mp hb
 refine ModularForm.sturm_bound_levelOne_nat ?_
 have ha:(↑(k / 12+1):ℕ∞)≤ (qExpansion 1 ((f - g:ModularForm 𝒮ℒ _):ℍ→ ℂ)).order:=by
  refine PowerSeries.nat_le_order _ _ fun i hi=>?_
  rw [FunLike.coe_sub,ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,map_sub,
   sub_eq_zero]
  have hc:i=0∨ (i=1∧ k / 12=1):=by omega
  rcases hc with rfl | ⟨rfl,hd⟩
  · exact h0
  · exact h1 hd
 exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self _) ha
open PowerSeries in
theorem Qhm :
  ∀ n:ℕ,((coeff n (8*QZ^3*QK+12*QK^3):ℤ):ZMod 19) =
    if n=0 then 1 else 0:=by
 let E18:ModularForm 𝒮ℒ (18:ℕ):=ModularForm.E (by norm_num:3≤ 18)
 let A:ModularForm 𝒮ℒ (18:ℕ) :=
  ModularForm.mcast (by norm_num) ((ModularForm.E₄.pow 3).mul ModularForm.E₆)
 let B:ModularForm 𝒮ℒ (18:ℕ):=ModularForm.mcast (by norm_num) (ModularForm.E₆.pow 3)
 have hf:∀ n,(qExpansion 1 (A:ℍ→ ℂ)).coeff n=((coeff n (QZ^3*QK):ℤ):ℂ):=by
  intro n
  have hq:=((QiY.pow 3).mul QgW).congr_fun fun z =>
   congrArg (· * ModularForm.E₆ z) (congrFun (ModularForm.coe_pow _ _) z).symm
  exact (ModularFormClass.qExpansion_coeff_unique (f:=A) one_pos one_mem_strictPeriods_SL
   (Qeg.mp hq) n).symm
 have hg:∀ n,(qExpansion 1 (B:ℍ→ ℂ)).coeff n=((coeff n (QK^3):ℤ):ℂ):=by
  intro n
  have hq:=(QgW.pow 3).congr_fun fun z =>
   (congrFun (ModularForm.coe_pow _ _) z).symm
  exact (ModularFormClass.qExpansion_coeff_unique (f:=B) one_pos one_mem_strictPeriods_SL
   (Qeg.mp hq) n).symm
 have hr:(43867:ℂ) • E18=(38367:ℂ) • A+(5500:ℂ) • B:=by
  have hp:coeff 0 (QZ^3*QK)=1:=by
   have hb:coeff 0 QZ=1:=by simp [QZ]
   have ha:coeff 0 QK=1:=by simp [QK]
   rw [coeff_zero_eq_constantCoeff_apply]
   simp only [map_mul,map_pow,←coeff_zero_eq_constantCoeff_apply,hb,ha,one_pow,mul_one]
  have ht:coeff 0 (QK^3)=1:=by
   have ha:coeff 0 QK=1:=by simp [QK]
   rw [coeff_zero_eq_constantCoeff_apply]
   simp only [map_pow,←coeff_zero_eq_constantCoeff_apply,ha,one_pow]
  have hc:Finset.HasAntidiagonal.antidiagonal (1:ℕ)={(0,1),(1,0)}:=by decide
  have hb:coeff 0 QZ=1:=by simp [QZ]
  have hi:coeff 1 QZ=240:=by simp [QZ]
  have ha:coeff 0 QK=1:=by simp [QK]
  have he:coeff 1 QK = -504:=by simp [QK]
  have hj:coeff 1 (QZ^3*QK)=216:=by
   have hu:coeff 0 (QZ^2)=1:=by
    rw [coeff_zero_eq_constantCoeff_apply]
    simp only [map_pow,←coeff_zero_eq_constantCoeff_apply,hb,one_pow]
   have hv:coeff 1 (QZ^2)=480:=by
    rw [pow_two,coeff_mul,hc]; simp [hb,hi]
   have ho:coeff 0 (QZ^3)=1:=by
    rw [coeff_zero_eq_constantCoeff_apply]
    simp only [map_pow,←coeff_zero_eq_constantCoeff_apply,hb,one_pow]
   have hk:coeff 1 (QZ^3)=720:=by
    rw [pow_succ,coeff_mul,hc]; simp [hu,hv,hb,hi]
   rw [coeff_mul,hc]; simp [ho,hk,ha,he]
  have hw:coeff 1 (QK^3) = -1512:=by
   have hs:coeff 0 (QK^2)=1:=by
    rw [coeff_zero_eq_constantCoeff_apply]
    simp only [map_pow,←coeff_zero_eq_constantCoeff_apply,ha,one_pow]
   have hm:coeff 1 (QK^2) = -1008:=by
    rw [pow_two,coeff_mul,hc]; simp [ha,he]
   rw [pow_succ,coeff_mul,hc]; simp [hs,hm,ha,he]
  refine QoA (by norm_num) _ _ ?_ fun _=>?_
  · rw [FunLike.coe_smul,ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
     FunLike.coe_add,ModularForm.qExpansion_add one_pos one_mem_strictPeriods_SL,
     FunLike.coe_smul,FunLike.coe_smul,
     ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
     ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL]
    simp only [coeff_smul,map_add,smul_eq_mul,hf 0,hg 0,hp,ht]
    rw [EisensteinSeries.E_qExpansion_coeff_zero (by norm_num) ⟨9,rfl⟩]
    norm_num
  · rw [FunLike.coe_smul,ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
     FunLike.coe_add,ModularForm.qExpansion_add one_pos one_mem_strictPeriods_SL,
     FunLike.coe_smul,FunLike.coe_smul,
     ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
     ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL]
    simp only [coeff_smul,map_add,smul_eq_mul,hf 1,hg 1,hj,hw]
    rw [EisensteinSeries.E_qExpansion_coeff (by norm_num) ⟨9,rfl⟩ 1,Qfd.2.2.2.1]
    norm_num
 intro n
 have hd:=congrArg (fun f:ModularForm 𝒮ℒ (18:ℕ)=>(qExpansion 1 (f:ℍ→ ℂ)).coeff n) hr
 rw [FunLike.coe_smul,ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
  FunLike.coe_add,ModularForm.qExpansion_add one_pos one_mem_strictPeriods_SL,
  FunLike.coe_smul,FunLike.coe_smul,
  ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
  ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL] at hd
 simp only [coeff_smul,map_add,smul_eq_mul,hf n,hg n] at hd
 rw [EisensteinSeries.E_qExpansion_coeff (by norm_num) ⟨9,rfl⟩ n,Qfd.2.2.2.1] at hd
 have hZ:38367*coeff n (QZ^3*QK)+5500*coeff n (QK^3) =
   if n=0 then 43867 else -28728*∑ d∈ n.divisors,(d:ℤ)^17:=by
  apply Int.cast_injective (α:=ℂ)
  push_cast
  rw [←hd]
  split_ifs with hn
  · norm_num
  · rw [ArithmeticFunction.sigma_apply]; push_cast; norm_num; ring
 have hh:=congrArg (fun x:ℤ=>(14:ZMod 19)*(x:ZMod 19)) hZ
 have h8:(8:PowerSeries ℤ)=C 8:=rfl
 have hl:(12:PowerSeries ℤ)=C 12:=rfl
 simp only [map_add,mul_assoc,h8,hl,coeff_C_mul]
 push_cast at hh ⊢
 have c1:(14:ZMod 19)*(38367:ZMod 19)=8:=by decide
 have c2:(14:ZMod 19)*(5500:ZMod 19)=12:=by decide
 have c3:(14:ZMod 19)*(43867:ZMod 19)=1:=by decide
 have c4:(14:ZMod 19)*(-28728:ZMod 19)=0:=by decide
 rw [mul_add,←mul_assoc,←mul_assoc,c1,c2] at hh
 rw [hh]
 split_ifs with hn
 · exact c3
 · rw [←mul_assoc,c4,zero_mul]
end
section
open Complex Real Filter Topology Matrix Matrix.SpecialLinearGroup UpperHalfPlane
open scoped MatrixGroups ModularForm UpperHalfPlane BigOperators Manifold
def Ql (m:ℕ) {R:Type*} [CommSemiring R] (f:PowerSeries R):PowerSeries R :=
 PowerSeries.mk fun n=>PowerSeries.coeff (m*n) f
open PowerSeries in
def QbB (ℓ k:ℕ) (f:PowerSeries ℤ):PowerSeries ℤ :=
 PowerSeries.mk fun n =>
  coeff (ℓ^2*n) f +
   jacobiSym ((-1:ℤ)^k*(n:ℤ)) ℓ*(ℓ:ℤ)^(k - 1)*coeff n f +
   if ℓ^2∣ n then (ℓ:ℤ)^(2*k - 1)*coeff (n / ℓ^2) f else 0
open PowerSeries in
def Qcq:PowerSeries ℤ :=
 PowerSeries.mk fun n =>
  coeff (17*n) (Qf^16) +
   if 17∣ n then (17:ℤ)^7*coeff (n / 17) (Qf^16) else 0
open PowerSeries in
def Qb0:PowerSeries ℤ :=
 PowerSeries.mk fun n =>
  coeff (23*n) (Qf^22) +
   if 23∣ n then -((23:ℤ)^10)*coeff (n / 23) (Qf^22) else 0
def Qbh (k:ℕ) (c:Fin (k / 2+1)→ ℤ):PowerSeries ℤ :=
 ∑ j:Fin (k / 2+1),
   PowerSeries.C (c j)*Qg^(2*k+1 - 4*j.val)*Qf^(4*j.val)
def QH (fPS:PowerSeries ℤ) (z:ℍ) (n:ℕ):ℂ :=
 ((PowerSeries.coeff n fPS:ℤ):ℂ) *
   Complex.exp (2*Real.pi*Complex.I*(n:ℂ)*(z:ℂ))
def QM (f:ℍ→ ℂ) (fPS:PowerSeries ℤ):Prop :=
 ∀ z:ℍ,HasSum (QH fPS z) (f z)∧ Summable (fun n:ℕ=>‖QH fPS z n‖)
lemma QM.toHasIntQExp {f:ℍ→ ℂ} {fPS:PowerSeries ℤ}
  (h:QM f fPS):Qu f fPS :=
 fun z=>(h z).1
lemma Qkr (z:ℍ) (n:ℕ) :
  ‖Complex.exp (2*Real.pi*Complex.I*(n:ℂ)*(z:ℂ))‖ =
   Real.exp (-2*Real.pi*z.im)^n:=by
 rw [Complex.norm_exp]
 have ha:(2*Real.pi*Complex.I*(n:ℂ)*(z:ℂ)).re =
   (n:ℝ)*(-2*Real.pi*z.im):=by
  have h1:(2*Real.pi*Complex.I*(n:ℂ)*(z:ℂ)) =
    ((2*Real.pi*(n:ℝ):ℝ):ℂ)*(Complex.I*(z:ℂ)):=by push_cast; ring
  rw [h1,Complex.re_ofReal_mul,Complex.I_mul_re,UpperHalfPlane.coe_im]
  ring
 rw [ha,Real.exp_nat_mul]
lemma QM.zero:QM (fun _=>0) 0:=by
 intro z
 have hz:QH 0 z=fun _=>0:=by ext n; simp [QH]
 rw [hz]
 exact ⟨hasSum_zero,by simp⟩
lemma QM.one:QM (fun _=>1) 1:=by
 intro z
 have h1:QH 1 z=fun n=>if n=0 then 1 else 0:=funext fun n=>by
  by_cases hn:n=0
  · subst hn; simp [QH]
  · simp [QH,PowerSeries.coeff_one,hn]
 rw [h1]
 refine ⟨hasSum_ite_eq 0 (1:ℂ),(hasSum_ite_eq 0 (1:ℝ)).summable.congr fun n=>?_⟩
 by_cases hn:n=0 <;> simp [hn]
lemma QM.add {f g:ℍ→ ℂ} {fPS gPS:PowerSeries ℤ}
  (hf:QM f fPS) (hg:QM g gPS) :
  QM (fun z=>f z+g z) (fPS+gPS):=by
 intro z
 have ha:QH (fPS+gPS) z=fun n=>QH fPS z n+QH gPS z n :=
  funext fun n=>by simp [QH,add_mul]
 rw [ha]
 exact ⟨(hf z).1.add (hg z).1,
  ((hf z).2.add (hg z).2).of_nonneg_of_le (fun _=>norm_nonneg _) fun _=>norm_add_le _ _⟩
open PowerSeries in
lemma QM.smul_int (c:ℤ) {f:ℍ→ ℂ} {fPS:PowerSeries ℤ}
  (hf:QM f fPS) :
  QM (fun z=>(c:ℂ)*f z) (C c*fPS):=by
 intro z
 have ha:QH (C c*fPS) z=fun n=>(c:ℂ)*QH fPS z n :=
  funext fun n=>by rw [QH,QH,coeff_C_mul,Int.cast_mul,mul_assoc]
 rw [ha]
 exact ⟨(hf z).1.mul_left (c:ℂ),by simp_rw [norm_mul]; exact (hf z).2.mul_left ‖(c:ℂ)‖⟩
open Finset in
lemma QM.sum {ι:Type*} (s:Finset ι)
  {f:ι→ ℍ→ ℂ} {fPS:ι→ PowerSeries ℤ}
  (h:∀ i∈ s,QM (f i) (fPS i)) :
  QM (fun z=>∑ i∈ s,f i z) (∑ i∈ s,fPS i):=by
 classical
 induction s using Finset.induction_on with
 | empty=>simpa using QM.zero
 | insert a t ha ih =>
   simp only [sum_insert ha]
   exact (h a (mem_insert_self a t)).add
    (ih fun i hi=>h i (mem_insert_of_mem hi))
lemma QM.mul {f g:ℍ→ ℂ} {fPS gPS:PowerSeries ℤ}
  (hf:QM f fPS) (hg:QM g gPS) :
  QM (fun z=>f z*g z) (fPS*gPS):=by
 intro z
 have he:QH (fPS*gPS) z=fun n =>
   ∑ kl∈ Finset.HasAntidiagonal.antidiagonal n,QH fPS z kl.1*QH gPS z kl.2:=funext fun n=>by
  simp only [QH,PowerSeries.coeff_mul,Int.cast_sum,Int.cast_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl fun kl hd=>?_
  have hc:(kl.1:ℂ)+(kl.2:ℂ)=(n:ℂ):=by
   exact_mod_cast Finset.HasAntidiagonal.mem_antidiagonal.mp hd
  have hh:Complex.exp (2*Real.pi*Complex.I*(n:ℂ)*(z:ℂ)) =
    Complex.exp (2*Real.pi*Complex.I*(kl.1:ℂ)*(z:ℂ)) *
    Complex.exp (2*Real.pi*Complex.I*(kl.2:ℂ)*(z:ℂ)):=by
   rw [←Complex.exp_add,←hc]; congr 1; ring
  rw [hh]; ring
 have ha:Summable (fun n=>‖∑ kl∈ Finset.HasAntidiagonal.antidiagonal n,
   QH fPS z kl.1*QH gPS z kl.2‖) :=
  summable_norm_sum_mul_antidiagonal_of_summable_norm (hf z).2 (hg z).2
 have hb:=tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (hf z).2 (hg z).2
 rw [(hf z).1.tsum_eq,(hg z).1.tsum_eq] at hb
 rw [he]
 exact ⟨by dsimp only; rw [hb]; exact ha.of_norm.hasSum,ha⟩
lemma QM.pow {f:ℍ→ ℂ} {fPS:PowerSeries ℤ}
  (hf:QM f fPS):∀ n:ℕ,QM (fun z=>f z^n) (fPS^n)
 | 0=>by simpa [pow_zero] using QM.one
 | n+1=>by
   simpa [pow_succ] using (hf.pow n).mul hf
open PowerSeries in
lemma Qek:QM Qm Qg:=by
 intro z
 have hi:0 < (2*(z:ℂ)).im:=by
  have:(2*(z:ℂ)).im=2*z.im:=by simp
  linarith [z.im_pos]
 have hf:Summable (fun n:ℕ=>2*Real.exp (-2*Real.pi*z.im)^n) :=
  (summable_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos,z.im_pos]))).mul_left 2
 have he:Summable (fun n:ℕ=>‖QH Qg z n‖):=by
  refine hf.of_nonneg_of_le (fun _=>norm_nonneg _) fun n=>?_
  rw [QH,norm_mul,Qkr]
  have hc:‖((coeff n Qg:ℤ):ℂ)‖ ≤ 2:=by
   simp only [Qg,coeff_mk]
   split_ifs <;> norm_num
  exact mul_le_mul_of_nonneg_right hc (pow_nonneg (Real.exp_pos _).le n)
 refine ⟨?_,he⟩
 have hj:=hasSum_nat_jacobiTheta hi
 have hg:HasSum (fun m:ℕ =>
   (2:ℂ)*Complex.exp (2*Real.pi*Complex.I*(((m+1)^2:ℕ):ℂ)*(z:ℂ)))
   (Qm z - 1):=by
  have h2:=hj.mul_left (2:ℂ)
  rw [mul_div_cancel₀ _ (two_ne_zero' ℂ)] at h2
  refine h2.congr_fun fun m=>?_
  congr 2; push_cast; ring
 have hk:HasSum (fun n:ℕ=>if n=0 then (1:ℂ) else 0) 1:=hasSum_ite_eq 0 1
 have hd:HasSum (fun n:ℕ =>
   if n=0 then (0:ℂ) else QH Qg z n) (Qm z - 1):=by
  refine (Function.Injective.hasSum_iff (g:=fun m:ℕ=>(m+1)^2)
    (fun a b ho=>by nlinarith) ?_).mp ?_
  · intro n hn
    by_cases h0:n=0
    · simp [h0]
    · rw [if_neg h0,QH,Qg,coeff_mk,if_neg h0]
      split_ifs with ha
      · exfalso
        have hl:0 < Nat.sqrt n:=by
         by_contra hm
         have hh:Nat.sqrt n=0:=by omega
         rw [hh] at ha; norm_num at ha; exact h0 ha.symm
        exact hn ⟨Nat.sqrt n - 1,by
         have:Nat.sqrt n - 1+1=Nat.sqrt n:=by omega
         dsimp only; rw [this,ha]⟩
      · simp
  · refine hg.congr_fun fun m=>?_
    have hb:(m+1)^2≠ 0:=by positivity
    have ha:Nat.sqrt ((m+1)^2)=m+1:=Nat.sqrt_eq' (m+1)
    dsimp only [Function.comp_apply]
    rw [if_neg hb,QH,Qg,coeff_mk,if_neg hb,ha,if_pos rfl]
    push_cast; rfl
 have hsum:=hk.add hd
 rw [add_sub_cancel] at hsum
 refine hsum.congr_fun fun n=>?_
 by_cases hn:n=0
 · subst hn; rw [if_pos rfl,if_pos rfl,add_zero,QH,Qg,coeff_mk,if_pos rfl]; simp
 · simp [hn]
open PowerSeries in
lemma Qd3:QM Qn Qf:=by
 intro z
 have ho:0 < (2*(z:ℂ)+1).im:=by
  have:(2*(z:ℂ)+1).im=2*z.im:=by simp
  linarith [z.im_pos]
 have hj:Summable (fun n:ℕ=>2*Real.exp (-2*Real.pi*z.im)^n) :=
  (summable_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos,z.im_pos]))).mul_left 2
 have hi:Summable (fun n:ℕ=>‖QH Qf z n‖):=by
  refine hj.of_nonneg_of_le (fun _=>norm_nonneg _) fun n=>?_
  rw [QH,norm_mul,Qkr]
  have hc:‖((coeff n Qf:ℤ):ℂ)‖ ≤ 2:=by
   simp only [Qf,coeff_mk]
   split_ifs <;> norm_num
  exact mul_le_mul_of_nonneg_right hc (pow_nonneg (Real.exp_pos _).le n)
 refine ⟨?_,hi⟩
 have hp:=hasSum_nat_jacobiTheta ho
 have hk:HasSum (fun m:ℕ =>
   ((if Even (m+1) then (2:ℤ) else -2:ℤ):ℂ) *
     Complex.exp (2*Real.pi*Complex.I*(((m+1)^2:ℕ):ℂ)*(z:ℂ)))
   (Qn z - 1):=by
  have h2:=hp.mul_left (2:ℂ)
  rw [mul_div_cancel₀ _ (two_ne_zero' ℂ)] at h2
  refine h2.congr_fun fun m=>?_
  have hr:Complex.exp (Real.pi*Complex.I*((m:ℂ)+1)^2*(2*(z:ℂ)+1)) =
    Complex.exp (Real.pi*Complex.I*(((m+1)^2:ℕ):ℂ)) *
    Complex.exp (2*Real.pi*Complex.I*(((m+1)^2:ℕ):ℂ)*(z:ℂ)):=by
   rw [←Complex.exp_add]; congr 1; push_cast; ring
  rw [hr]
  have hq:Complex.exp (Real.pi*Complex.I*(((m+1)^2:ℕ):ℂ)) =
    ((-1:ℂ)^((m+1)^2)):=by
   rw [show Real.pi*Complex.I*(((m+1)^2:ℕ):ℂ) =
       (((m+1)^2:ℕ):ℂ)*(Real.pi*Complex.I) by ring,
    Complex.exp_nat_mul,Complex.exp_pi_mul_I]
  rw [hq]
  have hb:Even ((m+1)^2)↔ Even (m+1):=by
   simp [Nat.even_pow]
  by_cases he:Even (m+1)
  · have hl:Even ((m+1)^2):=hb.mpr he
    rw [hl.neg_one_pow,if_pos he]; push_cast; ring
  · have hh:Odd ((m+1)^2):=Nat.not_even_iff_odd.mp (mt hb.mp he)
    rw [hh.neg_one_pow,if_neg he]; push_cast; ring
 have hg:HasSum (fun n:ℕ=>if n=0 then (1:ℂ) else 0) 1:=hasSum_ite_eq 0 1
 have hf:HasSum (fun n:ℕ =>
   if n=0 then (0:ℂ) else QH Qf z n) (Qn z - 1):=by
  refine (Function.Injective.hasSum_iff (g:=fun m:ℕ=>(m+1)^2)
    (fun a b hu=>by nlinarith) ?_).mp ?_
  · intro n hn
    by_cases h0:n=0
    · simp [h0]
    · rw [if_neg h0,QH,Qf,coeff_mk,if_neg h0]
      by_cases ha:(Nat.sqrt n)^2=n
      · exfalso
        have hs:0 < Nat.sqrt n:=by
         by_contra ht
         have hm:Nat.sqrt n=0:=by omega
         rw [hm] at ha; norm_num at ha; exact h0 ha.symm
        exact hn ⟨Nat.sqrt n - 1,by
         have:Nat.sqrt n - 1+1=Nat.sqrt n:=by omega
         dsimp only; rw [this,ha]⟩
      · rw [if_neg ha]; simp
  · refine hk.congr_fun fun m=>?_
    have hd:(m+1)^2≠ 0:=by positivity
    have ha:Nat.sqrt ((m+1)^2)=m+1:=Nat.sqrt_eq' (m+1)
    dsimp only [Function.comp_apply]
    rw [if_neg hd,QH,Qf,coeff_mk,if_neg hd,ha,if_pos rfl]
 have hsum:=hg.add hf
 rw [add_sub_cancel] at hsum
 refine hsum.congr_fun fun n=>?_
 by_cases hn:n=0
 · subst hn; rw [if_pos rfl,if_pos rfl,add_zero,QH,Qf,coeff_mk,if_pos rfl]; simp
 · simp [hn]
def Qt:SL(2,ℤ):=ModularGroup.T
open CongruenceSubgroup in
lemma Qcl:Qt∈ Gamma0 4:=by
 rw [Gamma0_mem]
 simp [Qt,ModularGroup.T]
open CongruenceSubgroup in
lemma Qju:(-1:SL(2,ℤ))∈ Gamma0 4:=by
 rw [Gamma0_mem]
 simp
open CongruenceSubgroup in
lemma Qfa {γ:SL(2,ℤ)} (hγ:γ∈ Gamma0 4) :
  (4:ℤ)∣ γ 1 0 :=
 (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) 4).mp (Gamma0_mem.mp hγ)
lemma Qd8 (A B:SL(2,ℤ)) (i j:Fin 2) :
  (A*B) i j=A i 0*B 0 j+A i 1*B 1 j:=by
 simp [Matrix.mul_apply,Fin.sum_univ_two]
lemma QcG {γ:SL(2,ℤ)} (hγ:γ∈ CongruenceSubgroup.Gamma0 4) :
  γ 1 1 % 2=1:=by
 obtain ⟨k,hk⟩:=Qfa hγ
 have ha:γ 0 0*γ 1 1 - γ 0 1*γ 1 0=1:=by
  have:=γ.2; rw [Matrix.det_fin_two] at this; exact this
 rw [hk] at ha
 have h1:γ 0 0*γ 1 1=1+2*(2*γ 0 1*k):=by linarith
 have hc:(γ 0 0*γ 1 1) % 2=1:=by omega
 by_contra h
 have hb:γ 1 1 % 2=0:=by omega
 have:(γ 0 0*γ 1 1) % 2=0:=by rw [Int.mul_emod,hb]; norm_num
 omega
lemma Qkm (a m:ℤ) (hm:0 < m) :
  ∃ q:ℤ,2 * |a+q*m| ≤ m:=by
 let r:=a % m
 have ha:0≤ r:=Int.emod_nonneg a hm.ne'
 have hc:r < m:=Int.emod_lt_of_pos a hm
 have hb:a=m*(a / m)+r:=(Int.mul_ediv_add_emod a m).symm
 by_cases h2:2*r≤ m
 · refine ⟨-(a / m),?_⟩
   have heq:a + -(a / m)*m=r:=by linarith
   rw [heq,abs_of_nonneg ha]; exact h2
 · refine ⟨-(a / m) - 1,?_⟩
   have heq:a+(-(a / m) - 1)*m=r - m:=by linarith
   rw [heq,abs_of_neg (by linarith)]; linarith
lemma Qhi (r:ℤ) :
  (Qk^r:SL(2,ℤ))=⟨!![1,0; 4*r,1],by
    rw [Matrix.det_fin_two_of]; ring⟩:=by
 refine Int.induction_on r ?_ ?_ ?_
 · ext i j; fin_cases i <;> fin_cases j <;> simp
 · intro k ih
   rw [_root_.zpow_add,zpow_one]
   ext i j; rw [Qd8,ih]
   fin_cases i <;> fin_cases j <;> simp [Qk] <;> ring
 · intro k ih
   rw [sub_eq_add_neg,_root_.zpow_add,_root_.zpow_neg_one]
   let Vinv:SL(2,ℤ):=⟨!![1,0; -4,1],by decide⟩
   have ha:(Qk⁻¹:SL(2,ℤ))=Vinv:=by
    refine inv_eq_of_mul_eq_one_right ?_
    ext i j; rw [Qd8]
    fin_cases i <;> fin_cases j <;> simp [Qk,Vinv]
   ext i j; rw [Qd8,ih,ha]
   fin_cases i <;> fin_cases j <;> simp [Vinv] <;> ring
open CongruenceSubgroup in
lemma Qjd (P:SL(2,ℤ)→ Prop)
  (h1:P 1)
  (hneg:∀ γ∈ Gamma0 4,P γ→ P (-γ))
  (hT:∀ γ∈ Gamma0 4,P γ→ P (γ*Qt))
  (hTi:∀ γ∈ Gamma0 4,P γ→ P (γ*Qt⁻¹))
  (hV:∀ γ∈ Gamma0 4,P γ→ P (γ*Qk))
  (hVi:∀ γ∈ Gamma0 4,P γ→ P (γ*Qk⁻¹)) :
  ∀ γ∈ Gamma0 4,P γ:=by
 have hh:∀ (q:ℤ) (γ:SL(2,ℤ)),γ∈ Gamma0 4→ P γ →
   P (γ*Qt^q):=by
  intro q
  refine Int.induction_on q ?_ ?_ ?_
  · intro γ _ hγ; simpa using hγ
  · intro k ih γ hγ hp
    have hb:=ih γ hγ hp
    have hc:γ*Qt^(k:ℤ)∈ Gamma0 4 :=
     Subgroup.mul_mem _ hγ (Subgroup.zpow_mem _ Qcl _)
    rw [_root_.zpow_add,zpow_one,←mul_assoc]
    exact hT _ hc hb
  · intro k ih γ hγ hp
    have hb:=ih γ hγ hp
    have hc:γ*Qt^(-(k:ℤ))∈ Gamma0 4 :=
     Subgroup.mul_mem _ hγ (Subgroup.zpow_mem _ Qcl _)
    rw [sub_eq_add_neg,_root_.zpow_add,_root_.zpow_neg_one,←mul_assoc]
    exact hTi _ hc hb
 have hD:∀ (q:ℤ) (γ:SL(2,ℤ)),γ∈ Gamma0 4→ P γ →
   P (γ*Qk^q):=by
  intro q
  refine Int.induction_on q ?_ ?_ ?_
  · intro γ _ hγ; simpa using hγ
  · intro k ih γ hγ hp
    have hb:=ih γ hγ hp
    have hc:γ*Qk^(k:ℤ)∈ Gamma0 4 :=
     Subgroup.mul_mem _ hγ (Subgroup.zpow_mem _ QcK _)
    rw [_root_.zpow_add,zpow_one,←mul_assoc]
    exact hV _ hc hb
  · intro k ih γ hγ hp
    have hb:=ih γ hγ hp
    have hc:γ*Qk^(-(k:ℤ))∈ Gamma0 4 :=
     Subgroup.mul_mem _ hγ (Subgroup.zpow_mem _ QcK _)
    rw [sub_eq_add_neg,_root_.zpow_add,_root_.zpow_neg_one,←mul_assoc]
    exact hVi _ hc hb
 have hB:∀ n:ℕ,∀ γ∈ Gamma0 4,(γ 1 0).natAbs=n→ P γ:=by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro γ hγ hv
    have ht:(4:ℤ)∣ γ 1 0:=Qfa hγ
    have hj:γ 0 0*γ 1 1 - γ 0 1*γ 1 0=1:=by
     have:=γ.2; rw [Matrix.det_fin_two] at this; exact this
    by_cases hf:γ 1 0=0
    · have hx:γ 0 0*γ 1 1=1:=by rw [hf,mul_zero,sub_zero] at hj; exact hj
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hx with ⟨ha,hd⟩ | ⟨ha,hd⟩
      · have heq:γ=1*Qt^(γ 0 1):=by
         ext i j; fin_cases i <;> fin_cases j <;>
          simp [Qt,ModularGroup.coe_T_zpow,ha,hd,hf]
        rw [heq]; exact hh _ 1 (Subgroup.one_mem _) h1
      · have heq:γ = -(1*Qt^(-(γ 0 1))):=by
         ext i j; fin_cases i <;> fin_cases j <;>
          simp [Qt,ModularGroup.coe_T_zpow,ha,hd,hf]
        rw [heq]
        exact hneg _ (Subgroup.mul_mem _ (Subgroup.one_mem _) (Subgroup.zpow_mem _ Qcl _))
         (hh _ 1 (Subgroup.one_mem _) h1)
    · have hs:0 < |γ 1 0| := abs_pos.mpr hf
      obtain ⟨q0,hC⟩:=Qkm (γ 1 1) |γ 1 0| hs
      let q:ℤ:=if 0≤ γ 1 0 then q0 else -q0
      let γ1:SL(2,ℤ):=γ*Qt^q
      have hγ1_mem:γ1∈ Gamma0 4 :=
       Subgroup.mul_mem _ hγ (Subgroup.zpow_mem _ Qcl _)
      have hγ1_10:γ1 1 0=γ 1 0:=by
       simp [γ1,Qt,SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two,
        ModularGroup.coe_T_zpow]
      have hγ1_11:γ1 1 1=γ 1 1+q*γ 1 0:=by
       simp [γ1,Qt,SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two,
        ModularGroup.coe_T_zpow]; ring
      have hq:γ1 1 1=γ 1 1+q0 * |γ 1 0| := by
       rw [hγ1_11]
       by_cases hg:0≤ γ 1 0
       · simp [q,hg,abs_of_nonneg hg]
       · have hi:γ 1 0 < 0:=not_le.mp hg
         simp [q,hg,abs_of_neg hi]
      have hG:2 * |γ1 1 1| ≤ |γ 1 0| := by rw [hq]; exact hC
      have hF:γ1 1 1 % 2=1:=QcG hγ1_mem
      have ho:2 * |γ1 1 1| < |γ 1 0| := by
       obtain ⟨k,hk⟩:=ht
       have hn:4∣ |γ 1 0| := by
        rcases abs_cases (γ 1 0) with ⟨h,_⟩ | ⟨h,_⟩
        · rw [h]; exact ⟨k,hk⟩
        · rw [h]; exact ⟨-k,by linarith⟩
       obtain ⟨m,hm⟩:=hn
       have hH : |γ1 1 1| % 2=1:=by
        rcases abs_cases (γ1 1 1) with ⟨h,_⟩ | ⟨h,_⟩ <;> omega
       omega
      have hI:γ1 1 1≠ 0:=by omega
      have hy:0 < 4 * |γ1 1 1| := by positivity
      obtain ⟨r0,hE⟩:=Qkm (γ 1 0) (4 * |γ1 1 1|) hy
      let r:ℤ:=if 0≤ γ1 1 1 then r0 else -r0
      let γ2:SL(2,ℤ):=γ1*Qk^r
      have hγ2_mem:γ2∈ Gamma0 4 :=
       Subgroup.mul_mem _ hγ1_mem (Subgroup.zpow_mem _ QcK _)
      have hγ2_10:γ2 1 0=γ 1 0+4*r*γ1 1 1:=by
       change (γ1*Qk^r) 1 0=_
       rw [Qd8,Qhi]; simp [hγ1_10]; ring
      have hr:γ2 1 0=γ 1 0+r0*(4 * |γ1 1 1|):=by
       rw [hγ2_10]
       by_cases he:0≤ γ1 1 1
       · simp [r,he,abs_of_nonneg he]; ring
       · have hi:γ1 1 1 < 0:=not_le.mp he
         simp [r,he,abs_of_neg hi]; ring
      have hA:(γ2 1 0).natAbs < n:=by
       rw [←hv]
       have hb : |γ2 1 0| ≤ 2 * |γ1 1 1| := by rw [hr]; linarith
       have hu : |γ2 1 0| < |γ 1 0| := lt_of_le_of_lt hb ho
       have hcast:((γ2 1 0).natAbs:ℤ) < ((γ 1 0).natAbs:ℤ):=by
        simpa only [Int.natCast_natAbs] using hu
       exact_mod_cast hcast
      have hw:P γ2:=ih (γ2 1 0).natAbs hA γ2 hγ2_mem rfl
      have hz:P γ1:=by
       have heq:γ1=γ2*Qk^(-r):=by
        simp [γ2,mul_assoc,←_root_.zpow_add]
       rw [heq]; exact hD (-r) γ2 hγ2_mem hw
      have hl:γ=γ1*Qt^(-q):=by
       simp [γ1,mul_assoc,←_root_.zpow_add]
      rw [hl]; exact hh (-q) γ1 hγ1_mem hz
 exact fun γ hγ=>hB (γ 1 0).natAbs γ hγ rfl
def Qv (w:ℂ):ℂ:=w^((2:ℂ)⁻¹)
def QF (d:ℤ):ℂ:=if d % 4=1 then 1 else Complex.I
def Qx (d:ℤ):ℤ:=if d % 4=1 then 1 else -1
def Q2 (c d:ℤ):ℤ :=
 if c=0 then (if d=1∨ d = -1 then 1 else 0)
 else if 0 < d then jacobiSym c d.natAbs
 else (if c < 0 then -1 else 1)*jacobiSym c d.natAbs
def QE (γ:SL(2,ℤ)) (z:ℍ):ℂ :=
 (QF (γ 1 1))⁻¹*(Q2 (γ 1 0) (γ 1 1):ℂ) *
   Qv ((γ 1 0:ℂ)*(z:ℂ)+(γ 1 1:ℂ))
lemma Qnu (w:ℂ):Qv w^2=w:=by
 simp [Qv]
lemma Qk8 {w:ℂ} (hw:w≠ 0):Qv w≠ 0:=by
 rw [Qv,Complex.cpow_ne_zero_iff]; exact Or.inl hw
lemma QfR:Qv 1=1:=by simp [Qv]
lemma QfT:Qv (-1)=Complex.I:=by
 rw [Qv,Complex.cpow_def_of_ne_zero (by norm_num:(-1:ℂ)≠ 0),
  Complex.log_neg_one]
 have heq:(Real.pi:ℂ)*Complex.I*(2:ℂ)⁻¹=((Real.pi / 2:ℝ):ℂ)*Complex.I:=by
  push_cast; ring
 rw [heq,Complex.exp_mul_I]
 simp [Complex.cos_ofReal_re,Complex.sin_ofReal_re]
lemma Qos {r:ℝ} (hr:0≤ r):Qv (r:ℂ)=(Real.sqrt r:ℂ):=by
 rw [Qv,Real.sqrt_eq_rpow,Complex.ofReal_cpow hr]
 norm_num
lemma QlU {r:ℝ} (hr:0 < r) (w:ℂ) :
  Qv ((r:ℂ)*w)=(Real.sqrt r:ℂ)*Qv w:=by
 by_cases hw:w=0
 · subst hw; simp [Qv]
 · have ha:(r:ℂ)≠ 0:=Complex.ofReal_ne_zero.mpr hr.ne'
   rw [Qv,Qv,Complex.cpow_def_of_ne_zero (mul_ne_zero ha hw),
    Complex.cpow_def_of_ne_zero hw,
    (Complex.log_mul_eq_add_log_iff ha hw).mpr (by
      rw [Complex.arg_ofReal_of_nonneg hr.le,zero_add]
      exact ⟨Complex.neg_pi_lt_arg w,Complex.arg_le_pi w⟩),
    add_mul,Complex.exp_add,←Complex.cpow_def_of_ne_zero ha,
    ←Qv,Qos hr.le]
lemma Qf6 {a b:ℂ} (ha:a≠ 0) (hb:b≠ 0)
  (hlt : -Real.pi < a.arg+b.arg) (hle:a.arg+b.arg≤ Real.pi) :
  Qv (a*b)=Qv a*Qv b:=by
 rw [Qv,Qv,Qv,Complex.cpow_def_of_ne_zero (mul_ne_zero ha hb),
  Complex.cpow_def_of_ne_zero ha,Complex.cpow_def_of_ne_zero hb,
  (Complex.log_mul_eq_add_log_iff ha hb).mpr ⟨hlt,hle⟩,add_mul,Complex.exp_add]
lemma QiM {a b:ℂ} (ha:a≠ 0) (hb:b≠ 0)
  (hgt:Real.pi < a.arg+b.arg) :
  Qv (a*b) = -(Qv a*Qv b):=by
 have he:Complex.log (a*b)=Complex.log a+Complex.log b - 2*Real.pi*Complex.I:=by
  have hsum:a.arg+b.arg - 2*Real.pi∈ Set.Ioc (-Real.pi) Real.pi :=
   ⟨by linarith [Complex.arg_le_pi a,Complex.arg_le_pi b],
    by linarith [Complex.arg_le_pi a,Complex.arg_le_pi b]⟩
  have hf:Complex.exp (Complex.log a+Complex.log b - 2*Real.pi*Complex.I)=a*b:=by
   rw [sub_eq_add_neg,Complex.exp_add,Complex.exp_add,Complex.exp_log ha,Complex.exp_log hb,
    Complex.exp_neg,Complex.exp_two_pi_mul_I,inv_one,mul_one]
  have hc:(Complex.log a+Complex.log b - 2*Real.pi*Complex.I).im =
    a.arg+b.arg - 2*Real.pi:=by simp [Complex.log_im]
  rw [←hf,Complex.log_exp (by rw [hc]; exact hsum.1) (by rw [hc]; exact hsum.2)]
 rw [Qv,Qv,Qv,Complex.cpow_def_of_ne_zero (mul_ne_zero ha hb),
  Complex.cpow_def_of_ne_zero ha,Complex.cpow_def_of_ne_zero hb,he,
  sub_mul,add_mul,Complex.exp_sub,Complex.exp_add]
 have hd:Complex.exp (2*Real.pi*Complex.I*(2:ℂ)⁻¹) = -1:=by
  rw [show 2*Real.pi*Complex.I*(2:ℂ)⁻¹=Real.pi*Complex.I by ring,
   Complex.exp_pi_mul_I]
 rw [hd]; ring
lemma QmJ {a b:ℂ} (ha:a≠ 0) (hb:b≠ 0)
  (hle:a.arg+b.arg≤ -Real.pi) :
  Qv (a*b) = -(Qv a*Qv b):=by
 have he:Complex.log (a*b)=Complex.log a+Complex.log b+2*Real.pi*Complex.I:=by
  have hsum:a.arg+b.arg+2*Real.pi∈ Set.Ioc (-Real.pi) Real.pi :=
   ⟨by linarith [Complex.neg_pi_lt_arg a,Complex.neg_pi_lt_arg b],
    by linarith [Complex.neg_pi_lt_arg a,Complex.neg_pi_lt_arg b]⟩
  have hf:Complex.exp (Complex.log a+Complex.log b+2*Real.pi*Complex.I)=a*b:=by
   rw [Complex.exp_add,Complex.exp_add,Complex.exp_log ha,Complex.exp_log hb,
    Complex.exp_two_pi_mul_I,mul_one]
  have hc:(Complex.log a+Complex.log b+2*Real.pi*Complex.I).im =
    a.arg+b.arg+2*Real.pi:=by simp [Complex.log_im]
  rw [←hf,Complex.log_exp (by rw [hc]; exact hsum.1) (by rw [hc]; exact hsum.2)]
 rw [Qv,Qv,Qv,Complex.cpow_def_of_ne_zero (mul_ne_zero ha hb),
  Complex.cpow_def_of_ne_zero ha,Complex.cpow_def_of_ne_zero hb,he,
  add_mul,add_mul,Complex.exp_add,Complex.exp_add]
 have hd:Complex.exp (2*Real.pi*Complex.I*(2:ℂ)⁻¹) = -1:=by
  rw [show 2*Real.pi*Complex.I*(2:ℂ)⁻¹=Real.pi*Complex.I by ring,
   Complex.exp_pi_mul_I]
 rw [hd]; ring
lemma QkI {w:ℂ} (hw:0 < w.im) :
  Qv (-w) = -Complex.I*Qv w:=by
 have hb:w≠ 0:=fun h=>by subst h; simp at hw
 have hc:0 < w.arg:=by
  rcases lt_or_eq_of_le (Complex.arg_nonneg_iff.mpr hw.le) with h | h
  · exact h
  · exfalso; have:=(Complex.arg_eq_zero_iff.mp h.symm).2; linarith
 have ha:Real.pi < (-1:ℂ).arg+w.arg:=by rw [Complex.arg_neg_one]; linarith
 have h:=QiM (by norm_num:(-1:ℂ)≠ 0) hb ha
 rw [neg_one_mul,QfT] at h
 rw [h]; ring
lemma QkX {w:ℂ} (hw:w.im < 0) :
  Qv (-w)=Complex.I*Qv w:=by
 have hc:w≠ 0:=fun h=>by subst h; simp at hw
 have hd:w.arg < 0:=Complex.arg_neg_iff.mpr hw
 have hb : -Real.pi < (-1:ℂ).arg+w.arg:=by
  rw [Complex.arg_neg_one]; linarith [Complex.neg_pi_lt_arg w]
 have ha:(-1:ℂ).arg+w.arg≤ Real.pi:=by rw [Complex.arg_neg_one]; linarith
 have h:=Qf6 (by norm_num:(-1:ℂ)≠ 0) hc hb ha
 rw [neg_one_mul,QfT] at h
 exact h
lemma Qnc {a b:ℕ} (h:a % 2=b % 2) :
  (-1:ℤ)^a=(-1:ℤ)^b:=by
 by_cases ha:Even a
 · have hb:Even b:=by obtain ⟨k,rfl⟩:=ha; exact ⟨b / 2,by omega⟩
   rw [ha.neg_one_pow,hb.neg_one_pow]
 · have hc:Odd a:=Nat.not_even_iff_odd.mp ha
   have hd:Odd b:=Nat.odd_iff.mpr (by have:=Nat.odd_iff.mp hc; omega)
   rw [hc.neg_one_pow,hd.neg_one_pow]
lemma Qix :
  ∀ (n:ℕ),0 < n→ ∀ {b1 b2:ℕ},Odd b1→ Odd b2→ 4*n∣ b1+b2 →
    jacobiSym (n:ℤ) b2=jacobiSym (n:ℤ) b1:=by
 intro n
 induction n using Nat.strong_induction_on with
 | h n ih =>
   intro hn b1 b2 hc ha hf
   by_cases hg:Even n
   · obtain ⟨k,rfl⟩:=hg
     have hk:0 < k:=by omega
     have h8:8∣ b1+b2:=by obtain ⟨t,ht⟩:=hf; exact ⟨k*t,by linarith⟩
     have h2:jacobiSym 2 b2=jacobiSym 2 b1:=by
      rw [jacobiSym.at_two ha,jacobiSym.at_two hc,
       ZMod.χ₈_nat_mod_eight b2,ZMod.χ₈_nat_mod_eight b1]
      have ho:b1 % 2=1:=Nat.odd_iff.mp hc
      have hq:b2 % 2=1:=Nat.odd_iff.mp ha
      have hd:b1 % 8=1∨ b1 % 8=3∨ b1 % 8=5∨ b1 % 8=7:=by omega
      rcases hd with h | h | h | h
      · have hb:b2 % 8=7:=by omega
        rw [h,hb]; decide
      · have hb:b2 % 8=5:=by omega
        rw [h,hb]; decide
      · have hb:b2 % 8=3:=by omega
        rw [h,hb]; decide
      · have hb:b2 % 8=1:=by omega
        rw [h,hb]; decide
     have hj:4*k∣ b1+b2:=by obtain ⟨t,ht⟩:=hf; exact ⟨2*t,by linarith⟩
     have hh:=ih k (by omega) hk hc ha hj
     rw [show ((k+k:ℕ):ℤ)=2*(k:ℤ) by push_cast; ring,
      jacobiSym.mul_left,jacobiSym.mul_left,h2,hh]
   · have he:Odd n:=Nat.not_even_iff_odd.mp hg
     rw [jacobiSym.quadratic_reciprocity he ha,jacobiSym.quadratic_reciprocity he hc]
     have h4:4∣ b1+b2:=dvd_trans (dvd_mul_right 4 n) hf
     have hi:n∣ b1+b2:=dvd_trans (dvd_mul_left n 4) hf
     have hd:jacobiSym (b2:ℤ) n=jacobiSym (-(b1:ℤ)) n:=by
      apply jacobiSym.mod_left'
      obtain ⟨t,ht⟩:=hi
      have hsum:(b2:ℤ) = -(b1:ℤ)+(n:ℤ)*(t:ℤ):=by omega
      rw [hsum,Int.add_mul_emod_self_left]
     rw [hd,show -(b1:ℤ)=(-1:ℤ)*(b1:ℤ) by ring,jacobiSym.mul_left,
      jacobiSym.at_neg_one he,ZMod.χ₄_eq_neg_one_pow (Nat.odd_iff.mp he),
      ←mul_assoc,←pow_add]
     congr 1
     apply Qnc
     have hm:b1 % 2=1:=Nat.odd_iff.mp hc
     have hp:b2 % 2=1:=Nat.odd_iff.mp ha
     have hl:(b2 / 2+1) % 2=(b1 / 2) % 2:=by omega
     calc (n / 2*(b2 / 2)+n / 2) % 2
       = (n / 2*(b2 / 2+1)) % 2:=by ring_nf
      _=((n / 2) % 2*((b2 / 2+1) % 2)) % 2:=Nat.mul_mod _ _ _
      _=((n / 2) % 2*((b1 / 2) % 2)) % 2:=by rw [hl]
      _=(n / 2*(b1 / 2)) % 2:=(Nat.mul_mod _ _ _).symm
lemma Qeo (a:ℤ) {b1 b2:ℕ} (hb1:Odd b1) (hb2:Odd b2)
  (hdvd:4*a.natAbs∣ b1+b2) :
  jacobiSym a b2=(if a < 0 then -1 else 1)*jacobiSym a b1:=by
 by_cases hb:a=0
 · subst hb; simp at hdvd
   have:=Nat.odd_iff.mp hb1; omega
 · by_cases he:0 < a
   · have ha:a=(a.natAbs:ℤ):=by omega
     rw [if_neg (by omega),one_mul,ha]
     exact Qix a.natAbs (by omega) hb1 hb2 hdvd
   · have hd:a < 0:=by omega
     have ha:a=(-1:ℤ)*(a.natAbs:ℤ):=by omega
     rw [if_pos hd,ha,jacobiSym.mul_left,jacobiSym.mul_left,
      Qix a.natAbs (by omega) hb1 hb2 hdvd,
      jacobiSym.at_neg_one hb2,jacobiSym.at_neg_one hb1]
     have h4:4∣ b1+b2:=dvd_trans (dvd_mul_right 4 a.natAbs) hdvd
     have hc:ZMod.χ₄ (b2:ZMod 4) = -ZMod.χ₄ (b1:ZMod 4):=by
      have h1:b1 % 4=1∨ b1 % 4=3:=by have:=Nat.odd_iff.mp hb1; omega
      rcases h1 with h1 | h1
      · have h2:b2 % 4=3:=by omega
        rw [ZMod.χ₄_nat_one_mod_four h1,ZMod.χ₄_nat_three_mod_four h2]
      · have h2:b2 % 4=1:=by omega
        rw [ZMod.χ₄_nat_three_mod_four h1,ZMod.χ₄_nat_one_mod_four h2]; norm_num
     rw [hc]; ring
lemma QmG {c d:ℤ} (hc0:c≠ 0) (hd_odd:d % 2=1) :
  Q2 (-c) (-d)=(if 0 < c then -1 else 1)*Qx d*Q2 c d:=by
 have hi : -c≠ 0:=neg_ne_zero.mpr hc0
 have hl:d≠ 0:=by omega
 have hg:Odd d.natAbs:=Nat.odd_iff.mpr (by omega)
 have hj:jacobiSym (-c) d.natAbs =
   (if d.natAbs % 4=1 then 1 else -1)*jacobiSym c d.natAbs:=by
  rw [show -c=(-1:ℤ)*c by ring,jacobiSym.mul_left,jacobiSym.at_neg_one hg]
  congr 1
  have hm:d.natAbs % 4=1∨ d.natAbs % 4=3:=by have:=Nat.odd_iff.mp hg; omega
  rcases hm with hm | hm
  · rw [ZMod.χ₄_nat_one_mod_four hm,if_pos hm]
  · rw [ZMod.χ₄_nat_three_mod_four hm,if_neg (by omega)]
 simp only [Q2,Qx,hi,hc0,↓reduceIte,Int.natAbs_neg,hj]
 by_cases hh:0 < d
 · have he:¬ (0 < -d):=by omega
   have hf:d.natAbs % 4=1↔ d % 4=1:=by omega
   simp only [hh,he,↓reduceIte,hf]
   by_cases ha:0 < c
   · have hd : -c < 0:=by omega
     simp only [ha,hd,↓reduceIte]
     split_ifs <;> ring
   · have hd:¬ (-c < 0):=by omega
     simp only [ha,hd,↓reduceIte]
     split_ifs <;> ring
 · have hk:d < 0:=by omega
   have he:0 < -d:=by omega
   have hf:d.natAbs % 4=1↔ d % 4≠ 1:=by omega
   simp only [hh,he,↓reduceIte,hf]
   by_cases ha:0 < c <;> by_cases hc:d % 4=1
   · have hb:¬ (c < 0):=by omega
     simp [ha,hb,hc]
   · have hb:¬ (c < 0):=by omega
     simp [ha,hb,hc]
   · have hb:c < 0:=by omega
     simp [ha,hb,hc]
   · have hb:c < 0:=by omega
     simp [ha,hb,hc]
lemma Qma (γ:SL(2,ℤ)) (hγ:γ∈ CongruenceSubgroup.Gamma0 4) (z:ℍ) :
  QE (-γ) z=QE γ z:=by
 have hi:γ 1 1 % 2=1:=QcG hγ
 have hg:γ 0 0*γ 1 1 - γ 0 1*γ 1 0=1:=by
  have:=γ.2; rw [Matrix.det_fin_two] at this; exact this
 simp only [QE,SpecialLinearGroup.coe_neg,Matrix.neg_apply,Int.cast_neg]
 rw [show -(γ 1 0:ℂ)*(z:ℂ) + -(γ 1 1:ℂ) = -((γ 1 0:ℂ)*(z:ℂ)+(γ 1 1:ℂ)) by ring]
 have hd:(QF (-(γ 1 1)))⁻¹=if γ 1 1 % 4=1 then -Complex.I else 1:=by
  simp only [QF]
  by_cases h1:γ 1 1 % 4=1
  · have he : -(γ 1 1) % 4≠ 1:=by omega
    simp [h1,he]
  · have he : -(γ 1 1) % 4=1:=by omega
    simp [h1,he]
 have hh:(QF (γ 1 1))⁻¹=if γ 1 1 % 4=1 then 1 else -Complex.I:=by
  simp only [QF]; split_ifs <;> simp
 rw [hd,hh]
 by_cases hc:γ 1 0=0
 · have hb:γ 1 1=1∨ γ 1 1 = -1:=by
    have:γ 0 0*γ 1 1=1:=by rw [hc,mul_zero,sub_zero] at hg; exact hg
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp this with ⟨_,h⟩ | ⟨_,h⟩
    · exact Or.inl h
    · exact Or.inr h
   rcases hb with hb | hb
   · simp [hc,hb,Q2,QfR,QfT,Complex.I_sq]
   · simp [hc,hb,Q2,QfR,QfT,Complex.I_sq]
 · rw [QmG hc hi]
   by_cases ha:0 < γ 1 0
   · have hf:0 < ((γ 1 0:ℂ)*(z:ℂ)+(γ 1 1:ℂ)).im:=by
      simp [Complex.mul_im]; exact mul_pos (Int.cast_pos.mpr ha) z.im_pos
     rw [QkI hf]
     by_cases h1:γ 1 1 % 4=1
     · simp only [ha,h1,Qx,↓reduceIte,Int.cast_mul,Int.cast_neg,Int.cast_one]
       ring_nf; simp [Complex.I_sq]
     · simp only [ha,h1,Qx,↓reduceIte,Int.cast_mul,Int.cast_neg,Int.cast_one]
       ring
   · have hj:γ 1 0 < 0:=by omega
     have hf:((γ 1 0:ℂ)*(z:ℂ)+(γ 1 1:ℂ)).im < 0:=by
      simp [Complex.mul_im]; exact mul_neg_of_neg_of_pos (Int.cast_lt_zero.mpr hj) z.im_pos
     rw [QkX hf]
     by_cases h1:γ 1 1 % 4=1
     · simp only [ha,h1,Qx,↓reduceIte,Int.cast_mul,Int.cast_one]
       ring_nf; simp [Complex.I_sq]
     · simp only [ha,h1,Qx,↓reduceIte,Int.cast_mul,Int.cast_neg,Int.cast_one]
       ring
lemma Qn5 {c d n:ℤ} (h4c:4∣ c) (hd_odd:d % 2=1) :
  Q2 c (d+n*c)=Q2 c d:=by
 by_cases hg:c=0
 · subst hg; simp
 · obtain ⟨c0,rfl⟩:=h4c
   have hj:c0≠ 0:=by omega
   have hc:Odd d.natAbs:=Nat.odd_iff.mpr (by omega)
   have hk:(d+n*(4*c0)) % 2=1:=by
    have h:(n*(4*c0)) % 2=0:=by
     have:n*(4*c0)=2*(2*n*c0):=by ring
     rw [this]; exact Int.mul_emod_right 2 _
    omega
   have he:Odd (d+n*(4*c0)).natAbs:=Nat.odd_iff.mpr (by omega)
   have hi:∀ b:ℕ,Odd b→ jacobiSym (4*c0) b=jacobiSym c0 b:=fun b hb=>by
    rw [show (4*c0:ℤ)=4*c0 from rfl,jacobiSym.mul_left,jacobiSym.at_four hb,one_mul]
   simp only [Q2,hg,↓reduceIte,hi _ hc,hi _ he]
   by_cases hf:0 < d <;> by_cases hd:0 < d+n*(4*c0)
   · simp only [hf,hd,↓reduceIte]
     rw [jacobiSym.mod_right c0 he,jacobiSym.mod_right c0 hc]
     congr 1
     have h1:((d+n*(4*c0)).natAbs:ℤ)=d+n*(4*c0):=by omega
     have h2:(d.natAbs:ℤ)=d:=by omega
     have h3:(4*c0.natAbs:ℤ)∣ ((d+n*(4*c0)).natAbs:ℤ) - (d.natAbs:ℤ):=by
      rw [h1,h2]
      rcases abs_cases c0 with ⟨_,_⟩ | ⟨_,_⟩
      · refine ⟨n,?_⟩; have:(c0.natAbs:ℤ)=c0:=by omega
        rw [this]; ring
      · refine ⟨-n,?_⟩; have:(c0.natAbs:ℤ) = -c0:=by omega
        rw [this]; ring
     have:=Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h3)
     exact_mod_cast this
   · simp only [hf,hd,↓reduceIte]
     have hh:4*c0.natAbs∣ d.natAbs+(d+n*(4*c0)).natAbs:=by
      have h1:(d.natAbs:ℤ)=d:=by omega
      have h2:((d+n*(4*c0)).natAbs:ℤ) = -(d+n*(4*c0)):=by omega
      have h3:(4*c0.natAbs:ℤ)∣ (d.natAbs:ℤ)+((d+n*(4*c0)).natAbs:ℤ):=by
       rw [h1,h2]
       rcases abs_cases c0 with ⟨_,_⟩ | ⟨_,_⟩
       · refine ⟨-n,?_⟩; have:(c0.natAbs:ℤ)=c0:=by omega
         rw [this]; ring
       · refine ⟨n,?_⟩; have:(c0.natAbs:ℤ) = -c0:=by omega
         rw [this]; ring
      exact_mod_cast h3
     rw [Qeo c0 hc he hh]
     by_cases ha:c0 < 0
     · simp [ha,show 4*c0 < 0 by omega]
     · simp [ha,show ¬ (4*c0 < 0) by omega]
   · simp only [hf,hd,↓reduceIte]
     have hh:4*c0.natAbs∣ (d+n*(4*c0)).natAbs+d.natAbs:=by
      have h1:(d.natAbs:ℤ) = -d:=by omega
      have h2:((d+n*(4*c0)).natAbs:ℤ)=d+n*(4*c0):=by omega
      have h3:(4*c0.natAbs:ℤ)∣ ((d+n*(4*c0)).natAbs:ℤ)+(d.natAbs:ℤ):=by
       rw [h1,h2]
       rcases abs_cases c0 with ⟨_,_⟩ | ⟨_,_⟩
       · refine ⟨n,?_⟩; have:(c0.natAbs:ℤ)=c0:=by omega
         rw [this]; ring
       · refine ⟨-n,?_⟩; have:(c0.natAbs:ℤ) = -c0:=by omega
         rw [this]; ring
      exact_mod_cast h3
     rw [Qeo c0 he hc hh]
     by_cases ha:c0 < 0
     · simp [ha,show 4*c0 < 0 by omega]
     · simp [ha,show ¬ (4*c0 < 0) by omega]
   · simp only [hf,hd,↓reduceIte]
     congr 1
     rw [jacobiSym.mod_right c0 he,jacobiSym.mod_right c0 hc]
     congr 1
     have h1:((d+n*(4*c0)).natAbs:ℤ) = -(d+n*(4*c0)):=by omega
     have h2:(d.natAbs:ℤ) = -d:=by omega
     have h3:(4*c0.natAbs:ℤ)∣ ((d+n*(4*c0)).natAbs:ℤ) - (d.natAbs:ℤ):=by
      rw [h1,h2]
      rcases abs_cases c0 with ⟨_,_⟩ | ⟨_,_⟩
      · refine ⟨-n,?_⟩; have:(c0.natAbs:ℤ)=c0:=by omega
        rw [this]; ring
      · refine ⟨n,?_⟩; have:(c0.natAbs:ℤ) = -c0:=by omega
        rw [this]; ring
     have:=Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h3)
     exact_mod_cast this
lemma QiX (γ:SL(2,ℤ)) (hγ:γ∈ CongruenceSubgroup.Gamma0 4)
  (n:ℤ) (z:ℍ) :
  QE (γ*Qt^n) z=QE γ ((Qt^n) • z):=by
 have ha:(4:ℤ)∣ γ 1 0:=Qfa hγ
 have hd:γ 1 1 % 2=1:=QcG hγ
 have hb:(γ*Qt^n) 1 0=γ 1 0:=by
  simp [Qt,SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two,
   ModularGroup.coe_T_zpow]
 have hc:(γ*Qt^n) 1 1=γ 1 1+n*γ 1 0:=by
  simp [Qt,SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two,
   ModularGroup.coe_T_zpow]; ring
 have hz:(((Qt^n) • z:ℍ):ℂ)=(n:ℂ)+(z:ℂ):=by
  change (((ModularGroup.T^n) • z:ℍ):ℂ)=(n:ℂ)+(z:ℂ)
  rw [UpperHalfPlane.modular_T_zpow_smul,UpperHalfPlane.coe_vadd]
  norm_cast
 have he:QF (γ 1 1+n*γ 1 0)=QF (γ 1 1):=by
  obtain ⟨k,hk⟩:=ha
  simp only [QF,hk]
  have h4:(4:ℤ)∣ n*(4*k):=⟨n*k,by ring⟩
  have hm:(γ 1 1+n*(4*k)) % 4=γ 1 1 % 4:=by
   obtain ⟨t,ht⟩:=h4; rw [ht]; omega
  rw [hm]
 simp only [QE,hb,hc,hz,he,Qn5 ha hd]
 congr 2; push_cast; ring
lemma Qf7 (γ:SL(2,ℤ)) (z:ℍ) :
  (γ 1 0:ℂ)*(z:ℂ)+(γ 1 1:ℂ)≠ 0:=by
 have h:=UpperHalfPlane.denom_ne_zero (γ:GL (Fin 2) ℝ) z
 simpa [UpperHalfPlane.denom] using h
lemma Qi7 (γ:SL(2,ℤ)) (hγ:γ∈ CongruenceSubgroup.Gamma0 4)
  (s:ℤ) (hs:s=1∨ s = -1) (z:ℍ) :
  QE (γ*Qk^s) z =
   QE γ ((Qk^s) • z)*Qv ((4*s:ℂ)*(z:ℂ)+1):=by
 have hA:=Qhi s
 have hT:(γ*Qk^s) 1 0=γ 1 0+4*s*γ 1 1:=by
  rw [Qd8,hA]; simp; ring
 have hX:(γ*Qk^s) 1 1=γ 1 1:=by
  rw [Qd8,hA]; simp
 have hl:γ 0 0*γ 1 1 - γ 0 1*γ 1 0=1:=by
  have:=γ.2; rw [Matrix.det_fin_two] at this; exact this
 have h9:γ 1 1 % 2=1:=QcG hγ
 have h6:(((Qk^s) • z:ℍ):ℂ)=(z:ℂ) / ((4*s:ℂ)*(z:ℂ)+1):=by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp [hA]
 set v:ℂ:=(4*s:ℂ)*(z:ℂ)+1
 set a:ℂ:=(γ 1 0:ℂ)*(((Qk^s) • z:ℍ):ℂ)+(γ 1 1:ℂ)
 set u:ℂ:=((γ 1 0+4*s*γ 1 1:ℤ):ℂ)*(z:ℂ)+(γ 1 1:ℂ)
 have hg:v≠ 0:=by
  intro hv
  have hc:v.im=4*(s:ℝ)*z.im:=by simp [v,Complex.mul_im]
  rw [hv,Complex.zero_im] at hc
  have hU:(s:ℝ)≠ 0:=by rcases hs with rfl | rfl <;> norm_num
  rcases mul_eq_zero.mp hc.symm with h4 | hz
  · exact hU (by linarith)
  · linarith [z.im_pos]
 have hh:a≠ 0:=Qf7 γ ((Qk^s) • z)
 have hp:a*v=u:=by
  have h5:((z:ℂ) / v)*v=(z:ℂ):=div_mul_cancel₀ _ hg
  calc a*v=(γ 1 0:ℂ)*(((z:ℂ) / v)*v)+(γ 1 1:ℂ)*v:=by
        simp only [a,h6]; ring
   _=(γ 1 0:ℂ)*(z:ℂ)+(γ 1 1:ℂ)*((4*s:ℂ)*(z:ℂ)+1):=by rw [h5]
   _=u:=by simp only [u]; push_cast; ring
 have hI:a.im=(γ 1 0:ℝ)*((Qk^s) • z).im:=by simp [a,Complex.mul_im]
 have hm:v.im=4*(s:ℝ)*z.im:=by simp [v,Complex.mul_im]
 have hr:u.im=((γ 1 0+4*s*γ 1 1:ℤ):ℝ)*z.im:=by simp [u,Complex.mul_im]
 have hN:(0 < γ 1 0∨ (γ 1 0=0∧ γ 1 1 < 0))↔ 0 < a.arg:=by
  constructor
  · rintro (hJ | ⟨hu,hf⟩)
    · have:0 < a.im:=by rw [hI]; exact mul_pos (Int.cast_pos.mpr hJ) ((Qk^s) • z).im_pos
      rcases lt_or_eq_of_le (Complex.arg_nonneg_iff.mpr this.le) with h | h
      · exact h
      · exfalso; linarith [(Complex.arg_eq_zero_iff.mp h.symm).2]
    · have hF:a=((γ 1 1:ℝ):ℂ):=by simp [a,hu]
      rw [hF,Complex.arg_ofReal_of_neg (Int.cast_lt_zero.mpr hf)]
      exact Real.pi_pos
  · intro hL
    by_cases hJ:0 < γ 1 0
    · exact Or.inl hJ
    · by_cases hu:γ 1 0=0
      · right; refine ⟨hu,?_⟩
        have hF:a=((γ 1 1:ℝ):ℂ):=by simp [a,hu]
        by_contra hac
        have hE:(0:ℝ)≤ (γ 1 1:ℝ):=Int.cast_nonneg_iff.mpr (by omega)
        rw [hF,Complex.arg_ofReal_of_nonneg hE] at hL
        exact lt_irrefl 0 hL
      · exfalso
        have:a.im < 0:=by
         rw [hI]; exact mul_neg_of_neg_of_pos (Int.cast_lt_zero.mpr (by omega))
          ((Qk^s) • z).im_pos
        linarith [Complex.arg_neg_iff.mpr this]
 have hM:γ 1 0 < 0↔ a.arg < 0:=by
  rw [Complex.arg_neg_iff,hI]
  constructor
  · intro h; exact mul_neg_of_neg_of_pos (Int.cast_lt_zero.mpr h) ((Qk^s) • z).im_pos
  · intro h
    have:=(mul_neg_iff.mp h).resolve_left (fun ⟨_,hz⟩=>by linarith [((Qk^s) • z).im_pos])
    exact Int.cast_lt_zero.mp this.1
 have h3:Q2 (γ 1 0+4*s*γ 1 1) (γ 1 1) =
   (if γ 1 1 < 0∧ ((0≤ γ 1 0∧ γ 1 0+4*s*γ 1 1 < 0) ∨
     (γ 1 0 < 0∧ 0≤ γ 1 0+4*s*γ 1 1)) then -1 else 1) *
   Q2 (γ 1 0) (γ 1 1):=by
  set c1:=γ 1 0
  set c2:=γ 1 0+4*s*γ 1 1
  have hQ:jacobiSym c2 (γ 1 1).natAbs=jacobiSym c1 (γ 1 1).natAbs:=by
   apply jacobiSym.mod_left'
   have hV:((γ 1 1).natAbs:ℤ)∣ c2 - c1:=by
    rcases abs_cases (γ 1 1) with ⟨_,_⟩ | ⟨_,_⟩
    · refine ⟨4*s,?_⟩; have:((γ 1 1).natAbs:ℤ)=γ 1 1:=by omega
      rw [this]; simp [c1,c2]; ring
    · refine ⟨-(4*s),?_⟩; have:((γ 1 1).natAbs:ℤ) = -(γ 1 1):=by omega
      rw [this]; simp [c1,c2]; ring
   exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hV)
  by_cases hf:γ 1 1 < 0
  · by_cases hd:c1=0
    · have hn:γ 1 1 = -1:=by
       have:γ 0 0*γ 1 1=1:=by rw [hd,mul_zero,sub_zero] at hl; exact hl
       rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp this with ⟨_,h⟩ | ⟨_,h⟩ <;> omega
      have hH:c2 = -4*s:=by simp only [c2,c1] at hd ⊢; rw [hd,hn]; ring
      rcases hs with rfl | rfl <;> simp [Q2,hd,hn,hH]
    · by_cases he:c2=0
      · have hD:γ 1 1*(γ 0 0+4*s*γ 0 1)=1:=by
         have hw:c1 = -4*s*γ 1 1:=by simp only [c2,c1] at he; linarith
         rw [hw] at hl; linarith
        have hn:γ 1 1 = -1:=by
         rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hD with ⟨h,_⟩ | ⟨h,_⟩ <;> omega
        have hx:c1=4*s:=by simp only [c2,c1] at he; rw [hn] at he; linarith
        rcases hs with rfl | rfl <;> simp [Q2,he,hn,hx]
      · simp only [Q2,hd,he,↓reduceIte,show ¬ (0 < γ 1 1) by omega,hQ]
        by_cases h1:c1 < 0 <;> by_cases h2:c2 < 0 <;>
         simp [hf,h1,h2,show ¬ (0≤ c1)↔ c1 < 0 by omega,
          show ¬ (0≤ c2)↔ c2 < 0 by omega] <;> omega
  · have h7:0 < γ 1 1:=by omega
    by_cases hd:c1=0
    · have hq:γ 1 1=1:=by
       have:γ 0 0*γ 1 1=1:=by rw [hd,mul_zero,sub_zero] at hl; exact hl
       rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp this with ⟨_,h⟩ | ⟨_,h⟩ <;> omega
      have hH:c2=4*s:=by simp only [c2,c1] at hd ⊢; rw [hd,hq]; ring
      rcases hs with rfl | rfl <;> simp [Q2,hd,hq,hH]
    · by_cases he:c2=0
      · have hD:γ 1 1*(γ 0 0+4*s*γ 0 1)=1:=by
         have hw:c1 = -4*s*γ 1 1:=by simp only [c2,c1] at he; linarith
         rw [hw] at hl; linarith
        have hq:γ 1 1=1:=by
         rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hD with ⟨h,_⟩ | ⟨h,_⟩ <;> omega
        have hx:c1 = -4*s:=by simp only [c2,c1] at he; rw [hq] at he; linarith
        rcases hs with rfl | rfl <;> simp [Q2,he,hq,hx]
      · simp [Q2,hd,he,h7,hf,hQ]
 have h0:(Q2 (γ 1 0+4*s*γ 1 1) (γ 1 1):ℂ)*Qv u =
   (Q2 (γ 1 0) (γ 1 1):ℂ)*(Qv a*Qv v):=by
  rw [h3,←hp]
  by_cases hk:Real.pi < a.arg+v.arg
  · rw [QiM hh hg hk]
    have hO:0 < a.arg:=by linarith [Complex.arg_le_pi v]
    have ht:s=1:=by
     rcases hs with rfl | rfl
     · rfl
     · exfalso
       have:v.im < 0:=by rw [hm]; push_cast; linarith [z.im_pos]
       linarith [Complex.arg_neg_iff.mpr this,Complex.arg_le_pi a]
    have ho:(a*v).arg < 0:=by
     have hsum:a.arg+v.arg - 2*Real.pi∈ Set.Ioc (-Real.pi) Real.pi :=
      ⟨by linarith [Complex.arg_le_pi a,Complex.arg_le_pi v],
       by linarith [Complex.arg_le_pi a,Complex.arg_le_pi v]⟩
     have hi:Complex.log (a*v)=Complex.log a+Complex.log v - 2*Real.pi*Complex.I:=by
      have hy:Complex.exp (Complex.log a+Complex.log v - 2*Real.pi*Complex.I)=a*v:=by
       rw [sub_eq_add_neg,Complex.exp_add,Complex.exp_add,Complex.exp_log hh,
        Complex.exp_log hg,Complex.exp_neg,Complex.exp_two_pi_mul_I,inv_one,mul_one]
      have hc:(Complex.log a+Complex.log v - 2*Real.pi*Complex.I).im =
        a.arg+v.arg - 2*Real.pi:=by simp [Complex.log_im]
      rw [←hy,Complex.log_exp (by rw [hc]; exact hsum.1) (by rw [hc]; exact hsum.2)]
     have:(a*v).arg=a.arg+v.arg - 2*Real.pi:=by
      simpa [Complex.log_im] using congr_arg Complex.im hi
     rw [this]
     have had:v.arg < Real.pi:=by
      apply Complex.arg_lt_pi_iff.mpr; right
      rw [hm,ht]; push_cast; linarith [z.im_pos]
     linarith [Complex.arg_le_pi a]
    have hB:γ 1 0+4*s*γ 1 1 < 0:=by
     have hS:u.im < 0:=by rw [←hp]; exact Complex.arg_neg_iff.mp ho
     rw [hr] at hS
     have:=(mul_neg_iff.mp hS).resolve_left (fun ⟨_,hz⟩=>by linarith [z.im_pos])
     exact Int.cast_lt_zero.mp this.1
    have hY:0≤ γ 1 0:=by rcases hN.mpr hO with h | ⟨h,_⟩ <;> omega
    have hf:γ 1 1 < 0:=by rw [ht] at hB; omega
    simp [hf,hY,hB]
  · by_cases hj:a.arg+v.arg≤ -Real.pi
    · rw [QmJ hh hg hj]
      have hR:a.arg < 0:=by linarith [Complex.neg_pi_lt_arg v]
      have hG:s = -1:=by
       rcases hs with rfl | rfl
       · exfalso
         have:0 < v.im:=by rw [hm]; push_cast; linarith [z.im_pos]
         linarith [Complex.arg_nonneg_iff.mpr this.le,Complex.neg_pi_lt_arg a]
       · rfl
      have ho:0 < (a*v).arg:=by
       have hsum:a.arg+v.arg+2*Real.pi∈ Set.Ioc (-Real.pi) Real.pi :=
        ⟨by linarith [Complex.neg_pi_lt_arg a,Complex.neg_pi_lt_arg v],
         by linarith [Complex.neg_pi_lt_arg a,Complex.neg_pi_lt_arg v]⟩
       have hi:Complex.log (a*v)=Complex.log a+Complex.log v+2*Real.pi*Complex.I:=by
        have hy:Complex.exp (Complex.log a+Complex.log v+2*Real.pi*Complex.I)=a*v:=by
         rw [Complex.exp_add,Complex.exp_add,Complex.exp_log hh,Complex.exp_log hg,
          Complex.exp_two_pi_mul_I,mul_one]
        have hc:(Complex.log a+Complex.log v+2*Real.pi*Complex.I).im =
          a.arg+v.arg+2*Real.pi:=by simp [Complex.log_im]
        rw [←hy,Complex.log_exp (by rw [hc]; exact hsum.1) (by rw [hc]; exact hsum.2)]
       have:(a*v).arg=a.arg+v.arg+2*Real.pi:=by
        simpa [Complex.log_im] using congr_arg Complex.im hi
       linarith [Complex.neg_pi_lt_arg a,Complex.neg_pi_lt_arg v]
      have hP:0≤ γ 1 0+4*s*γ 1 1:=by
       have haa:0≤ u.im:=by rw [←hp]; exact Complex.arg_nonneg_iff.mp ho.le
       by_contra hab
       have:u.im < 0:=by
        rw [hr]; exact mul_neg_of_neg_of_pos (Int.cast_lt_zero.mpr (by omega)) z.im_pos
       linarith
      have hW:γ 1 0 < 0:=hM.mpr hR
      have hf:γ 1 1 < 0:=by rw [hG] at hP; omega
      simp [hf,hW,hP]
    · have hK:a.arg+v.arg≤ Real.pi:=not_lt.mp hk
      have hC : -Real.pi < a.arg+v.arg:=not_le.mp hj
      rw [Qf6 hh hg hC hK]
      have hZ:¬ (γ 1 1 < 0∧ ((0≤ γ 1 0∧ γ 1 0+4*s*γ 1 1 < 0) ∨
        (γ 1 0 < 0∧ 0≤ γ 1 0+4*s*γ 1 1))):=by
       rintro ⟨hf,⟨ha,hb⟩ | ⟨ha,hb⟩⟩
       · have ht:s=1:=by rcases hs with rfl | rfl <;> omega
         have hO:0 < a.arg:=hN.mp (by omega)
         have hae:0 < v.arg:=by
          have:0 < v.im:=by rw [hm,ht]; push_cast; linarith [z.im_pos]
          rcases lt_or_eq_of_le (Complex.arg_nonneg_iff.mpr this.le) with h | h
          · exact h
          · exfalso; linarith [(Complex.arg_eq_zero_iff.mp h.symm).2]
         have hi:Complex.log (a*v)=Complex.log a+Complex.log v :=
          (Complex.log_mul_eq_add_log_iff hh hg).mpr ⟨hC,hK⟩
         have ho:u.arg=a.arg+v.arg:=by
          rw [←hp]; simpa [Complex.log_im] using congr_arg Complex.im hi
         have hB:u.arg < 0:=Complex.arg_neg_iff.mpr (by
          rw [hr]; exact mul_neg_of_neg_of_pos (Int.cast_lt_zero.mpr hb) z.im_pos)
         linarith
       · have hG:s = -1:=by rcases hs with rfl | rfl <;> omega
         have hR:a.arg < 0:=hM.mp ha
         have haf:v.arg < 0:=Complex.arg_neg_iff.mpr (by
          rw [hm,hG]; push_cast; linarith [z.im_pos])
         have hi:Complex.log (a*v)=Complex.log a+Complex.log v :=
          (Complex.log_mul_eq_add_log_iff hh hg).mpr ⟨hC,hK⟩
         have ho:u.arg=a.arg+v.arg:=by
          rw [←hp]; simpa [Complex.log_im] using congr_arg Complex.im hi
         have hE:(0:ℝ)≤ ((γ 1 0+4*s*γ 1 1:ℤ):ℝ):=Int.cast_nonneg_iff.mpr hb
         have h8:0≤ u.arg:=Complex.arg_nonneg_iff.mpr (by
          rw [hr]; exact mul_nonneg hE z.im_pos.le)
         linarith
      simp [hZ]
 simp only [QE,hT,hX]
 rw [mul_assoc,h0]
 simp only [a,v]
 ring
lemma QhU (z:ℍ):Qm (Qt • z)=Qm z:=by
 have hz:((Qt • z:ℍ):ℂ)=(z:ℂ)+1:=by
  change ((ModularGroup.T • z:ℍ):ℂ)=(z:ℂ)+1
  rw [UpperHalfPlane.modular_T_smul,UpperHalfPlane.coe_vadd]
  push_cast; ring
 simp only [Qm,hz]
 rw [show 2*((z:ℂ)+1)=2+2*(z:ℂ) by ring]
 exact jacobiTheta_two_add (2*(z:ℂ))
lemma QjY (z:ℍ) :
  Qm (Qk • z)=Qv (4*(z:ℂ)+1)*Qm z:=by
 let t1:ℍ:=⟨2*(z:ℂ),by simp [z.im_pos]⟩
 let t2:ℍ:=ModularGroup.S • t1
 let t3:ℍ:=(ModularGroup.T^(-2:ℤ)) • t2
 have hb:(t1:ℂ)=2*(z:ℂ):=rfl
 have hk:(t2:ℂ) = -(2*(z:ℂ))⁻¹:=by
  show ((ModularGroup.S • t1:ℍ):ℂ) = -(2*(z:ℂ))⁻¹
  rw [UpperHalfPlane.modular_S_smul]; simp [hb]
 have hc:(t3:ℂ) = -(4*(z:ℂ)+1) / (2*(z:ℂ)):=by
  have ha:(z:ℂ)≠ 0:=UpperHalfPlane.ne_zero z
  show (((ModularGroup.T^(-2:ℤ)) • t2:ℍ):ℂ)=_
  rw [UpperHalfPlane.modular_T_zpow_smul,UpperHalfPlane.coe_vadd,hk]
  push_cast; field_simp [ha]; ring
 have hm:((ModularGroup.S • t3:ℍ):ℂ)=2*((Qk • z:ℍ):ℂ):=by
  have hV:((Qk • z:ℍ):ℂ)=(z:ℂ) / (4*(z:ℂ)+1):=by
   rw [UpperHalfPlane.coe_specialLinearGroup_apply]; simp [Qk]
  have ha:(z:ℂ)≠ 0:=UpperHalfPlane.ne_zero z
  have hf:4*(z:ℂ)+1≠ 0:=by simpa [Qk] using Qf7 Qk z
  rw [UpperHalfPlane.modular_S_smul]
  change (-(t3:ℂ))⁻¹=2*((Qk • z:ℍ):ℂ)
  rw [hc,hV]
  field_simp [ha,hf]
 have he:jacobiTheta (t2:ℂ)=Qv (-Complex.I*(t1:ℂ))*jacobiTheta (t1:ℂ):=by
  rw [Qv,←one_div]; exact jacobiTheta_S_smul t1
 have hl:jacobiTheta (t3:ℂ)=jacobiTheta (t2:ℂ):=by
  have ht:(t2:ℂ)=2+(t3:ℂ):=by
   show (t2:ℂ)=2+(((ModularGroup.T^(-2:ℤ)) • t2:ℍ):ℂ)
   rw [UpperHalfPlane.modular_T_zpow_smul,UpperHalfPlane.coe_vadd]
   push_cast; ring
  rw [ht,jacobiTheta_two_add]
 have hg:jacobiTheta ((ModularGroup.S • t3:ℍ):ℂ) =
   Qv (-Complex.I*(t3:ℂ))*jacobiTheta (t3:ℂ):=by
  rw [Qv,←one_div]; exact jacobiTheta_S_smul t3
 rw [Qm,←hm,hg,hl,he,←mul_assoc]
 congr 1
 have hd:0 < (-Complex.I*(t1:ℂ)).re:=by simp [Complex.mul_re,t1.im_pos]
 have hi:0 < (-Complex.I*(t3:ℂ)).re:=by simp [Complex.mul_re,t3.im_pos]
 have ho:=abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hd))
 have hn:=abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hi))
 have hj : -Complex.I*(t1:ℂ)≠ 0:=fun h=>by
  have:=congr_arg Complex.re h; simp only [Complex.zero_re] at this; linarith
 have hh : -Complex.I*(t3:ℂ)≠ 0:=fun h=>by
  have:=congr_arg Complex.re h; simp only [Complex.zero_re] at this; linarith
 rw [←Qf6 hh hj (by linarith) (by linarith)]
 congr 1
 have ha:(z:ℂ)≠ 0:=UpperHalfPlane.ne_zero z
 rw [hc,hb]
 field_simp [ha]
 ring_nf; rw [Complex.I_sq]; ring
lemma QkC (z:ℍ) :
    Qm (Qk⁻¹ • z)=Qv (-4*(z:ℂ)+1)*Qm z:=by
  have hV:=QjY (Qk⁻¹ • z)
  rw [smul_inv_smul] at hV
  have hc:((Qk⁻¹ • z:ℍ):ℂ)=(z:ℂ) / (-4*(z:ℂ)+1):=by
    have hb:(Qk⁻¹:SL(2,ℤ))=⟨!![1,0; -4,1],by decide⟩:=by
      have h:=Qhi (-1)
      rw [_root_.zpow_neg_one] at h
      simpa using h
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]; simp [hb]
  have ha : -4*(z:ℂ)+1≠ 0:=by
    intro h
    have:(-4*(z:ℂ)+1).im = -4*z.im:=by simp
    rw [h,Complex.zero_im] at this; linarith [z.im_pos]
  have heq:4*((Qk⁻¹ • z:ℍ):ℂ)+1=(-4*(z:ℂ)+1)⁻¹:=by
    rw [hc]
    apply mul_right_cancel₀ ha
    rw [add_mul,mul_assoc,div_mul_cancel₀ _ ha,one_mul,inv_mul_cancel₀ ha]; ring
  rw [heq] at hV
  have he:(-4*(z:ℂ)+1).arg≠ Real.pi:=by
    have hf:(-4*(z:ℂ)+1).im < 0:=by simp; linarith [z.im_pos]
    linarith [Complex.arg_neg_iff.mpr hf,Real.pi_pos]
  have hg:Qv (-4*(z:ℂ)+1)⁻¹=(Qv (-4*(z:ℂ)+1))⁻¹ :=
    Complex.inv_cpow _ _ he
  rw [hg] at hV
  have hd:Qv (-4*(z:ℂ)+1)≠ 0:=Qk8 ha
  calc Qm (Qk⁻¹ • z)
      = Qv (-4*(z:ℂ)+1)*((Qv (-4*(z:ℂ)+1))⁻¹*Qm (Qk⁻¹ • z)):=by
          rw [←mul_assoc,mul_inv_cancel₀ hd,one_mul]
    _=Qv (-4*(z:ℂ)+1)*Qm z:=by rw [←hV]
lemma QdW (γ:SL(2,ℤ)) (hγ:γ∈ CongruenceSubgroup.Gamma0 4) (z:ℍ) :
  Qm (γ • z)=QE γ z*Qm z:=by
 revert z
 refine Qjd (fun g=>∀ z:ℍ,Qm (g • z)=QE g z*Qm z)
  ?_ ?_ ?_ ?_ ?_ ?_ γ hγ
 · intro z; simp [QE,QF,Q2,QfR]
 · intro g hg ih z
   have hb:(-g) • z=g • z:=by simp
   rw [hb,Qma g hg z]; exact ih z
 · intro g hg ih z
   rw [mul_smul,ih (Qt • z),QhU,
    show g*Qt=g*Qt^(1:ℤ) by simp,QiX g hg 1 z,zpow_one]
 · intro g hg ih z
   have ha:Qm (Qt⁻¹ • z)=Qm z:=by
    have:=QhU (Qt⁻¹ • z); rw [smul_inv_smul] at this; exact this.symm
   rw [mul_smul,ih (Qt⁻¹ • z),ha,
    show g*Qt⁻¹=g*Qt^(-1:ℤ) by simp,QiX g hg (-1) z,
    _root_.zpow_neg_one]
 · intro g hg ih z
   rw [mul_smul,ih (Qk • z),QjY,←mul_assoc,
    show g*Qk=g*Qk^(1:ℤ) by simp,
    Qi7 g hg 1 (Or.inl rfl) z,zpow_one]
   norm_num
 · intro g hg ih z
   rw [mul_smul,ih (Qk⁻¹ • z),QkC,←mul_assoc,
    show g*Qk⁻¹=g*Qk^(-1:ℤ) by simp,
    Qi7 g hg (-1) (Or.inr rfl) z,_root_.zpow_neg_one]
   norm_num
lemma Qji (γ:SL(2,ℤ)) (hγ:γ∈ CongruenceSubgroup.Gamma0 4) (z:ℍ) :
  QE γ z^2=(Qx (γ 1 1):ℂ)*((γ 1 0:ℂ)*(z:ℂ)+(γ 1 1:ℂ)):=by
 have hb:γ 0 0*γ 1 1 - γ 0 1*γ 1 0=1:=by
  have:=γ.2; rw [Matrix.det_fin_two] at this; exact this
 have hc:(γ 1 0).gcd (γ 1 1).natAbs=1:=by
  apply Nat.eq_one_of_dvd_one
  have h1:(((γ 1 0).gcd (γ 1 1).natAbs:ℕ):ℤ)∣ γ 1 0 :=
   Int.gcd_dvd_left (γ 1 0) ((γ 1 1).natAbs:ℤ)
  have h2:(((γ 1 0).gcd (γ 1 1).natAbs:ℕ):ℤ)∣ γ 1 1 :=
   dvd_trans (Int.gcd_dvd_right (γ 1 0) ((γ 1 1).natAbs:ℤ)) (Int.natAbs_dvd.mpr dvd_rfl)
  have h3:(((γ 1 0).gcd (γ 1 1).natAbs:ℕ):ℤ)∣ (γ 0 0*γ 1 1 - γ 0 1*γ 1 0) :=
   dvd_sub (dvd_mul_of_dvd_right h2 _) (dvd_mul_of_dvd_right h1 _)
  rw [hb] at h3
  exact Int.ofNat_dvd.mp (by simpa using h3)
 have hd:(Q2 (γ 1 0) (γ 1 1):ℂ)^2=1:=by
  have hz:Q2 (γ 1 0) (γ 1 1)^2=1:=by
   simp only [Q2]
   by_cases ha:γ 1 0=0
   · have hf:γ 1 1=1∨ γ 1 1 = -1:=by
      have:γ 0 0*γ 1 1=1:=by rw [ha,mul_zero,sub_zero] at hb; exact hb
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp this with ⟨_,h⟩ | ⟨_,h⟩
      · exact Or.inl h
      · exact Or.inr h
     simp [ha,hf]
   · simp only [ha,↓reduceIte]
     split_ifs
     · exact jacobiSym.sq_one hc
     · rw [mul_pow,jacobiSym.sq_one hc]; norm_num
     · rw [mul_pow,jacobiSym.sq_one hc]; norm_num
  exact_mod_cast hz
 have he:(QF (γ 1 1))⁻¹^2=(Qx (γ 1 1):ℂ):=by
  simp only [QF,Qx]; split_ifs <;> simp [Complex.I_sq]
 simp only [QE,mul_pow,he,hd,Qnu]; ring
lemma QeU (γ:SL(2,ℤ)) (hγ:γ∈ CongruenceSubgroup.Gamma0 4) (z:ℍ) :
  QE γ z^4=((γ 1 0:ℂ)*(z:ℂ)+(γ 1 1:ℂ))^2:=by
 rw [show (4:ℕ)=2*2 by rfl,pow_mul,Qji γ hγ z,mul_pow]
 have ha:(Qx (γ 1 1):ℂ)^2=1:=by simp only [Qx]; split_ifs <;> norm_num
 rw [ha,one_mul]
def QU (γ:SL(2,ℤ)):ℂ :=
 ((if (γ 1 0 / 4) % 2=0 then (1:ℤ) else -1:ℤ):ℂ)*(Qx (γ 1 1):ℂ)
lemma Qhr (γ:SL(2,ℤ)):QU γ^2=1:=by
 simp only [QU,Qx,mul_pow]; split_ifs <;> norm_num
open CongruenceSubgroup in
lemma Qfp (γ:SL(2,ℤ)) (hγ:γ∈ Gamma0 4) (z:ℍ) :
  Qn (γ • z)^2 =
   QU γ*((γ 1 0:ℂ)*(z:ℂ)+(γ 1 1:ℂ))*Qn z^2:=by
 obtain ⟨c0,hb⟩:=Qfa hγ
 have hg:γ 0 0*γ 1 1 - γ 0 1*γ 1 0=1:=by
  have:=γ.2; rw [Matrix.det_fin_two] at this; exact this
 have hj:2∣ (γ 1 1 - γ 0 0):=by
  have hd:=QcG hγ
  have ha:γ 0 0 % 2=1:=by
   have hq:=hg
   rw [hb] at hq
   have hv:γ 0 0*γ 1 1=1+2*(2*γ 0 1*c0):=by linarith
   have h1:(γ 0 0*γ 1 1) % 2=1:=by omega
   by_contra h
   have h0:γ 0 0 % 2=0:=by omega
   have:(γ 0 0*γ 1 1) % 2=0:=by rw [Int.mul_emod,h0]; norm_num
   omega
  omega
 obtain ⟨k,hk⟩:=hj
 let γ':SL(2,ℤ):=⟨!![γ 0 0+2*c0,γ 0 1+k - c0; 4*c0,γ 1 1 - 2*c0],by
  rw [Matrix.det_fin_two_of]
  linear_combination hg+γ 0 1*hb+2*c0*hk⟩
 have hγ'_mem:γ'∈ Gamma0 4:=by
  rw [Gamma0_mem]
  change ((4*c0:ℤ):ZMod 4)=0
  push_cast; have hn:(4:ZMod 4)=0:=by decide
  simp [hn]
 let w:ℍ:=⟨(z:ℂ)+2⁻¹,by simp [z.im_pos]⟩
 have ht:Qn z=Qm w:=by
  simp only [Qn,Qm,w]; congr 1; ring
 have hγ'_smul:((γ' • w:ℍ):ℂ)=((γ • z:ℍ):ℂ)+2⁻¹:=by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply,UpperHalfPlane.coe_specialLinearGroup_apply]
  have hl:(γ 1 0:ℂ)*(z:ℂ)+(γ 1 1:ℂ)≠ 0:=Qf7 γ z
  have hm:((γ' 0 0:ℤ):ℂ)*(w:ℂ)+((γ' 0 1:ℤ):ℂ) =
    (γ 0 0:ℂ)*(z:ℂ)+(γ 0 1:ℂ)+2⁻¹*((γ 1 0:ℂ)*(z:ℂ)+(γ 1 1:ℂ)):=by
   have hu:(γ 1 1:ℂ) - (γ 0 0:ℂ)=2*(k:ℂ):=by exact_mod_cast hk
   have hc:(γ 1 0:ℂ)=4*(c0:ℂ):=by exact_mod_cast hb
   simp [γ',w]
   linear_combination -(1 / 2:ℂ)*hu - (1 / 2:ℂ)*(z:ℂ)*hc
  have hh:((γ' 1 0:ℤ):ℂ)*(w:ℂ)+((γ' 1 1:ℤ):ℂ) =
    (γ 1 0:ℂ)*(z:ℂ)+(γ 1 1:ℂ):=by
   have hc:(γ 1 0:ℂ)=4*(c0:ℂ):=by exact_mod_cast hb
   simp [γ',w]
   linear_combination -(z:ℂ)*hc
  change (((γ' 0 0:ℤ):ℂ)*(w:ℂ)+((γ' 0 1:ℤ):ℂ)) /
    (((γ' 1 0:ℤ):ℂ)*(w:ℂ)+((γ' 1 1:ℤ):ℂ)) =
   (((γ 0 0:ℤ):ℂ)*(z:ℂ)+((γ 0 1:ℤ):ℂ)) /
     (((γ 1 0:ℤ):ℂ)*(z:ℂ)+((γ 1 1:ℤ):ℂ))+2⁻¹
  rw [hm,hh,add_div,mul_div_cancel_right₀ _ hl]
 have hs:Qn (γ • z)=Qm (γ' • w):=by
  simp only [Qn,Qm,hγ'_smul]; congr 1; ring
 rw [hs,QdW γ' hγ'_mem w,mul_pow,Qji γ' hγ'_mem w,ht]
 have hp:(γ' 1 0:ℂ)*(w:ℂ)+(γ' 1 1:ℂ) =
   (γ 1 0:ℂ)*(z:ℂ)+(γ 1 1:ℂ):=by
  have hc:(γ 1 0:ℂ)=4*(c0:ℂ):=by exact_mod_cast hb
  simp [γ',w]
  linear_combination -(z:ℂ)*hc
 rw [hp]
 have hi:(Qx (γ' 1 1):ℂ)=QU γ:=by
  have hr:γ 1 0 / 4=c0:=by omega
  have ho:γ' 1 1=γ 1 1 - 2*c0:=rfl
  have hw:=QcG hγ
  simp only [QU,hr,ho,Qx]
  by_cases he:c0 % 2=0 <;> by_cases hf:γ 1 1 % 4=1
  · have:(γ 1 1 - 2*c0) % 4=1:=by omega
    simp [he,hf,this]
  · have:(γ 1 1 - 2*c0) % 4≠ 1:=by omega
    simp [he,hf,this]
  · have:(γ 1 1 - 2*c0) % 4≠ 1:=by omega
    simp [he,hf,this]
  · have:(γ 1 1 - 2*c0) % 4=1:=by omega
    simp [he,hf,this]
 rw [hi]
lemma QfB (γ:SL(2,ℤ)) (hγ:γ∈ CongruenceSubgroup.Gamma0 4)
  (z:ℍ) :
  Qn (γ • z)^4=((γ 1 0:ℂ)*(z:ℂ)+(γ 1 1:ℂ))^2*Qn z^4:=by
 have h:=congr_arg (· ^ 2) (Qfp γ hγ z)
 calc Qn (γ • z)^4=(Qn (γ • z)^2)^2:=by ring
  _=_:=h
  _=((γ 1 0:ℂ)*(z:ℂ)+(γ 1 1:ℂ))^2*Qn z^4:=by
   rw [mul_pow,mul_pow,Qhr]; ring
def Qs (a:ℕ) (b:ℤ) (d:ℕ) (ha:0 < a) (hd:0 < d):GL (Fin 2) ℝ :=
 Matrix.GeneralLinearGroup.mkOfDetNeZero !![(a:ℝ),(b:ℝ); 0,(d:ℝ)] (by
  rw [Matrix.det_fin_two_of,mul_zero,sub_zero]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr ha.ne') (Nat.cast_ne_zero.mpr hd.ne'))
lemma Qko (a:ℕ) (b:ℤ) (d:ℕ) (ha:0 < a) (hd:0 < d) :
  ((Qs a b d ha hd:Matrix (Fin 2) (Fin 2) ℝ))=!![(a:ℝ),(b:ℝ); 0,(d:ℝ)] :=
 rfl
lemma Qkj (a:ℕ) (b:ℤ) (d:ℕ) (ha:0 < a) (hd:0 < d) :
  0 < (Qs a b d ha hd).det.val:=by
 rw [Matrix.GeneralLinearGroup.val_det_apply,Qko,Matrix.det_fin_two_of]
 simp; exact mul_pos (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hd)
lemma QbD (a:ℕ) (b:ℤ) (d:ℕ) (ha:0 < a) (hd:0 < d) (z:ℍ) :
  ((Qs a b d ha hd • z:ℍ):ℂ)=((a:ℂ)*(z:ℂ)+(b:ℂ)) / (d:ℂ):=by
 rw [UpperHalfPlane.coe_smul_of_det_pos (Qkj a b d ha hd) z,
  UpperHalfPlane.num,UpperHalfPlane.denom,Qko]
 simp
lemma Qz.comp_upperTri {f:ℍ→ ℂ} {w:ℝ} (hf:Qz f w)
  (a:ℕ) (b:ℤ) (d:ℕ) (ha:0 < a) (hd:0 < d) :
  Qz (fun z=>f (Qs a b d ha hd • z)) w:=by
 obtain ⟨C,N,hC,h⟩:=hf
 refine ⟨C*(1+d)^N,N,by positivity,fun z=>?_⟩
 have hy:=z.im_pos
 have hc:(Qs a b d ha hd • z).im=a*z.im / d:=by
  rw [←UpperHalfPlane.coe_im,QbD]
  simp [Complex.div_ofReal_im]
 have he:(1:ℝ)≤ a:=by exact_mod_cast ha
 have hg:(0:ℝ) < d:=by exact_mod_cast hd
 have hb:1+(Qs a b d ha hd • z).im⁻¹≤ (1+d)*(1+z.im⁻¹):=by
  rw [hc,inv_div]
  have:(d:ℝ) / (a*z.im)≤ d*z.im⁻¹:=by
   rw [div_le_iff₀ (by positivity)]
   field_simp; nlinarith
  nlinarith [inv_pos.2 hy]
 calc ‖f (Qs a b d ha hd • z)‖ ≤ C*(1+(Qs a b d ha hd • z).im⁻¹)^N:=h _
  _≤ C*((1+d)*(1+z.im⁻¹))^N:=by
      gcongr
  _=_:=by rw [mul_pow]; ring
lemma Qeu:MDiff Qm:=by
 rw [UpperHalfPlane.mdifferentiable_iff]
 refine DifferentiableOn.congr (f:=fun x:ℂ=>jacobiTheta (2*x)) ?_ ?_
 · intro w hw
   exact ((differentiableAt_jacobiTheta (by simp; exact hw)).comp w
    (differentiableAt_id.const_mul 2)).differentiableWithinAt
 · intro w hw
   simp [Qm,UpperHalfPlane.ofComplex_apply_of_im_pos hw]
lemma Qd6:MDiff Qn:=by
 rw [UpperHalfPlane.mdifferentiable_iff]
 refine DifferentiableOn.congr (f:=fun x:ℂ=>jacobiTheta (2*x+1)) ?_ ?_
 · intro w hw
   exact ((differentiableAt_jacobiTheta (by simp; exact hw)).comp w
    ((differentiableAt_id.const_mul 2).add (differentiableAt_const 1))).differentiableWithinAt
 · intro w hw
   simp [Qn,UpperHalfPlane.ofComplex_apply_of_im_pos hw]
lemma Qen {f:ℍ→ ℂ} (hf:MDiff f)
  (a:ℕ) (b:ℤ) (d:ℕ) (ha:0 < a) (hd:0 < d) :
  MDiff (fun z=>f (Qs a b d ha hd • z)) :=
 hf.comp (UpperHalfPlane.mdifferentiable_smul (Qkj a b d ha hd))
lemma Qdv {f g:ℍ→ ℂ} (hf:MDiff f) (hg:MDiff g) :
  MDiff (fun z=>f z*g z) :=
 hf.mul hg
lemma Qc7 (c:ℂ) {f:ℍ→ ℂ} (hf:MDiff f) :
  MDiff (fun z=>c*f z) :=
 Qdv (fun _=>mdifferentiableAt_const) hf
lemma Qb7 {f:ℍ→ ℂ} (hf:MDiff f):∀ n:ℕ,MDiff (fun z=>f z^n) :=
 fun n=>hf.pow n
open Finset in
lemma QdR {ι:Type*} (s:Finset ι) {f:ι→ ℍ→ ℂ}
  (h:∀ i∈ s,MDiff (f i)):MDiff (fun z=>∑ i∈ s,f i z):=by
 classical
 induction s using Finset.induction_on with
 | empty=>intro _; simpa using mdifferentiableAt_const
 | insert a t ha ih =>
   simp only [sum_insert ha]
   exact (h a (mem_insert_self a t)).add
    (ih fun i hi=>h i (mem_insert_of_mem hi))
open CongruenceSubgroup in
lemma QeX (m:ℤ) (hm:0≤ m) (f:ℍ→ ℂ)
  (hneg:f ∣[m] (-1:SL(2,ℤ))=f)
  (hT:f ∣[m] Qt=f)
  (hV:f ∣[m] Qk=f)
  (hholo:MDiff f)
  (hbdd:Qz f (m:ℝ)) :
  ∃ F:ModularForm (Gamma0 4) m,(F:ℍ→ ℂ)=f:=by
 have ha:∀ γ∈ Gamma0 4,f ∣[m] γ=f:=by
  have hb:f ∣[m] Qt⁻¹=f:=by
   calc f ∣[m] Qt⁻¹=(f ∣[m] Qt) ∣[m] Qt⁻¹:=by rw [hT]
    _=f ∣[m] (Qt*Qt⁻¹):=(SlashAction.slash_mul m Qt Qt⁻¹ f).symm
    _=f:=by simp
  have hd:f ∣[m] Qk⁻¹=f:=by
   calc f ∣[m] Qk⁻¹=(f ∣[m] Qk) ∣[m] Qk⁻¹:=by rw [hV]
    _=f ∣[m] (Qk*Qk⁻¹):=(SlashAction.slash_mul m Qk Qk⁻¹ f).symm
    _=f:=by simp
  refine Qjd (fun g=>f ∣[m] g=f) (by simp) ?_ ?_ ?_ ?_ ?_
  · intro g _ ih
    rw [show -g=g*(-1:SL(2,ℤ)) by simp,SlashAction.slash_mul,ih,hneg]
  · intro g _ ih; rw [SlashAction.slash_mul,ih,hT]
  · intro g _ ih; rw [SlashAction.slash_mul,ih,hb]
  · intro g _ ih; rw [SlashAction.slash_mul,ih,hV]
  · intro g _ ih; rw [SlashAction.slash_mul,ih,hd]
 refine ⟨{
  toFun:=f
  slash_action_eq':=by
   rintro g ⟨γ,hγ,rfl⟩
   exact ha γ hγ
  holo':=hholo
  bdd_at_cusps':=fun hc=>QfO hm ha hholo hbdd hc
 },rfl⟩
open Finset CongruenceSubgroup in
theorem Qfz (m:ℕ) (hm:Even m) (c:Fin (m / 2+1)→ ℤ) :
  ∃ f:ModularForm (Gamma0 4) (m:ℤ),
    Qu f (∑ j:Fin (m / 2+1),
     PowerSeries.C (c j)*Qe^(m / 2 - j.val)*Qd^j.val):=by
 let fH:ℍ→ ℂ:=fun z =>
  ∑ j:Fin (m / 2+1),
    (c j:ℂ)*(Qm z^4)^(m / 2 - j.val)*(Qn z^4)^j.val
 have hf:2*(m / 2)=m:=by obtain ⟨k,rfl⟩:=hm; omega
 have hd:∀ γ∈ Gamma0 4,∀ z:ℍ,
   fH (γ • z)=((γ 1 0:ℂ)*(z:ℂ)+(γ 1 1:ℂ))^(m:ℤ)*fH z:=by
  intro γ hγ z
  simp only [fH,mul_sum]
  refine sum_congr rfl fun j _=>?_
  have hj:j.val≤ m / 2:=Nat.lt_succ_iff.mp j.isLt
  have h3:Qm (γ • z)^4=((γ 1 0:ℂ)*(z:ℂ)+(γ 1 1:ℂ))^2*Qm z^4:=by
   rw [QdW γ hγ z,mul_pow,QeU γ hγ z]
  have h4:=QfB γ hγ z
  rw [h3,h4,mul_pow,mul_pow,←pow_mul,←pow_mul,←pow_mul,zpow_natCast]
  have hh:((γ 1 0:ℂ)*(z:ℂ)+(γ 1 1:ℂ))^(2*(m / 2 - j.val)) *
    ((γ 1 0:ℂ)*(z:ℂ)+(γ 1 1:ℂ))^(2*j.val) =
    ((γ 1 0:ℂ)*(z:ℂ)+(γ 1 1:ℂ))^m:=by
   rw [←pow_add,show 2*(m / 2 - j.val)+2*j.val=m by omega]
  linear_combination (c j:ℂ)*Qm z^(4*(m / 2 - j.val))*(Qn z^4)^j.val*hh
 have ha:∀ γ∈ Gamma0 4,fH ∣[(m:ℤ)] γ=fH:=by
  intro γ hγ; ext z
  exact (ModularForm.slash_action_eq'_iff (m:ℤ) fH γ z).mpr (hd γ hγ z)
 have hg:MDiff fH:=QdR univ fun j _ =>
  Qdv (Qc7 (c j:ℂ) (Qb7 (Qb7 Qeu 4) _))
   (Qb7 (Qb7 Qd6 4) _)
 have hb:Qz fH (m:ℝ):=by
  refine Qz.sum univ fun j _=>?_
  have hj:j.val≤ m / 2:=Nat.lt_succ_iff.mp j.isLt
  have h3:=(QdA.pow 4).pow (m / 2 - j.val)
  have h4:=(Qdb.pow 4).pow j.val
  have hc:=(h3.const_mul (c j:ℂ)).mul h4
  have he:((m / 2 - j.val:ℕ):ℝ)*((4:ℕ)*((1:ℝ) / 2)) +
    (j.val:ℝ)*((4:ℕ)*((1:ℝ) / 2))=(m:ℝ):=by
   have hcast:((m / 2 - j.val:ℕ):ℝ)+(j.val:ℝ)=((m / 2:ℕ):ℝ):=by
    exact_mod_cast Nat.sub_add_cancel hj
   have hi:(2:ℝ)*((m / 2:ℕ):ℝ)=(m:ℝ):=by exact_mod_cast hf
   linarith
  convert hc using 1; exact he.symm
 obtain ⟨F,hF⟩:=QeX (m:ℤ) (by positivity) fH
  (ha (-1) Qju) (ha Qt Qcl) (ha Qk QcK) hg hb
 refine ⟨F,?_⟩
 rw [hF]
 refine (QM.sum univ fun j _=>?_).toHasIntQExp
 have hX:QM (fun z=>Qm z^4) Qe:=Qek.pow 4
 have hY:QM (fun z=>Qn z^4) Qd:=Qd3.pow 4
 exact ((hX.pow (m / 2 - j.val)).smul_int (c j)).mul (hY.pow j.val)
open Finset CongruenceSubgroup in
theorem Qdi (k:ℕ) (c:Fin (k / 2+1)→ ℤ) :
  let r:=if Even k then 3 else 1
  let m:=(2*k+1+r) / 2
  ∃ f:ModularForm (Gamma0 4) (m:ℤ),
    Qu f (Qbh k c*Qg^r):=by
 intro r m
 have hc:2*m=2*k+1+r:=by
  simp only [m,r]; split_ifs with hk
  · obtain ⟨t,rfl⟩:=hk; omega
  · obtain ⟨t,ht⟩:=Nat.not_even_iff_odd.mp hk; omega
 have hd:Even m:=by
  simp only [m,r]; split_ifs with hk
  · obtain ⟨t,rfl⟩:=hk; exact ⟨t+1,by omega⟩
  · obtain ⟨t,ht⟩:=Nat.not_even_iff_odd.mp hk; exact ⟨t+1,by omega⟩
 let fH:ℍ→ ℂ:=fun z =>
  (∑ j:Fin (k / 2+1),
    (c j:ℂ)*Qm z^(2*k+1 - 4*j.val)*Qn z^(4*j.val)) *
  Qm z^r
 have hi:∀ γ∈ Gamma0 4,∀ z:ℍ,
   fH (γ • z)=((γ 1 0:ℂ)*(z:ℂ)+(γ 1 1:ℂ))^(m:ℤ)*fH z:=by
  intro γ hγ z
  have hf:QE γ z^(2*m)=((γ 1 0:ℂ)*(z:ℂ)+(γ 1 1:ℂ))^(m:ℤ):=by
   obtain ⟨t,ht⟩:=hd
   rw [show 2*m=4*t by omega,pow_mul,QeU γ hγ z,←pow_mul,
    zpow_natCast,show 2*t=m by omega]
  have hl:(∑ j:Fin (k / 2+1),
    (c j:ℂ)*Qm (γ • z)^(2*k+1 - 4*j.val)*Qn (γ • z)^(4*j.val)) =
    QE γ z^(2*k+1)*(∑ j:Fin (k / 2+1),
     (c j:ℂ)*Qm z^(2*k+1 - 4*j.val)*Qn z^(4*j.val)):=by
   rw [mul_sum]
   refine sum_congr rfl fun j _=>?_
   have hj:4*j.val≤ 2*k+1:=by have:=j.isLt; omega
   rw [QdW γ hγ z,mul_pow,
    pow_mul,QfB γ hγ z,
    mul_pow,←QeU γ hγ z,←pow_mul,←pow_mul]
   have he:QE γ z^(2*k+1 - 4*j.val)*QE γ z^(4*j.val) =
     QE γ z^(2*k+1):=by
    rw [←pow_add,Nat.sub_add_cancel hj]
   linear_combination (c j:ℂ)*Qm z^(2*k+1 - 4*j.val)*Qn z^(4*j.val)*he
  simp only [fH]
  rw [hl,QdW γ hγ z,mul_pow,←hf,hc,pow_add]; ring
 have ha:∀ γ∈ Gamma0 4,fH ∣[(m:ℤ)] γ=fH:=by
  intro γ hγ; ext z
  exact (ModularForm.slash_action_eq'_iff (m:ℤ) fH γ z).mpr (hi γ hγ z)
 have hm:MDiff fH :=
  Qdv (QdR univ fun j _ =>
   Qdv (Qc7 (c j:ℂ) (Qb7 Qeu _))
    (Qb7 Qd6 _))
   (Qb7 Qeu r)
 have hh:Qz fH (m:ℝ):=by
  have hg:Qz (fun z=>∑ j:Fin (k / 2+1),
    (c j:ℂ)*Qm z^(2*k+1 - 4*j.val)*Qn z^(4*j.val))
    (((2*k+1:ℕ):ℝ)*((1:ℝ) / 2)):=by
   refine Qz.sum univ fun j _=>?_
   have hj:4*j.val≤ 2*k+1:=by have:=j.isLt; omega
   have hb:=((QdA.pow (2*k+1 - 4*j.val)).const_mul (c j:ℂ)).mul
    (Qdb.pow (4*j.val))
   have hw:((2*k+1 - 4*j.val:ℕ):ℝ)*((1:ℝ) / 2) +
     ((4*j.val:ℕ):ℝ)*((1:ℝ) / 2)=((2*k+1:ℕ):ℝ)*((1:ℝ) / 2):=by
    have:((2*k+1 - 4*j.val:ℕ):ℝ)+((4*j.val:ℕ):ℝ)=((2*k+1:ℕ):ℝ):=by
     exact_mod_cast Nat.sub_add_cancel hj
    linarith
   convert hb using 1; exact hw.symm
  have hb:=hg.mul (QdA.pow r)
  have hw:((2*k+1:ℕ):ℝ)*((1:ℝ) / 2)+(r:ℝ)*((1:ℝ) / 2)=(m:ℝ):=by
   have:(2:ℝ)*(m:ℝ)=((2*k+1:ℕ):ℝ)+(r:ℝ):=by exact_mod_cast hc
   linarith
  convert hb using 1; exact hw.symm
 obtain ⟨F,hF⟩:=QeX (m:ℤ) (by positivity) fH
  (ha (-1) Qju) (ha Qt Qcl) (ha Qk QcK) hm hh
 refine ⟨F,?_⟩
 rw [hF]
 refine ((QM.sum univ fun j _ =>
  ((Qek.pow _).smul_int (c j)).mul
    (Qd3.pow _)).mul (Qek.pow r)).toHasIntQExp
lemma Qjz {γ:SL(2,ℤ)} {r1 s1 t1 r2 s2 t2:ℤ}
  (hr1:0 < r1) (ht1:0 < t1) (hr2:0 < r2) (ht2:0 < t2)
  (hs1_lo:0≤ s1) (hs1_hi:s1 < t1) (hs2_lo:0≤ s2) (hs2_hi:s2 < t2)
  (hdet:r1*t1=r2*t2)
  (heq:!![r1,s1; 0,t1]=γ.1*!![r2,s2; 0,t2]) :
  r1=r2∧ s1=s2∧ t1=t2:=by
 have _:=ht1; have _:=hdet
 have he:(0:ℤ)=γ 1 0*r2:=by
  simpa [Matrix.mul_apply,Fin.sum_univ_two] using Matrix.ext_iff.mpr heq 1 0
 have hb:γ 1 0=0:=(mul_eq_zero.mp he.symm).resolve_right (by omega)
 have hγdet:γ 0 0*γ 1 1=1:=by
  have:=γ.2; rw [Matrix.det_fin_two,hb,mul_zero,sub_zero] at this; exact this
 have hd:r1=γ 0 0*r2:=by
  simpa [Matrix.mul_apply,Fin.sum_univ_two] using Matrix.ext_iff.mpr heq 0 0
 have ha:γ 0 0=1:=by
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hγdet with ⟨h,_⟩ | ⟨h,_⟩
  · exact h
  · nlinarith
 have hg:γ 1 1=1:=by rw [ha,one_mul] at hγdet; exact hγdet
 have hr:r1=r2:=by rw [ha,one_mul] at hd; exact hd
 have ht:t1=t2:=by
  simpa [Matrix.mul_apply,Fin.sum_univ_two,hb,hg] using Matrix.ext_iff.mpr heq 1 1
 have hc:s1=s2+γ 0 1*t2:=by
  simpa [Matrix.mul_apply,Fin.sum_univ_two,ha] using Matrix.ext_iff.mpr heq 0 1
 have hf:γ 0 1=0:=by nlinarith
 exact ⟨hr,by rw [hf,zero_mul,add_zero] at hc; exact hc,ht⟩
open CongruenceSubgroup in
lemma Qdm {p q r s g D:ℤ}
  (hD:0 < D) (hg:0 < g) (hgD:g∣ D) (hgp:g∣ p) (hgr:g∣ r)
  (hdet:p*s - 4*r*q=D)
  (hcop:Int.gcd (p / g) (4*(r / g))=1) :
  ∃ (γ:SL(2,ℤ)) (s':ℤ),
    γ∈ Gamma0 4 ∧
    0≤ s'∧ s' < D / g ∧
    γ 0 0=p / g∧ γ 1 0=4*(r / g) ∧
    !![p,q; 4*r,s]=γ.1*!![g,s'; 0,D / g]:=by
 let a:=p / g
 let c:=4*(r / g)
 have hc:g*a=p:=Int.mul_ediv_cancel' hgp
 have hp:g*(r / g)=r:=Int.mul_ediv_cancel' hgr
 have he:g*c=4*r:=by simp only [c]; linarith
 have hn:g*(D / g)=D:=Int.mul_ediv_cancel' hgD
 have hf:0 < D / g:=by nlinarith
 let x:=Int.gcdA a c
 let y:=-Int.gcdB a c
 have ha:a*x - c*y=1:=by
  have hb:=Int.gcd_eq_gcd_ab a c
  rw [hcop] at hb; simp only [Nat.cast_one] at hb
  simp only [x,y]; linarith
 let γ0:SL(2,ℤ):=⟨!![a,y; c,x],by rw [Matrix.det_fin_two_of,mul_comm y c]; exact ha⟩
 let u:=x*q - y*s
 let s':=u % (D / g)
 let m:=u / (D / g)
 have hk:0≤ s':=Int.emod_nonneg u hf.ne'
 have ho:s' < D / g:=Int.emod_lt_of_pos u hf
 have hh:m*(D / g)+s'=u:=by
  have:=Int.mul_ediv_add_emod u (D / g); linarith
 let γ:SL(2,ℤ):=γ0*Qt^m
 have hγ0_mem:γ0∈ Gamma0 4:=by
  rw [Gamma0_mem]
  change ((4*(r / g):ℤ):ZMod 4)=0
  push_cast; have hi:(4:ZMod 4)=0:=by decide
  simp [hi]
 have hγ_mem:γ∈ Gamma0 4 :=
  Subgroup.mul_mem _ hγ0_mem (Subgroup.zpow_mem _ Qcl _)
 have hγ_eq:γ.1=!![a,a*m+y; c,c*m+x]:=by
  change !![a,y; c,x]*(ModularGroup.T^m).1=_
  rw [ModularGroup.coe_T_zpow,Matrix.mul_fin_two]
  simp only [mul_one,mul_zero,add_zero]
 have hl:γ 0 0=a:=by rw [hγ_eq]; simp
 have hj:γ 1 0=c:=by rw [hγ_eq]; simp
 have hm:!![p,q; 4*r,s]=γ.1*!![g,s'; 0,D / g]:=by
  have hd:a*s - c*q=D / g:=by
   apply mul_left_cancel₀ hg.ne'
   calc g*(a*s - c*q)=(g*a)*s - (g*c)*q:=by ring
    _=p*s - 4*r*q:=by rw [hc,he]
    _=D:=hdet
    _=g*(D / g):=hn.symm
  rw [hγ_eq,Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  · rw [←hc,mul_comm]
  · calc q=(a*x - c*y)*q:=by rw [ha,one_mul]
     _=a*u+y*(D / g):=by rw [←hd]; dsimp only [u]; ring
     _=a*s'+(a*m+y)*(D / g):=by rw [←hh]; ring
  · rw [←he,mul_comm]
  · calc s=(a*x - c*y)*s:=by rw [ha,one_mul]
     _=c*u+x*(D / g):=by rw [←hd]; dsimp only [u]; ring
     _=c*s'+(c*m+x)*(D / g):=by rw [←hh]; ring
 exact ⟨γ,s',hγ_mem,hk,ho,hl,hj,hm⟩
lemma Qc0 {r s t r' s' t':ℕ} {γ:SL(2,ℤ)}
  (hr:0 < r) (ht:0 < t) (hr':0 < r') (ht':0 < t')
  (hfact:!![(r:ℤ)+4*(s:ℤ),(s:ℤ); 4*(t:ℤ),(t:ℤ)] =
    γ.1*!![(r':ℤ),(s':ℤ); 0,(t':ℤ)]) (z:ℍ) :
  Qs r (s:ℤ) t hr ht • (Qk • z) =
   γ • (Qs r' (s':ℤ) t' hr' ht' • z):=by
 have ha:Qs r (s:ℤ) t hr ht*(Qk:GL (Fin 2) ℝ) =
   (γ:GL (Fin 2) ℝ)*Qs r' (s':ℤ) t' hr' ht':=by
  apply Units.ext
  have hcast:=congr_arg ((Int.castRingHom ℝ).mapMatrix) hfact
  rw [map_mul] at hcast
  have hL:((Qs r (s:ℤ) t hr ht*(Qk:GL (Fin 2) ℝ):GL (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ) =
    (Int.castRingHom ℝ).mapMatrix !![(r:ℤ)+4*(s:ℤ),(s:ℤ); 4*(t:ℤ),(t:ℤ)]:=by
   change !![(r:ℝ),(s:ℝ); 0,(t:ℝ)]*(Int.castRingHom ℝ).mapMatrix !![1,0; 4,1]=_
   ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two] <;> ring
  have hR:(((γ:GL (Fin 2) ℝ)*Qs r' (s':ℤ) t' hr' ht':GL (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ) =
    (Int.castRingHom ℝ).mapMatrix γ.1 *
      (Int.castRingHom ℝ).mapMatrix !![(r':ℤ),(s':ℤ); 0,(t':ℤ)]:=by
   change (Int.castRingHom ℝ).mapMatrix γ.1*!![(r':ℝ),(s':ℝ); 0,(t':ℝ)]=_
   congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp
  exact hL.trans (hcast.trans hR.symm)
 change Qs r (s:ℤ) t hr ht • ((Qk:GL (Fin 2) ℝ) • z) =
  (γ:GL (Fin 2) ℝ) • (Qs r' (s':ℤ) t' hr' ht' • z)
 rw [←mul_smul,ha,mul_smul]
lemma Qfu {r s t r' s' t':ℕ} {γ:SL(2,ℤ)}
  (hr':0 < r') (ht':0 < t')
  (hfact:!![(r:ℤ)+4*(s:ℤ),(s:ℤ); 4*(t:ℤ),(t:ℤ)] =
    γ.1*!![(r':ℤ),(s':ℤ); 0,(t':ℤ)]) (z:ℍ) :
  (γ 1 0:ℂ)*((Qs r' (s':ℤ) t' hr' ht' • z:ℍ):ℂ)+(γ 1 1:ℂ) =
    ((t:ℂ) / (t':ℂ))*(4*(z:ℂ)+1):=by
 have ha:4*(t:ℤ)=γ 1 0*(r':ℤ):=by
  simpa [Matrix.mul_apply,Fin.sum_univ_two] using Matrix.ext_iff.mpr hfact 1 0
 have hb:(t:ℤ)=γ 1 0*(s':ℤ)+γ 1 1*(t':ℤ):=by
  simpa [Matrix.mul_apply,Fin.sum_univ_two] using Matrix.ext_iff.mpr hfact 1 1
 have he:(γ 1 0:ℂ)*(r':ℂ)=4*(t:ℂ):=by exact_mod_cast ha.symm
 have hd:(γ 1 0:ℂ)*(s':ℂ)+(γ 1 1:ℂ)*(t':ℂ)=(t:ℂ):=by
  exact_mod_cast hb.symm
 rw [QbD]
 have hc:(t':ℂ)≠ 0:=Nat.cast_ne_zero.mpr ht'.ne'
 field_simp [hc]
 linear_combination (z:ℂ)*he+hd
lemma QjX (m:ℕ) (hm:0 < m) (n:ℕ) :
  ∑ b:Fin m,Complex.exp (2*Real.pi*Complex.I*(n:ℂ)*(b.val:ℂ) / (m:ℂ)) =
    if m∣ n then (m:ℂ) else 0:=by
 let ζ:ℂ:=Complex.exp (2*Real.pi*Complex.I*(n:ℂ) / (m:ℂ))
 have hb:(m:ℂ)≠ 0:=Nat.cast_ne_zero.mpr hm.ne'
 have hf:∀ b:Fin m,
   Complex.exp (2*Real.pi*Complex.I*(n:ℂ)*(b.val:ℂ) / (m:ℂ))=ζ^b.val:=by
  intro b
  simp only [ζ,←Complex.exp_nat_mul]; congr 1; ring
 simp_rw [hf]
 rw [Fin.sum_univ_eq_sum_range (fun b=>ζ^b) m]
 by_cases ha:m∣ n
 · obtain ⟨k,rfl⟩:=ha
   have hζ1:ζ=1:=by
    have heq:2*Real.pi*Complex.I*((m*k:ℕ):ℂ) / (m:ℂ) =
      (k:ℂ)*(2*Real.pi*Complex.I):=by push_cast; field_simp [hb]
    simp only [ζ]; rw [heq,Complex.exp_nat_mul,Complex.exp_two_pi_mul_I,one_pow]
   simp [hζ1,dvd_mul_right]
 · rw [if_neg ha]
   have hζne:ζ≠ 1:=by
    intro h1
    simp only [ζ] at h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨k,hk⟩:=h1
    have he:(2*Real.pi*Complex.I:ℂ)≠ 0 :=
     mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
    have hc:(n:ℂ)=(k:ℂ)*(m:ℂ):=by
     have h2:(n:ℂ) / (m:ℂ)=(k:ℂ):=by
      apply mul_left_cancel₀ he
      calc 2*Real.pi*Complex.I*((n:ℂ) / (m:ℂ))
        = 2*Real.pi*Complex.I*(n:ℂ) / (m:ℂ):=by ring
       _=(k:ℂ)*(2*Real.pi*Complex.I):=hk
       _=2*Real.pi*Complex.I*(k:ℂ):=by ring
     field_simp [hb] at h2; rw [mul_comm]; exact h2
    have hZ:(n:ℤ)=k*(m:ℤ):=by exact_mod_cast hc
    have hd:0≤ k:=by nlinarith
    exact ha ⟨k.toNat,by zify; rw [Int.toNat_of_nonneg hd,mul_comm]; exact hZ⟩
   have hζm:ζ^m=1:=by
    simp only [ζ]; rw [←Complex.exp_nat_mul]
    have heq:(m:ℂ)*(2*Real.pi*Complex.I*(n:ℂ) / (m:ℂ)) =
      (n:ℂ)*(2*Real.pi*Complex.I):=by field_simp [hb]
    rw [heq,Complex.exp_nat_mul,Complex.exp_two_pi_mul_I,one_pow]
   have hmul:=geom_sum_mul ζ m
   rw [hζm,sub_self] at hmul
   exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hζne)
open PowerSeries in
lemma Qkt (m:ℕ) (hm:0 < m) {f:ℍ→ ℂ} {fPS:PowerSeries ℤ}
  (hf:QM f fPS) :
  QM
   (fun z=>(m:ℂ)⁻¹*∑ b:Fin m,f (Qs 1 (b.val:ℤ) m (by norm_num) hm • z))
   (Ql m fPS):=by
 intro z
 have ha:(m:ℂ)≠ 0:=Nat.cast_ne_zero.mpr hm.ne'
 have hd:HasSum (fun n:ℕ =>
   (m:ℂ)⁻¹*∑ b:Fin m,QH fPS (Qs 1 (b.val:ℤ) m (by norm_num) hm • z) n)
   ((m:ℂ)⁻¹*∑ b:Fin m,f (Qs 1 (b.val:ℤ) m (by norm_num) hm • z)) :=
  (hasSum_sum fun b _=>(hf (Qs 1 (b.val:ℤ) m (by norm_num) hm • z)).1).mul_left _
 have hh:∀ n:ℕ,
   (m:ℂ)⁻¹*∑ b:Fin m,QH fPS (Qs 1 (b.val:ℤ) m (by norm_num) hm • z) n =
   if m∣ n then QH (Ql m fPS) z (n / m) else 0:=by
  intro n
  have h1:∀ b:Fin m,
    QH fPS (Qs 1 (b.val:ℤ) m (by norm_num) hm • z) n =
    ((coeff n fPS:ℤ):ℂ) *
      Complex.exp (2*Real.pi*Complex.I*(n:ℂ)*(z:ℂ) / (m:ℂ)) *
      Complex.exp (2*Real.pi*Complex.I*(n:ℂ)*(b.val:ℂ) / (m:ℂ)):=by
   intro b
   simp only [QH,QbD,Nat.cast_one,one_mul,Int.cast_natCast]
   conv_rhs=>rw [mul_assoc,←Complex.exp_add]
   congr 2; ring
  simp_rw [h1,←Finset.mul_sum,QjX m hm n]
  by_cases hc:m∣ n
  · obtain ⟨k,rfl⟩:=hc
    have hq:m*k / m=k:=Nat.mul_div_right k hm
    simp only [dvd_mul_right,↓reduceIte,hq,QH,Ql,coeff_mk]
    have hj:2*Real.pi*Complex.I*((m*k:ℕ):ℂ)*(z:ℂ) / (m:ℂ) =
      2*Real.pi*Complex.I*(k:ℂ)*(z:ℂ):=by push_cast; field_simp [ha]
    rw [hj]; field_simp [ha]
  · simp [hc]
 have hb:Function.Injective (fun k:ℕ=>m*k):=fun a b h=>mul_left_cancel₀ hm.ne' h
 have he:HasSum (QH (Ql m fPS) z)
   ((m:ℂ)⁻¹*∑ b:Fin m,f (Qs 1 (b.val:ℤ) m (by norm_num) hm • z)):=by
  have hi:∀ n ∉ Set.range (fun k:ℕ=>m*k),
    (if m∣ n then QH (Ql m fPS) z (n / m) else 0)=0:=fun n hn =>
   if_neg fun ⟨k,hk⟩=>hn ⟨k,hk.symm⟩
  have hcomp:=(hb.hasSum_iff hi).mpr (hd.congr_fun fun n=>(hh n).symm)
  refine hcomp.congr_fun fun k=>?_
  simp [dvd_mul_right,Nat.mul_div_right k hm]
 have hg:Summable (fun k:ℕ=>‖QH (Ql m fPS) z k‖):=by
  have h0:=(hf (Qs 1 0 m (by norm_num) hm • z)).2
  refine (h0.comp_injective hb).congr fun k=>?_
  simp only [Function.comp_def,QH,Ql,coeff_mk,QbD,
   Nat.cast_one,one_mul,Int.cast_zero,add_zero]
  congr 2; push_cast; field_simp [ha]
 exact ⟨he,hg⟩
open PowerSeries in
lemma Qjy (m:ℕ) (hm:0 < m) {f:ℍ→ ℂ} {fPS:PowerSeries ℤ}
  (hf:QM f fPS) :
  QM (fun z=>f (Qs m 0 1 hm (by norm_num) • z))
   (PowerSeries.mk fun n=>if m∣ n then coeff (n / m) fPS else 0):=by
 intro z
 let w:ℍ:=Qs m 0 1 hm (by norm_num) • z
 have hw:(w:ℂ)=(m:ℂ)*(z:ℂ):=by
  simpa [w] using QbD m 0 1 hm (by norm_num) z
 let gPS:PowerSeries ℤ :=
  PowerSeries.mk fun n=>if m∣ n then coeff (n / m) fPS else 0
 have hb:Function.Injective (fun k:ℕ=>m*k):=fun a b h=>mul_left_cancel₀ hm.ne' h
 have hc:∀ k:ℕ,QH gPS z (m*k)=QH fPS w k:=by
  intro k
  have hq:m*k / m=k:=Nat.mul_div_right k hm
  simp only [QH,gPS,coeff_mk,dvd_mul_right,↓reduceIte,hq,hw]
  congr 2; push_cast; ring
 have ha:∀ n ∉ Set.range (fun k:ℕ=>m*k),QH gPS z n=0:=by
  intro n hn
  have hd:¬ m∣ n:=fun ⟨k,hk⟩=>hn ⟨k,hk.symm⟩
  simp [QH,gPS,coeff_mk,hd]
 constructor
 · exact (hb.hasSum_iff ha).mp ((hf w).1.congr_fun hc)
 · have he:∀ n ∉ Set.range (fun k:ℕ=>m*k),‖QH gPS z n‖=0:=fun n hn=>by
    rw [ha n hn,norm_zero]
   exact ((hb.hasSum_iff he).mp
    ((hf w).2.hasSum.congr_fun fun k=>by simp [hc])).summable
def Q3 (p k:ℕ) (hp:0 < p) (chi_p:ℤ) (f:ℍ→ ℂ) (z:ℍ):ℂ :=
 (p:ℂ)⁻¹*∑ b:Fin p,f (Qs 1 (b.val:ℤ) p (by norm_num) hp • z) +
   (chi_p:ℂ)*(p:ℂ)^(k - 1)*f (Qs p 0 1 hp (by norm_num) • z)
lemma Qkp (p k:ℕ) (hp:0 < p) (chi_p:ℤ) (f:ℍ→ ℂ)
  (hfT:∀ w:ℍ,f (Qt • w)=f w) (z:ℍ) :
  Q3 p k hp chi_p f (Qt • z)=Q3 p k hp chi_p f z:=by
 have ha:((Qt • z:ℍ):ℂ)=(z:ℂ)+1:=by
  change ((ModularGroup.T • z:ℍ):ℂ)=(z:ℂ)+1
  rw [UpperHalfPlane.modular_T_smul,UpperHalfPlane.coe_vadd]; push_cast; ring
 have hd:∀ n:ℕ,∀ w:ℍ,f ((Qt^(n:ℤ)) • w)=f w:=by
  intro n
  induction n with
  | zero=>intro w; simp
  | succ n ih =>
    intro w
    rw [Nat.cast_succ,_root_.zpow_add,zpow_one,mul_smul,ih,hfT]
 simp only [Q3]
 congr 1
 · congr 1
   let σ:Fin p ≃ Fin p :=
    { toFun:=fun b=>if h:b.val+1 < p then ⟨b.val+1,h⟩ else ⟨0,hp⟩
      invFun:=fun b=>if h:b.val=0 then ⟨p - 1,by omega⟩ else ⟨b.val - 1,by omega⟩
      left_inv:=fun b=>by
       ext; dsimp only; by_cases h:b.val+1 < p
       · simp [h]
       · simp [h]; omega
      right_inv:=fun b=>by
       ext; dsimp only
       by_cases h:b.val=0 <;> simp [h] <;> split_ifs <;> (try simp) <;> omega }
   refine Fintype.sum_equiv σ _ _ fun b=>?_
   by_cases hb:b.val+1 < p
   · have hσ:(σ b).val=b.val+1:=by simp [σ,hb]
     congr 1; ext
     rw [QbD,QbD,ha,hσ]
     push_cast; ring
   · have hf:b.val+1=p:=by omega
     have hσ:(σ b).val=0:=by simp [σ,hb]
     have heq:Qs 1 (b.val:ℤ) p (by norm_num) hp • (Qt • z) =
       Qt • (Qs 1 ((σ b).val:ℤ) p (by norm_num) hp • z):=by
      ext
      have he:((Qt • (Qs 1 ((σ b).val:ℤ) p (by norm_num) hp • z):ℍ):ℂ) =
        ((Qs 1 ((σ b).val:ℤ) p (by norm_num) hp • z:ℍ):ℂ)+1:=by
       change ((ModularGroup.T • _:ℍ):ℂ)=_
       rw [UpperHalfPlane.modular_T_smul,UpperHalfPlane.coe_vadd]; push_cast; ring
      rw [he,QbD,QbD,ha,hσ]
      have hg:(p:ℂ)≠ 0:=Nat.cast_ne_zero.mpr hp.ne'
      have hh:(b.val:ℂ)+1=(p:ℂ):=by exact_mod_cast hf
      push_cast; field_simp [hg]; linear_combination hh
     rw [heq,hfT]
 · congr 1
   have heq:Qs p 0 1 hp (by norm_num) • (Qt • z) =
     (Qt^(p:ℤ)) • (Qs p 0 1 hp (by norm_num) • z):=by
    ext
    have hc:(((Qt^(p:ℤ)) • (Qs p 0 1 hp (by norm_num) • z):ℍ):ℂ) =
      (p:ℂ)+((Qs p 0 1 hp (by norm_num) • z:ℍ):ℂ):=by
     change (((ModularGroup.T^(p:ℤ)) • _:ℍ):ℂ)=_
     rw [UpperHalfPlane.modular_T_zpow_smul,UpperHalfPlane.coe_vadd]; norm_cast
    rw [hc,QbD,QbD,ha]; ring
   rw [heq,hd]
lemma Qjn {a:ℤ} (h:a % 2=1):Int.gcd a 4=1:=by
 have hb:¬ 2∣ Int.gcd a 4:=fun ⟨t,ht⟩=>by
  have:(2:ℤ)∣ a:=dvd_trans ⟨(t:ℤ),by exact_mod_cast ht⟩ (Int.gcd_dvd_left a 4)
  omega
 have ha:Int.gcd a 4∣ 4:=by exact_mod_cast Int.gcd_dvd_right a 4
 have hc:Int.gcd a 4≤ 4:=Nat.le_of_dvd (by norm_num) ha
 interval_cases g:Int.gcd a 4 <;> simp_all
open Finset CongruenceSubgroup in
lemma QjQ (p k:ℕ) (hp:Nat.Prime p) (hp2:p≠ 2) (hk:1≤ k)
  (twist:Bool) (f:ℍ→ ℂ)
  (hf:∀ γ∈ Gamma0 4,∀ w:ℍ,
    f (γ • w)=(if twist then QU γ else 1) *
      ((γ 1 0:ℂ)*(w:ℂ)+(γ 1 1:ℂ))^k*f w) (z:ℍ) :
  let chi_p:ℤ:=if twist then Qx (p:ℤ) else 1
  Q3 p k hp.pos chi_p f (Qk • z) =
   (if twist then QU Qk else 1)*(4*(z:ℂ)+1)^k *
     Q3 p k hp.pos chi_p f z:=by
 intro chi_p
 have hd:(0:ℤ) < (p:ℤ):=Nat.cast_pos.mpr hp.pos
 have hS:p % 2=1:=hp.eq_two_or_odd.resolve_left hp2
 have hq:(p:ℂ)≠ 0:=Nat.cast_ne_zero.mpr hp.ne_zero
 let Idx:=Fin p ⊕ Unit
 let matR:Idx→ ℕ:=fun x=>match x with | Sum.inl _=>1 | Sum.inr ()=>p
 let matS:Idx→ ℕ:=fun x=>match x with | Sum.inl b=>b.val | Sum.inr ()=>0
 let matT:Idx→ ℕ:=fun x=>match x with | Sum.inl _=>p | Sum.inr ()=>1
 have hu:∀ x:Idx,0 < matR x:=fun x=>by cases x <;> [norm_num; exact hp.pos]
 have hn:∀ x:Idx,0 < matT x:=fun x=>by cases x <;> [exact hp.pos; norm_num]
 let wt:Idx→ ℂ:=fun x =>
  match x with
  | Sum.inl _=>(p:ℂ)⁻¹
  | Sum.inr ()=>(chi_p:ℂ)*(p:ℂ)^(k - 1)
 let term:Idx→ ℍ→ ℂ:=fun x w =>
  wt x*f (Qs (matR x) (matS x:ℤ) (matT x) (hu x) (hn x) • w)
 have hz:∀ w:ℍ,Q3 p k hp.pos chi_p f w=∑ x:Idx,term x w:=by
  intro w
  rw [Fintype.sum_sum_type]
  simp [Q3,term,wt,matR,matS,matT,mul_sum]
 have hP:∀ x:Idx,∃ (y:Idx) (γ:SL(2,ℤ)),
   γ∈ Gamma0 4 ∧
   !![(matR x:ℤ)+4*(matS x:ℤ),(matS x:ℤ); 4*(matT x:ℤ),(matT x:ℤ)] =
    γ.1*!![(matR y:ℤ),(matS y:ℤ); 0,(matT y:ℤ)] ∧
   term x (Qk • z) =
    (if twist then QU Qk else 1)*(4*(z:ℂ)+1)^k*term y z:=by
  intro x
  cases x with
  | inl b =>
    by_cases hi:(p:ℤ)∣ (1+4*(b.val:ℤ))
    · have hc:Int.gcd ((1+4*(b.val:ℤ)) / (p:ℤ)) (4*((p:ℤ) / (p:ℤ)))=1:=by
       rw [Int.ediv_self hd.ne',mul_one]
       refine Qjn ?_
       have hmul:=Int.mul_ediv_cancel' hi
       by_contra h
       have h0:((1+4*(b.val:ℤ)) / (p:ℤ)) % 2=0:=by omega
       have:((p:ℤ)*((1+4*(b.val:ℤ)) / (p:ℤ))) % 2=0:=by
        rw [Int.mul_emod,h0]; norm_num
       rw [hmul] at this; omega
      obtain ⟨γ,s',hγ,hm,hg,_,hb,ha⟩ :=
       Qdm (p:=1+4*(b.val:ℤ)) (q:=(b.val:ℤ))
        (r:=(p:ℤ)) (s:=(p:ℤ)) (g:=(p:ℤ)) (D:=(p:ℤ))
        hd hd dvd_rfl hi dvd_rfl (by ring) hc
      have hy:(p:ℤ) / (p:ℤ)=1:=Int.ediv_self hd.ne'
      have hN:s'=0:=by rw [hy] at hg; omega
      rw [hy,hN] at ha; rw [hy] at hb
      have hγ11:γ 1 1=(p:ℤ):=by
       simpa [Matrix.mul_apply,Fin.sum_univ_two] using (Matrix.ext_iff.mpr ha 1 1).symm
      refine ⟨Sum.inr (),γ,hγ,ha,?_⟩
      simp only [term,wt,matR,matS,matT]
      rw [Qc0 (by norm_num) hp.pos hp.pos (by norm_num) ha z,
       hf γ hγ _,Qfu hp.pos (by norm_num) ha z]
      have hj:(if twist then QU γ else 1) =
        (if twist then QU Qk else 1)*(chi_p:ℂ):=by
       cases twist
       · simp [chi_p]
       · simp [QU,Qk,chi_p,hb,hγ11,Qx]
      rw [hj,Nat.cast_one,div_one,mul_pow]
      have hw:(p:ℂ)⁻¹*(p:ℂ)^k=(p:ℂ)^(k - 1):=by
       have hv:k=(k - 1)+1:=by omega
       conv_lhs=>rw [hv,pow_succ]
       field_simp [hq]
      linear_combination
       (if twist then QU Qk else 1)*(chi_p:ℂ)*(4*(z:ℂ)+1)^k *
         f (Qs p 0 1 hp.pos (by norm_num) • z)*hw
    · have hc:Int.gcd ((1+4*(b.val:ℤ)) / 1) (4*((p:ℤ) / 1))=1:=by
       simp only [Int.ediv_one]
       have h1:Int.gcd (1+4*(b.val:ℤ)) (4*(p:ℤ))∣ (4*p):=by
        exact_mod_cast Int.gcd_dvd_right (1+4*(b.val:ℤ)) (4*(p:ℤ))
       have hQ:¬ 2∣ Int.gcd (1+4*(b.val:ℤ)) (4*(p:ℤ)):=by
        intro ⟨t,ht⟩
        have hT:(2:ℤ)∣ 1+4*(b.val:ℤ) :=
         dvd_trans ⟨(t:ℤ),by exact_mod_cast ht⟩ (Int.gcd_dvd_left (1+4*(b.val:ℤ)) (4*(p:ℤ)))
        omega
       have hE:¬ p∣ Int.gcd (1+4*(b.val:ℤ)) (4*(p:ℤ)):=by
        intro ⟨t,ht⟩
        exact hi (dvd_trans ⟨(t:ℤ),by exact_mod_cast ht⟩ (Int.gcd_dvd_left (1+4*(b.val:ℤ)) (4*(p:ℤ))))
       have hM:Nat.Coprime (Int.gcd (1+4*(b.val:ℤ)) (4*(p:ℤ))) 4:=by
        rw [show (4:ℕ)=2^2 by norm_num]
        exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hQ |>.symm.pow_right 2
       have hR:Int.gcd (1+4*(b.val:ℤ)) (4*(p:ℤ))∣ p :=
        hM.dvd_of_dvd_mul_left h1
       rcases hp.eq_one_or_self_of_dvd _ hR with h | h
       · exact h
       · rw [h] at hE; exact absurd dvd_rfl hE
      obtain ⟨γ,s',hγ,hm,hg,hl,hb,ha⟩ :=
       Qdm (p:=1+4*(b.val:ℤ)) (q:=(b.val:ℤ))
        (r:=(p:ℤ)) (s:=(p:ℤ)) (g:=1) (D:=(p:ℤ))
        hd (by norm_num) (one_dvd _) (one_dvd _) (one_dvd _) (by ring) hc
      simp only [Int.ediv_one] at hg hl hb ha
      let b':Fin p:=⟨s'.toNat,by omega⟩
      have ho:(b'.val:ℤ)=s':=Int.toNat_of_nonneg hm
      rw [←ho] at ha
      have hγ11_mod4:γ 1 1 % 4=1:=by
       have hD:(1+4*(b.val:ℤ))*γ 1 1 - γ 0 1*(4*(p:ℤ))=1:=by
        have:=γ.2; rw [Matrix.det_fin_two,hl,hb] at this; exact this
       have:γ 1 1=1 - 4*((b.val:ℤ)*γ 1 1 - γ 0 1*(p:ℤ)):=by linarith
       omega
      refine ⟨Sum.inl b',γ,hγ,ha,?_⟩
      simp only [term,wt,matR,matS,matT]
      rw [Qc0 (by norm_num) hp.pos (by norm_num) hp.pos ha z,
       hf γ hγ _,Qfu (by norm_num) hp.pos ha z]
      have hj:(if twist then QU γ else 1) =
        (if twist then QU Qk else 1):=by
       cases twist
       · rfl
       · simp only [QU,Qk,Qx,hb,hγ11_mod4,↓reduceIte]
         have hK:(4*(p:ℤ)) / 4=(p:ℤ):=by omega
         have hI:(p:ℤ) % 2≠ 0:=by omega
         simp [hK,hI]
      rw [hj,div_self hq,one_mul]; ring
  | inr u =>
    cases u
    have hc:Int.gcd ((p:ℤ) / 1) (4*((1:ℤ) / 1))=1:=by
     simp only [Int.ediv_one,mul_one]; exact Qjn (by omega)
    obtain ⟨γ,s',hγ,hm,hg,hl,hb,ha⟩ :=
     Qdm (p:=(p:ℤ)) (q:=0)
      (r:=1) (s:=1) (g:=1) (D:=(p:ℤ))
      hd (by norm_num) (one_dvd _) (one_dvd _) (one_dvd _) (by ring) hc
    simp only [Int.ediv_one,mul_one] at hg hl hb ha
    let b':Fin p:=⟨s'.toNat,by omega⟩
    have ho:(b'.val:ℤ)=s':=Int.toNat_of_nonneg hm
    rw [←ho] at ha
    have hγ11_mod4:γ 1 1 % 4=(p:ℤ) % 4:=by
     have hD:γ 0 0*γ 1 1 - γ 0 1*γ 1 0=1:=by
      have:=γ.2; rw [Matrix.det_fin_two] at this; exact this
     rw [hl,hb] at hD
     have h1:((p:ℤ)*γ 1 1) % 4=1:=by
      have:(p:ℤ)*γ 1 1=1+4*γ 0 1:=by linarith
      omega
     have hh:(p:ℤ) % 4=1∨ (p:ℤ) % 4=3:=by omega
     have he:γ 1 1 % 4=1∨ γ 1 1 % 4=3:=by
      have:=QcG hγ; omega
     rcases hh with hh | hh <;> rcases he with he | he
     · omega
     · rw [Int.mul_emod,hh,he] at h1; norm_num at h1
     · rw [Int.mul_emod,hh,he] at h1; norm_num at h1
     · omega
    have hx:!![(p:ℤ)+4*(0:ℤ),(0:ℤ); 4*(1:ℤ),(1:ℤ)] =
      γ.1*!![(1:ℤ),(b'.val:ℤ); 0,(p:ℤ)]:=by simpa using ha
    refine ⟨Sum.inl b',γ,hγ,hx,?_⟩
    simp only [term,wt,matR,matS,matT]
    rw [Qc0 hp.pos (by norm_num) (by norm_num) hp.pos hx z,
     hf γ hγ _,Qfu (by norm_num) hp.pos hx z]
    have hj:(chi_p:ℂ)*(if twist then QU γ else 1) =
      (if twist then QU Qk else 1):=by
     cases twist
     · simp [chi_p]
     · simp [QU,Qk,chi_p,Qx,hb,hγ11_mod4]
       split_ifs <;> norm_num
    have hw:(p:ℂ)^(k - 1)*((1:ℂ) / (p:ℂ))^k=(p:ℂ)⁻¹:=by
     have hv:k=(k - 1)+1:=by omega
     rw [one_div,inv_pow,show (p:ℂ)^k=(p:ℂ)^(k - 1)*(p:ℂ) by
      conv_lhs=>rw [hv,pow_succ]]
     field_simp [hq]
    rw [mul_pow,Nat.cast_one]
    calc _=((chi_p:ℂ)*(if twist then QU γ else 1)) *
          ((p:ℂ)^(k - 1)*((1:ℂ) / (p:ℂ))^k) *
          (4*(z:ℂ)+1)^k*f (Qs 1 (b'.val:ℤ) p Nat.one_pos hp.pos • z):=by ring
     _=_:=by rw [hj,hw]; ring
 choose φ γφ hγφ_mem hγφ_fact hγφ_term using hP
 have hL:Function.Injective φ:=by
  intro x1 x2 hφ
  have hB:∀ x:Idx,
    !![(matR x:ℤ)+4*(matS x:ℤ),(matS x:ℤ); 4*(matT x:ℤ),(matT x:ℤ)] =
    !![(matR x:ℤ),(matS x:ℤ); 0,(matT x:ℤ)]*Qk.1:=by
   intro x
   change _=_*!![1,0; 4,1]
   rw [Matrix.mul_fin_two]
   ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  have h1:=(hB x1).symm.trans (hγφ_fact x1)
  have h2:=(hB x2).symm.trans (hγφ_fact x2)
  rw [hφ] at h1
  have hG:!![(matR x1:ℤ),(matS x1:ℤ); 0,(matT x1:ℤ)] =
    ((γφ x1*(γφ x2)⁻¹:SL(2,ℤ)).1) *
      !![(matR x2:ℤ),(matS x2:ℤ); 0,(matT x2:ℤ)]:=by
   have hO:Qk.1*(Qk⁻¹).1=1:=congr_arg Subtype.val (mul_inv_cancel Qk)
   have hγi:((γφ x2)⁻¹).1*(γφ x2).1=1:=congr_arg Subtype.val (inv_mul_cancel (γφ x2))
   have hH:!![(matR x1:ℤ),(matS x1:ℤ); 0,(matT x1:ℤ)]*Qk.1 =
     (γφ x1).1*((γφ x2)⁻¹).1*(!![(matR x2:ℤ),(matS x2:ℤ); 0,(matT x2:ℤ)]*Qk.1):=by
    rw [h2,mul_assoc ((γφ x1).1),←mul_assoc (((γφ x2)⁻¹).1),hγi,one_mul,h1]
   have hA:=congr_arg (· * (Qk⁻¹).1) hH
   simp only [mul_assoc,hO,mul_one] at hA
   simpa [SpecialLinearGroup.coe_mul,mul_assoc] using hA
  have hF:∀ x:Idx,(matS x:ℤ) < (matT x:ℤ):=fun x=>by
   cases x with
   | inl b=>exact_mod_cast b.isLt
   | inr u=>cases u; norm_num
  have hC:∀ x:Idx,(matR x:ℤ)*(matT x:ℤ)=(p:ℤ):=fun x=>by
   cases x <;> simp [matR,matT]
  obtain ⟨hr,hs,_⟩:=Qjz (by exact_mod_cast hu x1) (by exact_mod_cast hn x1)
   (by exact_mod_cast hu x2) (by exact_mod_cast hn x2)
   (Nat.cast_nonneg _) (hF x1) (Nat.cast_nonneg _) (hF x2)
   ((hC x1).trans (hC x2).symm) hG
  cases x1 with
  | inl b1 =>
    cases x2 with
    | inl b2=>congr 1; ext; exact_mod_cast hs
    | inr u2=>simp [matR] at hr; have:=hp.one_lt; omega
  | inr u1 =>
    cases x2 with
    | inl b2=>simp [matR] at hr; have:=hp.one_lt; omega
    | inr u2=>cases u1; cases u2; rfl
 have hJ:Function.Bijective φ:=Finite.injective_iff_bijective.mp hL
 rw [hz (Qk • z),hz z,mul_sum]
 calc ∑ x:Idx,term x (Qk • z)
   = ∑ x:Idx,(if twist then QU Qk else 1)*(4*(z:ℂ)+1)^k*term (φ x) z :=
     sum_congr rfl fun x _=>hγφ_term x
  _=∑ y:Idx,(if twist then QU Qk else 1)*(4*(z:ℂ)+1)^k*term y z :=
      Fintype.sum_bijective φ hJ _ _ fun _=>rfl
lemma QiI (p k:ℕ) (hp:0 < p) (chi_p:ℤ) {f:ℍ→ ℂ} (hf:MDiff f) :
  MDiff (Q3 p k hp chi_p f):=by
 have h1:MDiff (fun z=>(p:ℂ)⁻¹ *
   ∑ b:Fin p,f (Qs 1 (b.val:ℤ) p (by norm_num) hp • z)) :=
  MDifferentiable.mul (fun _=>mdifferentiableAt_const)
   (QdR Finset.univ fun (b:Fin p) _ =>
     Qen hf 1 (b.val:ℤ) p (by norm_num) hp)
 have h2:MDiff (fun z=>(chi_p:ℂ)*(p:ℂ)^(k - 1) *
   f (Qs p 0 1 hp (by norm_num) • z)) :=
  MDifferentiable.mul (fun _=>mdifferentiableAt_const)
   (Qen hf p 0 1 hp (by norm_num))
 exact h1.add h2
lemma QjW (p k:ℕ) (hp:0 < p) (chi_p:ℤ) {f:ℍ→ ℂ} {w:ℝ}
  (hf:Qz f w):Qz (Q3 p k hp chi_p f) w:=by
 have hsum:Qz
   (fun z=>∑ b:Fin p,f (Qs 1 (b.val:ℤ) p Nat.one_pos hp • z)) w :=
  Qz.sum (f:=fun (b:Fin p) z=>f (Qs 1 (b.val:ℤ) p Nat.one_pos hp • z))
   Finset.univ fun b _=>Qz.comp_upperTri hf 1 (b.val:ℤ) p Nat.one_pos hp
 have h1:Qz (fun z=>(p:ℂ)⁻¹ *
   ∑ b:Fin p,f (Qs 1 (b.val:ℤ) p Nat.one_pos hp • z)) w :=
  Qz.const_mul ((p:ℂ)⁻¹) hsum
 have h2:Qz (fun z=>(chi_p:ℂ)*(p:ℂ)^(k - 1) *
   f (Qs p 0 1 hp Nat.one_pos • z)) w :=
  Qz.const_mul ((chi_p:ℂ)*(p:ℂ)^(k - 1))
   (Qz.comp_upperTri hf p 0 1 hp Nat.one_pos)
 exact Qz.add h1 h2
open PowerSeries in
lemma Qj1 (p k:ℕ) (hp:0 < p) (chi_p:ℤ) {f:ℍ→ ℂ} {fPS:PowerSeries ℤ}
  (hf:QM f fPS) :
  QM (Q3 p k hp chi_p f)
   (PowerSeries.mk fun n =>
     coeff (p*n) fPS +
      if p∣ n then chi_p*(p:ℤ)^(k - 1)*coeff (n / p) fPS else 0):=by
 have hsum:=(Qkt p hp hf).add
  ((Qjy p hp hf).smul_int (chi_p*(p:ℤ)^(k - 1)))
 have ha:(fun z =>
   (p:ℂ)⁻¹*∑ b:Fin p,f (Qs 1 (b.val:ℤ) p (by norm_num) hp • z) +
     ((chi_p*(p:ℤ)^(k - 1):ℤ):ℂ)*f (Qs p 0 1 hp (by norm_num) • z)) =
   Q3 p k hp chi_p f:=by
  ext z; simp [Q3]
 have hb:Ql p fPS+C (chi_p*(p:ℤ)^(k - 1)) *
   (PowerSeries.mk fun n=>if p∣ n then coeff (n / p) fPS else 0) =
   PowerSeries.mk fun n =>
    coeff (p*n) fPS +
     if p∣ n then chi_p*(p:ℤ)^(k - 1)*coeff (n / p) fPS else 0:=by
  ext n; simp only [map_add,Ql,coeff_mk,coeff_C_mul]
  split_ifs <;> ring
 rwa [ha,hb] at hsum
open PowerSeries CongruenceSubgroup in
theorem Qia :
  ∃ f:ModularForm (Gamma0 4) (8:ℤ),Qu f Qcq:=by
 let f16:ℍ→ ℂ:=fun z=>Qn z^16
 let gH:ℍ→ ℂ:=Q3 17 8 (by norm_num) 1 f16
 have ha:∀ γ∈ Gamma0 4,∀ w:ℍ,
   f16 (γ • w)=(if false then QU γ else 1) *
    ((γ 1 0:ℂ)*(w:ℂ)+(γ 1 1:ℂ))^(8:ℕ)*f16 w:=by
  intro γ hγ w
  simp only [f16,Bool.false_eq_true,↓reduceIte,one_mul]
  rw [show (16:ℕ)=4*4 by rfl,pow_mul,QfB γ hγ w,mul_pow,
   ←pow_mul,←pow_mul]
 have hc:∀ w:ℍ,f16 (Qt • w)=f16 w:=fun w=>by
  have h:=ha Qt Qcl w
  simp [Qt,ModularGroup.T] at h; exact h
 have hh:gH ∣[(8:ℤ)] (-1:SL(2,ℤ))=gH:=by
  ext z; rw [ModularForm.slash_action_eq'_iff]; simp; norm_num
 have hT:gH ∣[(8:ℤ)] Qt=gH:=by
  ext z; rw [ModularForm.slash_action_eq'_iff]
  simpa [Qt,ModularGroup.T] using Qkp 17 8 (by norm_num) 1 f16 hc z
 have hV:gH ∣[(8:ℤ)] Qk=gH:=by
  ext z; rw [ModularForm.slash_action_eq'_iff]
  have hv:=QjQ 17 8 (by norm_num) (by norm_num) (by norm_num) false f16 ha z
  have hg:Qk 1 0=4:=rfl
  have he:Qk 1 1=1:=rfl
  simp only [Bool.false_eq_true,↓reduceIte,one_mul] at hv
  rw [hg,he]; simpa [gH] using hv
 have hd:MDiff gH:=QiI 17 8 (by norm_num) 1 (Qb7 Qd6 16)
 have hb:Qz gH (8:ℝ) :=
  QjW 17 8 (by norm_num) 1 (by convert Qdb.pow 16 using 1; norm_num)
 obtain ⟨F,hF⟩:=QeX (8:ℤ) (by norm_num) gH hh hT hV hd hb
 refine ⟨F,?_⟩
 rw [hF]
 have hq:=Qj1 17 8 (by norm_num) 1 (Qd3.pow 16)
 have hf:(PowerSeries.mk fun n =>
   coeff (17*n) (Qf^16) +
    if 17∣ n then (1:ℤ)*((17:ℕ):ℤ)^(8 - 1)*coeff (n / 17) (Qf^16)
    else 0)=Qcq:=by
  ext n; simp only [Qcq,coeff_mk,Nat.cast_ofNat]; split_ifs <;> ring
 rw [hf] at hq
 exact hq.toHasIntQExp
open PowerSeries CongruenceSubgroup in
theorem Qg8 :
  ∃ f:ModularForm (Gamma0 4) (12:ℤ),
    Qu f (Qb0*Qf^2):=by
 let f22:ℍ→ ℂ:=fun z=>Qn z^22
 let t23:ℍ→ ℂ:=Q3 23 11 (by norm_num) (-1) f22
 let gH:ℍ→ ℂ:=fun z=>t23 z*Qn z^2
 have ha:∀ γ∈ Gamma0 4,∀ w:ℍ,
   f22 (γ • w)=(if true then QU γ else 1) *
    ((γ 1 0:ℂ)*(w:ℂ)+(γ 1 1:ℂ))^(11:ℕ)*f22 w:=by
  intro γ hγ w
  simp only [f22,↓reduceIte]
  have hj:QU γ^11=QU γ:=by
   rw [show (11:ℕ)=2*5+1 by rfl,pow_succ,pow_mul,Qhr,one_pow,one_mul]
  rw [show (22:ℕ)=2*11 by rfl,pow_mul,Qfp γ hγ w,mul_pow,mul_pow,
   hj,←pow_mul]
 have hf:∀ w:ℍ,f22 (Qt • w)=f22 w:=fun w=>by
  have h:=ha Qt Qcl w
  simp [Qt,ModularGroup.T,QU,Qx] at h; exact h
 have hk:∀ w:ℍ,Qn (Qt • w)^2=Qn w^2:=fun w=>by
  have h:=Qfp Qt Qcl w
  simp [Qt,ModularGroup.T,QU,Qx] at h; exact h
 have hm:gH ∣[(12:ℤ)] (-1:SL(2,ℤ))=gH:=by
  ext z; rw [ModularForm.slash_action_eq'_iff]; simp; norm_num
 have hT:gH ∣[(12:ℤ)] Qt=gH:=by
  ext z; rw [ModularForm.slash_action_eq'_iff]
  simp only [gH,t23,Qt,ModularGroup.T]
  have h1:=Qkp 23 11 (by norm_num) (-1) f22 hf z
  have h2:=hk z
  simp only [Qt,ModularGroup.T] at h1 h2
  simp [h1,h2]
 have hV:gH ∣[(12:ℤ)] Qk=gH:=by
  ext z; rw [ModularForm.slash_action_eq'_iff]
  have hv:=QjQ 23 11 (by norm_num) (by norm_num) (by norm_num) true f22 ha z
  have he:Qx ((23:ℕ):ℤ) = -1:=by simp [Qx]
  simp only [↓reduceIte,he] at hv
  have hb:=Qfp Qk QcK z
  have hl:Qk 1 0=4:=rfl
  have hh:Qk 1 1=1:=rfl
  rw [hl,hh] at hb ⊢
  simp only [gH,t23]
  rw [hv,hb]
  have hd:QU Qk*QU Qk=1:=by
   rw [←sq]; exact Qhr Qk
  push_cast
  rw [zpow_ofNat]
  linear_combination (4*(z:ℂ)+1)^12 *
   (Q3 23 11 (by norm_num) (-1) f22 z*Qn z^2)*hd
 have hg:MDiff gH :=
  (QiI 23 11 (by norm_num) (-1) (Qb7 Qd6 22)).mul (Qb7 Qd6 2)
 have hc:Qz gH (12:ℝ):=by
  have h1:Qz t23 (11:ℝ) :=
   QjW 23 11 (by norm_num) (-1)
    (by convert Qdb.pow 22 using 1; norm_num)
  have h2:Qz (fun z=>Qn z^2) (1:ℝ):=by
   convert Qdb.pow 2 using 1; norm_num
  convert h1.mul h2 using 1; norm_num
 obtain ⟨F,hF⟩:=QeX (12:ℤ) (by norm_num) gH hm hT hV hg hc
 refine ⟨F,?_⟩
 rw [hF]
 have hq:=Qj1 23 11 (by norm_num) (-1) (Qd3.pow 22)
 have hi:(PowerSeries.mk fun n =>
   coeff (23*n) (Qf^22) +
    if 23∣ n then (-1:ℤ)*((23:ℕ):ℤ)^(11 - 1)*coeff (n / 23) (Qf^22)
    else 0)=Qb0:=by
  ext n; simp only [Qb0,coeff_mk,Nat.cast_ofNat]; split_ifs <;> ring
 rw [hi] at hq
 exact (hq.mul (Qd3.pow 2)).toHasIntQExp
def Qbj (ℓ:ℕ):ℂ :=
 ∑ b∈ Finset.Ico 1 ℓ,
   (jacobiSym (b:ℤ) ℓ:ℂ)*Complex.exp (2*Real.pi*Complex.I*(b:ℂ) / (ℓ:ℂ))
open Finset in
lemma Qkk {ℓ:ℕ} (hℓ:ℓ=11∨ ℓ=13∨ ℓ=17) :
  ∑ b∈ Ico 1 ℓ,jacobiSym (b:ℤ) ℓ=0:=by
 rcases hℓ with rfl | rfl | rfl <;>
  (rw [sum_Ico_eq_sum_range]; norm_num [sum_range_succ])
open Finset in
lemma QnJ {ℓ:ℕ} (hℓ:ℓ=11∨ ℓ=13∨ ℓ=17) :
  Qbj ℓ^2=(Qx (ℓ:ℤ):ℂ)*(ℓ:ℂ):=by
 have hp:Nat.Prime ℓ:=by rcases hℓ with rfl | rfl | rfl <;> decide
 have:Fact (Nat.Prime ℓ):=⟨hp⟩
 have hℓ0:(ℓ:ℂ)≠ 0:=Nat.cast_ne_zero.mpr hp.ne_zero
 have hB:Odd ℓ:=by rcases hℓ with rfl | rfl | rfl <;> decide
 let ζ:ZMod ℓ→ ℂ:=fun x =>
  Complex.exp (2*Real.pi*Complex.I*(x.val:ℂ) / (ℓ:ℂ))
 have hζ_add:∀ x y:ZMod ℓ,ζ (x+y)=ζ x*ζ y:=by
  intro x y
  simp only [ζ,←Complex.exp_add]
  have hD:((x+y).val:ℕ)=(x.val+y.val) % ℓ:=ZMod.val_add x y
  have hy:(x.val+y.val:ℕ)=ℓ*((x.val+y.val) / ℓ)+(x+y).val:=by
   rw [hD]; exact (Nat.div_add_mod _ _).symm
  have hC:((x.val:ℂ)+(y.val:ℂ)) =
    (ℓ:ℂ)*(((x.val+y.val) / ℓ:ℕ):ℂ)+((x+y).val:ℂ):=by exact_mod_cast hy
  have ho:2*Real.pi*Complex.I*(x.val:ℂ) / (ℓ:ℂ) +
    2*Real.pi*Complex.I*(y.val:ℂ) / (ℓ:ℂ) =
    2*Real.pi*Complex.I*((x+y).val:ℂ) / (ℓ:ℂ) +
    (((x.val+y.val) / ℓ:ℕ):ℂ)*(2*Real.pi*Complex.I):=by
   field_simp [hℓ0]; rw [hC]; ring
  rw [ho,Complex.exp_add,Complex.exp_nat_mul,Complex.exp_two_pi_mul_I,one_pow,mul_one]
 let χ:ZMod ℓ→ ℤ:=fun x=>jacobiSym (x.val:ℤ) ℓ
 have hχ_mul:∀ x y:ZMod ℓ,χ (x*y)=χ x*χ y:=by
  intro x y
  simp only [χ,ZMod.val_mul]
  rw [←jacobiSym.mul_left]
  apply jacobiSym.mod_left'
  exact_mod_cast Nat.mod_modEq (x.val*y.val) ℓ
 have hχ_sq:∀ x:ZMod ℓ,x≠ 0→ χ x*χ x=1:=by
  intro x hx
  rw [←sq]
  apply jacobiSym.sq_one
  have h1:0 < x.val:=Nat.pos_of_ne_zero (fun h=>hx ((ZMod.val_eq_zero x).mp h))
  have h2:x.val < ℓ:=x.val_lt
  have hw:Nat.Coprime x.val ℓ :=
   (hp.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt h1 h2) |>.symm
  exact_mod_cast hw
 have hm:Qbj ℓ=∑ x:ZMod ℓ,(χ x:ℂ)*ζ x:=by
  have h0:(χ (0:ZMod ℓ):ℂ)*ζ 0=0:=by
   simp only [χ,ZMod.val_zero,Nat.cast_zero]
   rw [jacobiSym.zero_left hp.one_lt]; simp
  rw [←add_sum_erase _ _ (mem_univ (0:ZMod ℓ)),h0,zero_add]
  unfold Qbj
  refine sum_bij (fun b _=>(b:ZMod ℓ)) ?_ ?_ ?_ ?_
  · intro b hb
    simp only [mem_Ico] at hb
    simp only [mem_erase,mem_univ,and_true]
    intro hh
    have:=(ZMod.natCast_eq_zero_iff b ℓ).mp hh
    exact Nat.not_dvd_of_pos_of_lt (by omega) hb.2 this
  · intro b1 hd b2 hc h
    simp only [mem_Ico] at hd hc
    have h1:=congr_arg ZMod.val h
    rwa [ZMod.val_natCast_of_lt hd.2,ZMod.val_natCast_of_lt hc.2] at h1
  · intro x hx
    simp only [mem_erase,mem_univ,and_true] at hx
    refine ⟨x.val,mem_Ico.mpr ⟨Nat.pos_of_ne_zero (fun h=>hx ((ZMod.val_eq_zero x).mp h)),
     x.val_lt⟩,ZMod.natCast_zmod_val x⟩
  · intro b hb
    simp only [mem_Ico] at hb
    simp only [χ,ζ,ZMod.val_natCast_of_lt hb.2]
 have heχ:∑ x:ZMod ℓ,(χ x:ℂ)=0:=by
  have h0:(χ (0:ZMod ℓ):ℂ)=0:=by
   simp only [χ,ZMod.val_zero,Nat.cast_zero]; rw [jacobiSym.zero_left hp.one_lt]; simp
  rw [←add_sum_erase _ _ (mem_univ (0:ZMod ℓ)),h0,zero_add]
  have heq:∑ x∈ univ.erase (0:ZMod ℓ),(χ x:ℂ) =
    ((∑ b∈ Ico 1 ℓ,jacobiSym (b:ℤ) ℓ:ℤ):ℂ):=by
   rw [Int.cast_sum]
   symm
   refine sum_bij (fun b _=>(b:ZMod ℓ)) ?_ ?_ ?_ ?_
   · intro b hb
     simp only [mem_Ico] at hb
     simp only [mem_erase,mem_univ,and_true]
     intro hh
     exact Nat.not_dvd_of_pos_of_lt (by omega) hb.2 ((ZMod.natCast_eq_zero_iff b ℓ).mp hh)
   · intro b1 hd b2 hc h
     simp only [mem_Ico] at hd hc
     have h1:=congr_arg ZMod.val h
     rwa [ZMod.val_natCast_of_lt hd.2,ZMod.val_natCast_of_lt hc.2] at h1
   · intro x hx
     simp only [mem_erase,mem_univ,and_true] at hx
     refine ⟨x.val,mem_Ico.mpr ⟨Nat.pos_of_ne_zero (fun h=>hx ((ZMod.val_eq_zero x).mp h)),
      x.val_lt⟩,ZMod.natCast_zmod_val x⟩
   · intro b hb
     simp only [mem_Ico] at hb
     simp only [χ,ZMod.val_natCast_of_lt hb.2]
  rw [heq,Qkk hℓ,Int.cast_zero]
 have heζ:∀ a:ZMod ℓ,a≠ 0→ ∑ x:ZMod ℓ,ζ (a*x)=0:=by
  intro a ha
  have hg:Function.Bijective (fun x:ZMod ℓ=>a*x):=(Equiv.mulLeft₀ a ha).bijective
  rw [Fintype.sum_bijective _ hg _ _ (fun _=>rfl)]
  have heq:∑ u:ZMod ℓ,ζ u =
    ∑ b:Fin ℓ,Complex.exp (2*Real.pi*Complex.I*((1:ℕ):ℂ)*(b.val:ℂ) / (ℓ:ℂ)):=by
   refine Fintype.sum_equiv (ZMod.finEquiv ℓ).symm.toEquiv _ _ fun u=>?_
   have hu:((ZMod.finEquiv ℓ).symm u).val=u.val:=by
    cases ℓ with
    | zero=>exact absurd rfl hp.ne_zero
    | succ _=>rfl
   simp [ζ,hu]
  rw [heq,QjX ℓ hp.pos 1]
  have hv:¬ ℓ∣ 1:=by have:=hp.one_lt; intro h; have:=Nat.le_of_dvd (by norm_num) h; omega
  simp [hv]
 have hχ_neg1:(χ (-1:ZMod ℓ):ℂ)=(Qx (ℓ:ℤ):ℂ):=by
  have h1:(((-1:ZMod ℓ).val:ℤ) % (ℓ:ℤ))=(-1:ℤ) % (ℓ:ℤ):=by
   rw [←ZMod.intCast_eq_intCast_iff']
   simp
  have hj:jacobiSym (((-1:ZMod ℓ).val:ℤ)) ℓ=jacobiSym (-1:ℤ) ℓ :=
   jacobiSym.mod_left' h1
  simp only [χ,hj,jacobiSym.at_neg_one hB]
  congr 1
  rcases hℓ with rfl | rfl | rfl <;> decide
 rw [sq,hm,sum_mul]
 have hs:∀ x:ZMod ℓ,
   (χ x:ℂ)*ζ x*∑ y:ZMod ℓ,(χ y:ℂ)*ζ y =
   if x≠ 0 then ∑ t:ZMod ℓ,(χ t:ℂ)*ζ (x*(1+t)) else 0:=by
  intro x
  by_cases hx:x=0
  · subst hx
    have h0:χ (0:ZMod ℓ)=0:=by simp [χ,jacobiSym.zero_left hp.one_lt]
    simp [h0]
  · rw [if_pos hx,mul_sum]
    have hg:Function.Bijective (fun t:ZMod ℓ=>x*t):=(Equiv.mulLeft₀ x hx).bijective
    rw [←Fintype.sum_bijective _ hg _ _ (fun _=>rfl)]
    refine sum_congr rfl fun t _=>?_
    rw [mul_add,mul_one,hζ_add,hχ_mul]
    have hl:(χ x:ℂ)*(χ x:ℂ)=1:=by exact_mod_cast hχ_sq x hx
    push_cast; linear_combination (χ t:ℂ)*ζ x*ζ (x*t)*hl
 simp_rw [hs]
 rw [←sum_filter,Finset.sum_comm]
 have hz:univ.filter (fun x:ZMod ℓ=>x≠ 0)=univ.erase (0:ZMod ℓ):=by
  ext x; simp
 rw [hz]
 have hq:∀ t:ZMod ℓ,
   ∑ x∈ univ.erase (0:ZMod ℓ),(χ t:ℂ)*ζ (x*(1+t)) =
   if t = -1 then (χ (-1:ZMod ℓ):ℂ)*((ℓ:ℂ) - 1) else -(χ t:ℂ):=by
  intro t
  rw [←mul_sum]
  by_cases ht:t = -1
  · subst ht
    have h1:(1:ZMod ℓ) + -1=0:=add_neg_cancel 1
    have hζ0:ζ 0=1:=by simp [ζ]
    simp only [h1,mul_zero,hζ0,Finset.sum_const,card_erase_of_mem (mem_univ _),
     card_univ,ZMod.card,nsmul_eq_mul,mul_one,↓reduceIte]
    have hn:((ℓ - 1:ℕ):ℂ)=(ℓ:ℂ) - 1:=by
     rw [Nat.cast_sub hp.one_lt.le,Nat.cast_one]
    rw [hn]
  · rw [if_neg ht]
    have hA:(1:ZMod ℓ)+t≠ 0:=by
     intro h; apply ht; exact eq_neg_of_add_eq_zero_right h
    have hf:=heζ (1+t) hA
    rw [←add_sum_erase _ _ (mem_univ (0:ZMod ℓ))] at hf
    have hζ0:ζ ((1+t)*0)=1:=by simp [ζ]
    have hk:∑ x∈ univ.erase (0:ZMod ℓ),ζ (x*(1+t)) =
      ∑ x∈ univ.erase (0:ZMod ℓ),ζ ((1+t)*x) :=
     sum_congr rfl fun x _=>by rw [mul_comm]
    rw [hk,show ∑ x∈ univ.erase (0:ZMod ℓ),ζ ((1+t)*x) = -1 by
     rw [hζ0] at hf; linear_combination hf]
    ring
 simp_rw [hq]
 rw [←add_sum_erase _ _ (mem_univ (-1:ZMod ℓ))]
 simp only [↓reduceIte]
 have hr:∑ t∈ univ.erase (-1:ZMod ℓ),
   (if t = -1 then (χ (-1:ZMod ℓ):ℂ)*((ℓ:ℂ) - 1) else -(χ t:ℂ)) =
   (χ (-1:ZMod ℓ):ℂ):=by
  have hcongr:∑ t∈ univ.erase (-1:ZMod ℓ),
    (if t = -1 then (χ (-1:ZMod ℓ):ℂ)*((ℓ:ℂ) - 1) else -(χ t:ℂ)) =
    -(∑ t∈ univ.erase (-1:ZMod ℓ),(χ t:ℂ)):=by
   rw [←sum_neg_distrib]
   refine sum_congr rfl fun t ht=>?_
   rw [if_neg (mem_erase.mp ht).1]
  rw [hcongr]
  have hi:=heχ
  rw [←add_sum_erase _ _ (mem_univ (-1:ZMod ℓ))] at hi
  linear_combination -hi
 rw [hr,hχ_neg1]; ring
open Finset in
lemma QkL {ℓ:ℕ} (hℓ:ℓ=11∨ ℓ=13∨ ℓ=17) :
  Qbj ℓ=QF (ℓ:ℤ)*(Real.sqrt (ℓ:ℝ):ℂ):=by
 have hh:Qbj ℓ^2=(QF (ℓ:ℤ)*(Real.sqrt (ℓ:ℝ):ℂ))^2:=by
  rw [QnJ hℓ,mul_pow,←Complex.ofReal_pow,Real.sq_sqrt (Nat.cast_nonneg ℓ)]
  congr 1
  rcases hℓ with rfl | rfl | rfl <;> simp [QF,Qx,Complex.I_sq]
 rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with h | h
 · exact h
 · exfalso
   rcases hℓ with rfl | rfl | rfl
   · have hD:(Qbj 11).im < 0:=by
      rw [h]; simp [QF,Real.sqrt_pos.mpr (by norm_num:(0:ℝ) < 11)]
     have hy:0 < (Qbj 11).im:=by
      have ho:∀ b:ℕ,
        (Complex.exp (2*Real.pi*Complex.I*(b:ℂ) / ((11:ℕ):ℂ))).im =
        Real.sin ((2*(b:ℝ))*Real.pi / 11):=by
       intro b
       rw [show 2*Real.pi*Complex.I*(b:ℂ) / ((11:ℕ):ℂ) =
           ((((2*(b:ℝ))*Real.pi / 11:ℝ):ℂ)*Complex.I) by push_cast; ring,
        Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]
       simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
        Complex.I_re,Complex.I_im]
       ring
      have hr:(Qbj 11).im =
        2*(Real.sin (2*Real.pi / 11) - Real.sin (4*Real.pi / 11) +
         Real.sin (6*Real.pi / 11)+Real.sin (8*Real.pi / 11) +
         Real.sin (10*Real.pi / 11)):=by
       simp only [Qbj,Complex.im_sum,Complex.mul_im,Complex.intCast_re,
        Complex.intCast_im,zero_mul,add_zero,ho,sum_Ico_eq_sum_range]
       have hs:∀ k:ℝ,Real.sin ((2*(11 - k))*Real.pi / 11) = -Real.sin ((2*k)*Real.pi / 11):=by
        intro k
        rw [show (2*(11 - k))*Real.pi / 11 = -((2*k)*Real.pi / 11)+2*Real.pi by ring,
         Real.sin_add_two_pi,Real.sin_neg]
       have ha:=hs 1; have h9:=hs 2; have h8:=hs 3; have h7:=hs 4; have h6:=hs 5
       norm_num [sum_range_succ] at ha h9 h8 h7 h6 ⊢
       linarith
      have hf:=Real.pi_pos
      have h1:0 < Real.sin (2*Real.pi / 11) :=
       Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
      have h4:0 < Real.sin (8*Real.pi / 11) :=
       Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
      have h5:0 < Real.sin (10*Real.pi / 11) :=
       Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
      have hC:Real.sin (4*Real.pi / 11) < Real.sin (6*Real.pi / 11):=by
       rw [show 6*Real.pi / 11=Real.pi - 5*Real.pi / 11 by ring,Real.sin_pi_sub]
       exact Real.strictMonoOn_sin ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩ (by linarith)
      linarith
     linarith
   · have hk:(Qbj 13).re < 0:=by
      rw [h]; simp [QF,Real.sqrt_pos.mpr (by norm_num:(0:ℝ) < 13)]
     have hl:0 < (Qbj 13).re:=by
      have he:∀ b:ℕ,
        (Complex.exp (2*Real.pi*Complex.I*(b:ℂ) / ((13:ℕ):ℂ))).re =
        Real.cos ((2*(b:ℝ))*Real.pi / 13):=by
       intro b
       rw [show 2*Real.pi*Complex.I*(b:ℂ) / ((13:ℕ):ℂ) =
           ((((2*(b:ℝ))*Real.pi / 13:ℝ):ℂ)*Complex.I) by push_cast; ring,
        Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]
       simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
        Complex.I_re,Complex.I_im]
       ring
      have hn:(Qbj 13).re =
        2*((Real.cos (2*Real.pi / 13) - Real.cos (4*Real.pi / 13)) +
         (Real.cos (6*Real.pi / 13) - Real.cos (10*Real.pi / 13)) +
         (Real.cos (8*Real.pi / 13) - Real.cos (12*Real.pi / 13))):=by
       simp only [Qbj,Complex.re_sum,Complex.mul_re,Complex.intCast_re,
        Complex.intCast_im,zero_mul,sub_zero,he,sum_Ico_eq_sum_range]
       have hc:∀ k:ℝ,Real.cos ((2*(13 - k))*Real.pi / 13)=Real.cos ((2*k)*Real.pi / 13):=by
        intro k
        rw [show (2*(13 - k))*Real.pi / 13 = -((2*k)*Real.pi / 13)+2*Real.pi by ring,
         Real.cos_add_two_pi,Real.cos_neg]
       have hb:=hc 1; have hd:=hc 2; have ha:=hc 3
       have h9:=hc 4; have h8:=hc 5; have h7:=hc 6
       norm_num [sum_range_succ] at hb hd ha h9 h8 h7 ⊢
       linarith
      have hf:=Real.pi_pos
      have p1:Real.cos (4*Real.pi / 13) < Real.cos (2*Real.pi / 13) :=
       Real.strictAntiOn_cos ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩ (by linarith)
      have p2:Real.cos (10*Real.pi / 13) < Real.cos (6*Real.pi / 13) :=
       Real.strictAntiOn_cos ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩ (by linarith)
      have p3:Real.cos (12*Real.pi / 13) < Real.cos (8*Real.pi / 13) :=
       Real.strictAntiOn_cos ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩ (by linarith)
      linarith
     linarith
   · have hk:(Qbj 17).re < 0:=by
      rw [h]; simp [QF,Real.sqrt_pos.mpr (by norm_num:(0:ℝ) < 17)]
     have hl:0 < (Qbj 17).re:=by
      have he:∀ b:ℕ,
        (Complex.exp (2*Real.pi*Complex.I*(b:ℂ) / ((17:ℕ):ℂ))).re =
        Real.cos ((2*(b:ℝ))*Real.pi / 17):=by
       intro b
       rw [show 2*Real.pi*Complex.I*(b:ℂ) / ((17:ℕ):ℂ) =
           ((((2*(b:ℝ))*Real.pi / 17:ℝ):ℂ)*Complex.I) by push_cast; ring,
        Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]
       simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
        Complex.I_re,Complex.I_im]
       ring
      have hn:(Qbj 17).re =
        2*((Real.cos (2*Real.pi / 17)+Real.cos (3*Real.pi / 17) - Real.cos (Real.pi / 17)) +
         (Real.cos (5*Real.pi / 17) - Real.cos (6*Real.pi / 17)) +
         Real.cos (4*Real.pi / 17)+Real.cos (7*Real.pi / 17) +
         Real.cos (8*Real.pi / 17)):=by
       simp only [Qbj,Complex.re_sum,Complex.mul_re,Complex.intCast_re,
        Complex.intCast_im,zero_mul,sub_zero,he,sum_Ico_eq_sum_range]
       have hc:∀ k:ℝ,Real.cos ((2*(17 - k))*Real.pi / 17)=Real.cos ((2*k)*Real.pi / 17):=by
        intro k
        rw [show (2*(17 - k))*Real.pi / 17 = -((2*k)*Real.pi / 17)+2*Real.pi by ring,
         Real.cos_add_two_pi,Real.cos_neg]
       have hg:=hc 1; have hi:=hc 2; have hj:=hc 3; have hm:=hc 4
       have hb:=hc 5; have hd:=hc 6; have ha:=hc 7; have h9:=hc 8
       have hv:Real.cos (10*Real.pi / 17) = -Real.cos (7*Real.pi / 17):=by
        rw [show 10*Real.pi / 17=Real.pi - 7*Real.pi / 17 by ring,Real.cos_pi_sub]
       have hA:Real.cos (12*Real.pi / 17) = -Real.cos (5*Real.pi / 17):=by
        rw [show 12*Real.pi / 17=Real.pi - 5*Real.pi / 17 by ring,Real.cos_pi_sub]
       have hu:Real.cos (14*Real.pi / 17) = -Real.cos (3*Real.pi / 17):=by
        rw [show 14*Real.pi / 17=Real.pi - 3*Real.pi / 17 by ring,Real.cos_pi_sub]
       have hx:Real.cos (16*Real.pi / 17) = -Real.cos (Real.pi / 17):=by
        rw [show 16*Real.pi / 17=Real.pi - Real.pi / 17 by ring,Real.cos_pi_sub]
       norm_num [sum_range_succ] at hg hi hj hm hb hd ha h9 ⊢
       linarith
      have hf:=Real.pi_pos
      have hw:(1:ℝ) / 2 < Real.cos (2*Real.pi / 17):=by
       rw [←Real.cos_pi_div_three]
       exact Real.strictAntiOn_cos ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩ (by linarith)
      have hB:(1:ℝ) / 2 < Real.cos (3*Real.pi / 17):=by
       rw [←Real.cos_pi_div_three]
       exact Real.strictAntiOn_cos ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩ (by linarith)
      have hE:Real.cos (Real.pi / 17)≤ 1:=Real.cos_le_one _
      have hq:Real.cos (6*Real.pi / 17) < Real.cos (5*Real.pi / 17) :=
       Real.strictAntiOn_cos ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩ (by linarith)
      have hz:0 < Real.cos (4*Real.pi / 17) :=
       Real.cos_pos_of_mem_Ioo ⟨by linarith,by linarith⟩
      have hp:0 < Real.cos (7*Real.pi / 17) :=
       Real.cos_pos_of_mem_Ioo ⟨by linarith,by linarith⟩
      have ht:0 < Real.cos (8*Real.pi / 17) :=
       Real.cos_pos_of_mem_Ioo ⟨by linarith,by linarith⟩
      linarith
     linarith
open Finset in
lemma Qow {ℓ:ℕ} (hℓ:ℓ=11∨ ℓ=13∨ ℓ=17) (n:ℕ) :
  ∑ b∈ Ico 1 ℓ,
    (jacobiSym (b:ℤ) ℓ:ℂ) *
      Complex.exp (2*Real.pi*Complex.I*(n:ℂ)*(b:ℂ) / (ℓ:ℂ)) =
    (jacobiSym (n:ℤ) ℓ:ℂ)*Qbj ℓ:=by
 have hp:Nat.Prime ℓ:=by rcases hℓ with rfl | rfl | rfl <;> decide
 have:Fact (Nat.Prime ℓ):=⟨hp⟩
 have hℓ0:(ℓ:ℂ)≠ 0:=Nat.cast_ne_zero.mpr hp.ne_zero
 by_cases ha:ℓ∣ n
 · obtain ⟨k,rfl⟩:=ha
   have hi:jacobiSym ((ℓ*k:ℕ):ℤ) ℓ=0:=by
    rw [jacobiSym.eq_zero_iff]
    refine ⟨hp.ne_zero,?_⟩
    intro hg
    have hℓd:(ℓ:ℤ)∣ ((ℓ*k:ℕ):ℤ):=⟨(k:ℤ),by push_cast; ring⟩
    have h1:ℓ∣ Int.gcd ((ℓ*k:ℕ):ℤ) ℓ:=by
     have:=Int.dvd_gcd hℓd dvd_rfl
     exact_mod_cast this
    rw [hg] at h1
    have:=Nat.le_of_dvd (by norm_num) h1
    have:=hp.one_lt; omega
   rw [hi,Int.cast_zero,zero_mul]
   have h1:∀ b∈ Ico 1 ℓ,
     Complex.exp (2*Real.pi*Complex.I*((ℓ*k:ℕ):ℂ)*(b:ℂ) / (ℓ:ℂ))=1:=by
    intro b _
    have heq:2*Real.pi*Complex.I*((ℓ*k:ℕ):ℂ)*(b:ℂ) / (ℓ:ℂ) =
      ((k*b:ℕ):ℂ)*(2*Real.pi*Complex.I):=by push_cast; field_simp [hℓ0]
    rw [heq,Complex.exp_nat_mul,Complex.exp_two_pi_mul_I,one_pow]
   calc ∑ b∈ Ico 1 ℓ,
         (jacobiSym (b:ℤ) ℓ:ℂ) *
           Complex.exp (2*Real.pi*Complex.I*((ℓ*k:ℕ):ℂ)*(b:ℂ) / (ℓ:ℂ))
     = ∑ b∈ Ico 1 ℓ,(jacobiSym (b:ℤ) ℓ:ℂ) :=
       sum_congr rfl fun b hb=>by rw [h1 b hb,mul_one]
    _=((∑ b∈ Ico 1 ℓ,jacobiSym (b:ℤ) ℓ:ℤ):ℂ):=by rw [Int.cast_sum]
    _=0:=by rw [Qkk hℓ,Int.cast_zero]
 · have he:Int.gcd (n:ℤ) ℓ=1:=by
    have:Nat.Coprime n ℓ:=(hp.coprime_iff_not_dvd.mpr ha).symm
    exact_mod_cast this
   have hc:(n:ZMod ℓ)≠ 0:=by
    intro h0; exact ha ((ZMod.natCast_eq_zero_iff n ℓ).mp h0)
   have hq:(jacobiSym (n:ℤ) ℓ:ℂ)*(jacobiSym (n:ℤ) ℓ:ℂ)=1:=by
    have:=jacobiSym.sq_one he
    rw [sq] at this; exact_mod_cast this
   rw [Qbj,mul_sum]
   refine sum_bij (fun b _=>(n*b) % ℓ) ?_ ?_ ?_ ?_
   · intro b hb
     simp only [mem_Ico] at hb ⊢
     refine ⟨Nat.pos_of_ne_zero (fun h0=>?_),Nat.mod_lt _ hp.pos⟩
     have hd:ℓ∣ n*b:=Nat.dvd_of_mod_eq_zero h0
     rcases hp.dvd_mul.mp hd with h1 | h2
     · exact ha h1
     · exact Nat.not_dvd_of_pos_of_lt (by omega) hb.2 h2
   · intro b1 hf b2 hh h
     simp only [mem_Ico] at hf hh
     have hz:((n:ZMod ℓ)*(b1:ZMod ℓ))=(n:ZMod ℓ)*(b2:ZMod ℓ):=by
      have h1:((n*b1:ℕ):ZMod ℓ)=((n*b2:ℕ):ZMod ℓ):=by
       rw [ZMod.natCast_eq_natCast_iff']; exact h
      simpa [Nat.cast_mul] using h1
     have hk:(b1:ZMod ℓ)=(b2:ZMod ℓ):=mul_left_cancel₀ hc hz
     have:=congr_arg ZMod.val hk
     rwa [ZMod.val_natCast_of_lt hf.2,ZMod.val_natCast_of_lt hh.2] at this
   · intro u hu
     simp only [mem_Ico] at hu
     let b:ℕ:=((n:ZMod ℓ)⁻¹*(u:ZMod ℓ)).val
     have hl:((n:ZMod ℓ)⁻¹*(u:ZMod ℓ))≠ 0 :=
      mul_ne_zero (inv_ne_zero hc) (fun h0 =>
       Nat.not_dvd_of_pos_of_lt (by omega) hu.2 ((ZMod.natCast_eq_zero_iff u ℓ).mp h0))
     refine ⟨b,mem_Ico.mpr ⟨Nat.pos_of_ne_zero (fun h=>hl ((ZMod.val_eq_zero _).mp h)),
      ZMod.val_lt _⟩,?_⟩
     have hz:((n*b:ℕ):ZMod ℓ)=(u:ZMod ℓ):=by
      rw [Nat.cast_mul,show (b:ZMod ℓ)=(n:ZMod ℓ)⁻¹*(u:ZMod ℓ) from ZMod.natCast_zmod_val _,
       mul_inv_cancel_left₀ hc]
     have:=congr_arg ZMod.val hz
     rw [ZMod.val_natCast,ZMod.val_natCast_of_lt hu.2] at this
     exact this
   · intro b hb
     have hm:n*b=ℓ*(n*b / ℓ)+(n*b) % ℓ:=(Nat.div_add_mod _ _).symm
     have hC:(n:ℂ)*(b:ℂ)=(ℓ:ℂ)*((n*b / ℓ:ℕ):ℂ)+(((n*b) % ℓ:ℕ):ℂ):=by
      exact_mod_cast hm
     have hn:Complex.exp (2*Real.pi*Complex.I*(n:ℂ)*(b:ℂ) / (ℓ:ℂ)) =
       Complex.exp (2*Real.pi*Complex.I*(((n*b) % ℓ:ℕ):ℂ) / (ℓ:ℂ)):=by
      have ho:2*Real.pi*Complex.I*(n:ℂ)*(b:ℂ) / (ℓ:ℂ) =
        2*Real.pi*Complex.I*(((n*b) % ℓ:ℕ):ℂ) / (ℓ:ℂ) +
        ((n*b / ℓ:ℕ):ℂ)*(2*Real.pi*Complex.I):=by
       field_simp [hℓ0]; rw [hC]; ring
      rw [ho,Complex.exp_add,Complex.exp_nat_mul,Complex.exp_two_pi_mul_I,one_pow,mul_one]
     have hJ:jacobiSym (b:ℤ) ℓ=jacobiSym (n:ℤ) ℓ*jacobiSym (((n*b) % ℓ:ℕ):ℤ) ℓ:=by
      have hj:jacobiSym (((n*b) % ℓ:ℕ):ℤ) ℓ=jacobiSym ((n:ℤ)*(b:ℤ)) ℓ:=by
       apply jacobiSym.mod_left'
       exact_mod_cast Nat.mod_modEq (n*b) ℓ
      rw [hj,jacobiSym.mul_left,←mul_assoc,←sq,jacobiSym.sq_one he,one_mul]
     rw [hn,hJ]; push_cast; ring
def Qbn (ℓ k:ℕ) (hℓ:0 < ℓ) (f:ℍ→ ℂ) (z:ℍ):ℂ :=
 ((ℓ^2:ℕ):ℂ)⁻¹ *
    ∑ b:Fin (ℓ^2),f (Qs 1 (b.val:ℤ) (ℓ^2) (by norm_num) (pow_pos hℓ 2) • z) +
   ((Qx (ℓ:ℤ):ℂ)^k*(ℓ:ℂ)^(k - 1) / (QF (ℓ:ℤ)*(Real.sqrt (ℓ:ℝ):ℂ))) *
     ∑ b:{b:Fin ℓ // b.val≠ 0},
       (jacobiSym (b.1.val:ℤ) ℓ:ℂ)*f (Qs ℓ (b.1.val:ℤ) ℓ hℓ hℓ • z) +
   (ℓ:ℂ)^(2*k - 1)*f (Qs (ℓ^2) 0 1 (pow_pos hℓ 2) (by norm_num) • z)
open PowerSeries Finset in
lemma Qly {ℓ k:ℕ} (hℓ:ℓ=11∨ ℓ=13∨ ℓ=17) (hk:1≤ k)
    {f:ℍ→ ℂ} {fPS:PowerSeries ℤ} (hf:QM f fPS) :
    QM (Qbn ℓ k (by rcases hℓ with rfl | rfl | rfl <;> norm_num) f)
      (QbB ℓ k fPS):=by
  have _:=hk
  have hp:Nat.Prime ℓ:=by rcases hℓ with rfl | rfl | rfl <;> decide
  have hℓpos:0 < ℓ:=hp.pos
  have hℓ2pos:0 < ℓ^2:=pow_pos hℓpos 2
  have hg:Odd ℓ:=by rcases hℓ with rfl | rfl | rfl <;> decide
  have hn:=Qkt (ℓ^2) hℓ2pos hf
  have ht:=(Qjy (ℓ^2) hℓ2pos hf).smul_int ((ℓ:ℤ)^(2*k - 1))
  let midPS:PowerSeries ℤ :=
    PowerSeries.mk fun n =>
      jacobiSym ((-1:ℤ)^k*(n:ℤ)) ℓ*(ℓ:ℤ)^(k - 1)*coeff n fPS
  have hh:QM
      (fun z=>((Qx (ℓ:ℤ):ℂ)^k*(ℓ:ℂ)^(k - 1) / (QF (ℓ:ℤ)*(Real.sqrt (ℓ:ℝ):ℂ))) *
        ∑ b:{b:Fin ℓ // b.val≠ 0},
          (jacobiSym (b.1.val:ℤ) ℓ:ℂ)*f (Qs ℓ (b.1.val:ℤ) ℓ hℓpos hℓpos • z))
      midPS:=by
    intro z
    have hd:QF (ℓ:ℤ)≠ 0:=by simp only [QF]; split_ifs <;> simp
    have hi:(Real.sqrt (ℓ:ℝ):ℂ)≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hℓpos)).ne'
    have hl:QF (ℓ:ℤ)*(Real.sqrt (ℓ:ℝ):ℂ)≠ 0:=mul_ne_zero hd hi
    have ha:HasSum (fun n:ℕ =>
        ((Qx (ℓ:ℤ):ℂ)^k*(ℓ:ℂ)^(k - 1) / (QF (ℓ:ℤ)*(Real.sqrt (ℓ:ℝ):ℂ))) *
        ∑ b:{b:Fin ℓ // b.val≠ 0},
          (jacobiSym (b.1.val:ℤ) ℓ:ℂ) *
            QH fPS (Qs ℓ (b.1.val:ℤ) ℓ hℓpos hℓpos • z) n)
        (((Qx (ℓ:ℤ):ℂ)^k*(ℓ:ℂ)^(k - 1) / (QF (ℓ:ℤ)*(Real.sqrt (ℓ:ℝ):ℂ))) *
        ∑ b:{b:Fin ℓ // b.val≠ 0},
          (jacobiSym (b.1.val:ℤ) ℓ:ℂ)*f (Qs ℓ (b.1.val:ℤ) ℓ hℓpos hℓpos • z)) :=
      (hasSum_sum fun b _ =>
        (hf (Qs ℓ (b.1.val:ℤ) ℓ hℓpos hℓpos • z)).1.mul_left _).mul_left _
    have hm:∀ n:ℕ,
        ((Qx (ℓ:ℤ):ℂ)^k*(ℓ:ℂ)^(k - 1) / (QF (ℓ:ℤ)*(Real.sqrt (ℓ:ℝ):ℂ))) *
        ∑ b:{b:Fin ℓ // b.val≠ 0},
          (jacobiSym (b.1.val:ℤ) ℓ:ℂ) *
            QH fPS (Qs ℓ (b.1.val:ℤ) ℓ hℓpos hℓpos • z) n =
        QH midPS z n:=by
      intro n
      have hℓ0:(ℓ:ℂ)≠ 0:=Nat.cast_ne_zero.mpr hp.ne_zero
      have he:∀ b:{b:Fin ℓ // b.val≠ 0},
          (jacobiSym (b.1.val:ℤ) ℓ:ℂ) *
            QH fPS (Qs ℓ (b.1.val:ℤ) ℓ hℓpos hℓpos • z) n =
          QH fPS z n*((jacobiSym (b.1.val:ℤ) ℓ:ℂ) *
            Complex.exp (2*Real.pi*Complex.I*(n:ℂ)*(b.1.val:ℂ) / (ℓ:ℂ))):=by
        intro b
        simp only [QH,QbD,Int.cast_natCast]
        have hj:Complex.exp (2*Real.pi*Complex.I*(n:ℂ) *
            (((ℓ:ℂ)*(z:ℂ)+(b.1.val:ℂ)) / (ℓ:ℂ))) =
            Complex.exp (2*Real.pi*Complex.I*(n:ℂ)*(z:ℂ)) *
            Complex.exp (2*Real.pi*Complex.I*(n:ℂ)*(b.1.val:ℂ) / (ℓ:ℂ)):=by
          rw [←Complex.exp_add]; congr 1; field_simp [hℓ0]
        rw [hj]; ring
      simp_rw [he,←mul_sum]
      have hc:∑ b:{b:Fin ℓ // b.val≠ 0},
          (jacobiSym (b.1.val:ℤ) ℓ:ℂ) *
            Complex.exp (2*Real.pi*Complex.I*(n:ℂ)*(b.1.val:ℂ) / (ℓ:ℂ)) =
          ∑ b∈ Ico 1 ℓ,
            (jacobiSym (b:ℤ) ℓ:ℂ) *
              Complex.exp (2*Real.pi*Complex.I*(n:ℂ)*(b:ℂ) / (ℓ:ℂ)):=by
        refine sum_bij (fun b _=>b.1.val) ?_ ?_ ?_ ?_
        · intro b _; exact mem_Ico.mpr ⟨Nat.pos_of_ne_zero b.2,b.1.isLt⟩
        · intro b1 _ b2 _ h; ext; exact h
        · intro b hb
          simp only [mem_Ico] at hb
          exact ⟨⟨⟨b,hb.2⟩,Nat.ne_of_gt hb.1⟩,mem_univ _,rfl⟩
        · intro _ _; rfl
      rw [hc,Qow hℓ n,QkL hℓ]
      have hs:jacobiSym ((-1:ℤ)^k*(n:ℤ)) ℓ =
          Qx (ℓ:ℤ)^k*jacobiSym (n:ℤ) ℓ:=by
        rw [jacobiSym.mul_left,jacobiSym.pow_left,jacobiSym.at_neg_one hg]
        congr 2; rcases hℓ with rfl | rfl | rfl <;> decide
      simp only [QH,midPS,coeff_mk,hs,Int.cast_mul,Int.cast_pow,
        Int.cast_natCast]
      calc _=((((Qx (ℓ:ℤ):ℂ)^k*(jacobiSym (n:ℤ) ℓ:ℂ)*(ℓ:ℂ)^(k - 1) *
              ((coeff n fPS:ℤ):ℂ)) *
            Complex.exp (2*Real.pi*Complex.I*(n:ℂ)*(z:ℂ))) *
            (QF (ℓ:ℤ)*(Real.sqrt (ℓ:ℝ):ℂ))) /
            (QF (ℓ:ℤ)*(Real.sqrt (ℓ:ℝ):ℂ)):=by ring
        _=_:=mul_div_cancel_right₀ _ hl
    refine ⟨ha.congr_fun fun n=>(hm n).symm,?_⟩
    have ho:Summable (fun n:ℕ=>((ℓ:ℝ)^(k - 1))*‖QH fPS z n‖) :=
      (hf z).2.mul_left _
    refine ho.of_nonneg_of_le (fun _=>norm_nonneg _) fun n=>?_
    simp only [QH,midPS,coeff_mk,Int.cast_mul,Int.cast_pow,Int.cast_natCast,
      norm_mul,norm_pow,Complex.norm_natCast]
    have hu:‖(jacobiSym ((-1:ℤ)^k*(n:ℤ)) ℓ:ℂ)‖ ≤ 1:=by
      rcases jacobiSym.trichotomy ((-1:ℤ)^k*(n:ℤ)) ℓ with h | h | h <;> rw [h] <;> norm_num
    calc ‖(jacobiSym ((-1:ℤ)^k*(n:ℤ)) ℓ:ℂ)‖*(ℓ:ℝ)^(k - 1) *
          ‖((coeff n fPS:ℤ):ℂ)‖ *
          ‖Complex.exp (2*Real.pi*Complex.I*(n:ℂ)*(z:ℂ))‖
        ≤ 1*(ℓ:ℝ)^(k - 1)*‖((coeff n fPS:ℤ):ℂ)‖ *
          ‖Complex.exp (2*Real.pi*Complex.I*(n:ℂ)*(z:ℂ))‖:=by
          gcongr
      _=(ℓ:ℝ)^(k - 1) *
          (‖((coeff n fPS:ℤ):ℂ)‖ *
            ‖Complex.exp (2*Real.pi*Complex.I*(n:ℂ)*(z:ℂ))‖):=by ring
  have hsum:=(hn.add hh).add ht
  have hq:Ql (ℓ^2) fPS+midPS+C ((ℓ:ℤ)^(2*k - 1)) *
      (PowerSeries.mk fun n=>if ℓ^2∣ n then coeff (n / ℓ^2) fPS else 0) =
      QbB ℓ k fPS:=by
    ext n
    simp only [map_add,coeff_C_mul,Ql,midPS,QbB,coeff_mk]
    split_ifs <;> ring
  rw [hq] at hsum
  have hr:Qbn ℓ k hℓpos f=fun z =>
      (((ℓ^2:ℕ):ℂ)⁻¹ *
          ∑ b:Fin (ℓ^2),f (Qs 1 (b.val:ℤ) (ℓ^2) (by norm_num) hℓ2pos • z) +
        ((Qx (ℓ:ℤ):ℂ)^k*(ℓ:ℂ)^(k - 1) / (QF (ℓ:ℤ)*(Real.sqrt (ℓ:ℝ):ℂ))) *
          ∑ b:{b:Fin ℓ // b.val≠ 0},
            (jacobiSym (b.1.val:ℤ) ℓ:ℂ)*f (Qs ℓ (b.1.val:ℤ) ℓ hℓpos hℓpos • z)) +
        (((ℓ:ℤ)^(2*k - 1):ℤ):ℂ)*f (Qs (ℓ^2) 0 1 hℓ2pos (by norm_num) • z):=by
    ext z; simp [Qbn]
  rw [hr]; exact hsum
lemma Qjx {ℓ:ℕ} (hℓ:Nat.Prime ℓ) (hℓ2:ℓ≠ 2)
  {d:ℤ} (hd_mod:d % 4=(ℓ:ℤ) % 4) :
  jacobiSym (4*(ℓ:ℤ)) d.natAbs=Qx (ℓ:ℤ)*jacobiSym d ℓ:=by
 have hℓ_odd:Odd ℓ:=Nat.odd_iff.mpr (by rcases hℓ.eq_two_or_odd with h | h <;> omega)
 have he:d % 2=1:=by have:=Nat.odd_iff.mp hℓ_odd; omega
 have hb:Odd d.natAbs:=Nat.odd_iff.mpr (by omega)
 rw [jacobiSym.mul_left,jacobiSym.at_four hb,one_mul]
 have hℓ4:ℓ % 4=1∨ ℓ % 4=3:=by have:=Nat.odd_iff.mp hℓ_odd; omega
 by_cases hi:0 < d
 · have ha:(d.natAbs:ℤ)=d:=by omega
   have hg:d.natAbs % 4=ℓ % 4:=by omega
   rcases hℓ4 with h1 | h3
   · rw [jacobiSym.quadratic_reciprocity_one_mod_four h1 hb,ha]
     simp [Qx,show (ℓ:ℤ) % 4=1 by omega]
   · rw [jacobiSym.quadratic_reciprocity_three_mod_four h3 (by omega),ha]
     simp [Qx,show (ℓ:ℤ) % 4≠ 1 by omega]
 · have hf:d < 0:=by omega
   have ha:(d.natAbs:ℤ) = -d:=by omega
   have hh:d.natAbs % 4=(4 - ℓ % 4) % 4:=by omega
   have hc:jacobiSym (-d) ℓ=Qx (ℓ:ℤ)*jacobiSym d ℓ:=by
    rw [show -d=(-1:ℤ)*d by ring,jacobiSym.mul_left,jacobiSym.at_neg_one hℓ_odd]
    congr 1
    rcases hℓ4 with h1 | h3
    · rw [ZMod.χ₄_nat_one_mod_four h1]; simp [Qx,show (ℓ:ℤ) % 4=1 by omega]
    · rw [ZMod.χ₄_nat_three_mod_four h3]; simp [Qx,show (ℓ:ℤ) % 4≠ 1 by omega]
   rcases hℓ4 with h1 | h3
   · rw [jacobiSym.quadratic_reciprocity_one_mod_four h1 hb,ha,hc]
   · have hd:d.natAbs % 4=1:=by omega
     rw [jacobiSym.quadratic_reciprocity_one_mod_four' hℓ_odd hd,ha,hc]
lemma QmA (ℓ k:ℕ) (hℓ:0 < ℓ) (f:ℍ→ ℂ)
  (hfT:∀ w:ℍ,f (Qt • w)=f w) (z:ℍ) :
  Qbn ℓ k hℓ f (Qt • z)=Qbn ℓ k hℓ f z:=by
 have hℓ2pos:0 < ℓ^2:=pow_pos hℓ 2
 have ha:((Qt • z:ℍ):ℂ)=(z:ℂ)+1:=by
  change ((ModularGroup.T • z:ℍ):ℂ)=(z:ℂ)+1
  rw [UpperHalfPlane.modular_T_smul,UpperHalfPlane.coe_vadd]; push_cast; ring
 have hf:∀ n:ℕ,∀ w:ℍ,f ((Qt^(n:ℤ)) • w)=f w:=by
  intro n; induction n with
  | zero=>intro w; simp
  | succ n ih=>intro w; rw [Nat.cast_succ,_root_.zpow_add,zpow_one,mul_smul,ih,hfT]
 simp only [Qbn]
 congr 1
 · congr 1
   · congr 1
     let σ:Fin (ℓ^2) ≃ Fin (ℓ^2) :=
      { toFun:=fun b=>⟨(b.val+1) % (ℓ^2),Nat.mod_lt _ hℓ2pos⟩
        invFun:=fun b=>⟨(b.val+ℓ^2 - 1) % (ℓ^2),Nat.mod_lt _ hℓ2pos⟩
        left_inv:=fun b=>by
         ext; dsimp
         by_cases h:b.val+1 < ℓ^2
         · rw [Nat.mod_eq_of_lt h,show b.val+1+ℓ^2 - 1=b.val+ℓ^2 by omega,
            Nat.add_mod_right,Nat.mod_eq_of_lt b.isLt]
         · have hb:b.val+1=ℓ^2:=by omega
           rw [hb,Nat.mod_self,zero_add,Nat.mod_eq_of_lt (by omega)]; omega
        right_inv:=fun b=>by
         ext; dsimp
         by_cases h:b.val=0
         · have h1:(ℓ^2 - 1) % ℓ^2=ℓ^2 - 1:=Nat.mod_eq_of_lt (by omega)
           rw [h,zero_add,h1,show ℓ^2 - 1+1=ℓ^2 by omega,Nat.mod_self]
         · have h1:(b.val - 1) % ℓ^2=b.val - 1:=Nat.mod_eq_of_lt (by omega)
           rw [show b.val+ℓ^2 - 1=(b.val - 1)+ℓ^2 by omega,Nat.add_mod_right,
            h1,show b.val - 1+1=b.val by omega,Nat.mod_eq_of_lt b.isLt] }
     refine Fintype.sum_equiv σ _ _ fun b=>?_
     by_cases hg:b.val+1 < ℓ^2
     · have hσ:(σ b).val=b.val+1:=Nat.mod_eq_of_lt hg
       congr 1; ext; rw [QbD,QbD,ha,hσ]; push_cast; ring
     · have hd:b.val+1=ℓ^2:=by omega
       have hσ:(σ b).val=0:=by simp [σ,hd]
       have heq:Qs 1 (b.val:ℤ) (ℓ^2) (by norm_num) hℓ2pos • (Qt • z) =
         Qt • (Qs 1 ((σ b).val:ℤ) (ℓ^2) (by norm_num) hℓ2pos • z):=by
        ext
        have hc:((Qt • (Qs 1 ((σ b).val:ℤ) (ℓ^2) (by norm_num) hℓ2pos • z):ℍ):ℂ) =
          ((Qs 1 ((σ b).val:ℤ) (ℓ^2) (by norm_num) hℓ2pos • z:ℍ):ℂ)+1:=by
         change ((ModularGroup.T • _:ℍ):ℂ)=_
         rw [UpperHalfPlane.modular_T_smul,UpperHalfPlane.coe_vadd]; push_cast; ring
        rw [hc,QbD,QbD,ha,hσ]
        have hℓ0:(ℓ:ℂ)≠ 0:=Nat.cast_ne_zero.mpr hℓ.ne'
        have hh:(b.val:ℂ)+1=(ℓ:ℂ)^2:=by exact_mod_cast hd
        push_cast; field_simp [hℓ0]; linear_combination hh
       rw [heq,hfT]
   · congr 1
     refine Finset.sum_congr rfl fun b _=>?_
     congr 1
     have heq:Qs ℓ (b.1.val:ℤ) ℓ hℓ hℓ • (Qt • z) =
       Qt • (Qs ℓ (b.1.val:ℤ) ℓ hℓ hℓ • z):=by
      ext
      have hc:((Qt • (Qs ℓ (b.1.val:ℤ) ℓ hℓ hℓ • z):ℍ):ℂ) =
        ((Qs ℓ (b.1.val:ℤ) ℓ hℓ hℓ • z:ℍ):ℂ)+1:=by
       change ((ModularGroup.T • _:ℍ):ℂ)=_
       rw [UpperHalfPlane.modular_T_smul,UpperHalfPlane.coe_vadd]; push_cast; ring
      rw [hc,QbD,QbD,ha]
      have h0:(ℓ:ℂ)≠ 0:=Nat.cast_ne_zero.mpr hℓ.ne'
      push_cast; field_simp [h0]; ring
     rw [heq,hfT]
 · congr 1
   have heq:Qs (ℓ^2) 0 1 hℓ2pos (by norm_num) • (Qt • z) =
     (Qt^((ℓ^2:ℕ):ℤ)) • (Qs (ℓ^2) 0 1 hℓ2pos (by norm_num) • z):=by
    ext
    have he:(((Qt^((ℓ^2:ℕ):ℤ)) • (Qs (ℓ^2) 0 1 hℓ2pos (by norm_num) • z):ℍ):ℂ) =
      ((ℓ^2:ℕ):ℂ)+((Qs (ℓ^2) 0 1 hℓ2pos (by norm_num) • z:ℍ):ℂ):=by
     change (((ModularGroup.T^((ℓ^2:ℕ):ℤ)) • _:ℍ):ℂ)=_
     rw [UpperHalfPlane.modular_T_zpow_smul,UpperHalfPlane.coe_vadd]; norm_cast
    rw [he,QbD,QbD,ha]; ring
   rw [heq,hf]
open Finset CongruenceSubgroup in
lemma QmK (ℓ k:ℕ) (hℓ:Nat.Prime ℓ) (hℓ2:ℓ≠ 2) (hk:1≤ k)
    (f:ℍ→ ℂ)
    (hf:∀ γ∈ Gamma0 4,∀ w:ℍ,
      f (γ • w)=QE γ w^(2*k+1)*f w) (z:ℍ) :
    Qbn ℓ k hℓ.pos f (Qk • z) =
      QE Qk z^(2*k+1)*Qbn ℓ k hℓ.pos f z:=by
  have hℓpos:0 < ℓ:=hℓ.pos
  have hℓ2pos:0 < ℓ^2:=pow_pos hℓpos 2
  have hℓ0:(ℓ:ℂ)≠ 0:=Nat.cast_ne_zero.mpr hℓ.ne_zero
  have hjℓ0:(Real.sqrt (ℓ:ℝ):ℂ)≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hℓpos)).ne'
  have hjℓ_sq:(Real.sqrt (ℓ:ℝ):ℂ)^2=(ℓ:ℂ):=by
    rw [←Complex.ofReal_pow,Real.sq_sqrt (Nat.cast_nonneg ℓ),Complex.ofReal_natCast]
  have hℓ_odd:ℓ % 2=1:=by rcases hℓ.eq_two_or_odd with h | h <;> omega
  have hU:QF (ℓ:ℤ)≠ 0:=by simp only [QF]; split_ifs <;> simp
  have har:(QF (ℓ:ℤ))⁻¹^2=(Qx (ℓ:ℤ):ℂ):=by
    simp only [QF,Qx]; split_ifs <;> simp [Complex.I_sq]
  have hW:(Qx (ℓ:ℤ):ℂ)^2=1:=by simp only [Qx]; split_ifs <;> norm_num
  have hau:QE Qk z=Qv (4*(z:ℂ)+1):=by
    simp [QE,Qk,QF,Q2]
  let Idx:=Fin (ℓ^2) ⊕ {b:Fin ℓ // b.val≠ 0} ⊕ Unit
  let matR:Idx→ ℕ:=fun x =>
    match x with | Sum.inl _=>1 | Sum.inr (Sum.inl _)=>ℓ | Sum.inr (Sum.inr ())=>ℓ^2
  let matS:Idx→ ℕ:=fun x =>
    match x with | Sum.inl b=>b.val | Sum.inr (Sum.inl b)=>b.1.val | Sum.inr (Sum.inr ())=>0
  let matT:Idx→ ℕ:=fun x =>
    match x with | Sum.inl _=>ℓ^2 | Sum.inr (Sum.inl _)=>ℓ | Sum.inr (Sum.inr ())=>1
  have hH:∀ x:Idx,0 < matR x:=fun x=>by
    rcases x with _ | _ | _ <;> [norm_num; exact hℓpos; exact hℓ2pos]
  have hE:∀ x:Idx,0 < matT x:=fun x=>by
    rcases x with _ | _ | _ <;> [exact hℓ2pos; exact hℓpos; norm_num]
  let wBetaConst:ℂ :=
    (Qx (ℓ:ℤ):ℂ)^k*(ℓ:ℂ)^(k - 1) / (QF (ℓ:ℤ)*(Real.sqrt (ℓ:ℝ):ℂ))
  let wt:Idx→ ℂ:=fun x =>
    match x with
    | Sum.inl _=>((ℓ^2:ℕ):ℂ)⁻¹
    | Sum.inr (Sum.inl b)=>wBetaConst*(jacobiSym (b.1.val:ℤ) ℓ:ℂ)
    | Sum.inr (Sum.inr ())=>(ℓ:ℂ)^(2*k - 1)
  let term:Idx→ ℍ→ ℂ:=fun x w =>
    wt x*f (Qs (matR x) (matS x:ℤ) (matT x) (hH x) (hE x) • w)
  have hS:∀ w:ℍ,Qbn ℓ k hℓpos f w=∑ x:Idx,term x w:=by
    intro w
    dsimp only [Idx]
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_unique (ι:=Unit)]
    simp only [Qbn,term,wt,wBetaConst,matR,matS,matT,mul_sum,mul_assoc]
    ring
  have hB:∀ (γ:SL(2,ℤ)) (r s t r' s' t':ℕ) (hx:0 < r') (hD:0 < t'),
      γ∈ Gamma0 4→ 0 < γ 1 0 →
      !![(r:ℤ)+4*(s:ℤ),(s:ℤ); 4*(t:ℤ),(t:ℤ)] =
        γ.1*!![(r':ℤ),(s':ℤ); 0,(t':ℤ)] →
      QE γ (Qs r' (s':ℤ) t' hx hD • z)^(2*k+1) =
        (Qx (γ 1 1):ℂ)^k*(QF (γ 1 1))⁻¹*(jacobiSym (γ 1 0) (γ 1 1).natAbs:ℂ) *
          ((Real.sqrt ((t:ℝ) / (t':ℝ)):ℂ)^(2*k+1))*QE Qk z^(2*k+1):=by
    intro γ r s t r' s' t' hx hD hγ haA hc
    have hn:γ 0 0*γ 1 1 - γ 0 1*γ 1 0=1:=by
      have:=γ.2; rw [Matrix.det_fin_two] at this; exact this
    have hP:(γ 1 0).gcd (γ 1 1).natAbs=1:=by
      apply Nat.eq_one_of_dvd_one
      have h1:(((γ 1 0).gcd (γ 1 1).natAbs:ℕ):ℤ)∣ γ 1 0:=Int.gcd_dvd_left _ _
      have h2:(((γ 1 0).gcd (γ 1 1).natAbs:ℕ):ℤ)∣ γ 1 1 :=
        dvd_trans (Int.gcd_dvd_right _ _) (Int.natAbs_dvd.mpr dvd_rfl)
      have h3:(((γ 1 0).gcd (γ 1 1).natAbs:ℕ):ℤ)∣ γ 0 0*γ 1 1 - γ 0 1*γ 1 0 :=
        dvd_sub (dvd_mul_of_dvd_right h2 _) (dvd_mul_of_dvd_right h1 _)
      rw [hn] at h3
      exact Int.ofNat_dvd.mp h3
    have h8:Q2 (γ 1 0) (γ 1 1)=jacobiSym (γ 1 0) (γ 1 1).natAbs:=by
      simp [Q2,show γ 1 0≠ 0 by omega,show ¬ (γ 1 0 < 0) by omega]
    have h7:(jacobiSym (γ 1 0) (γ 1 1).natAbs:ℂ)^(2*k+1) =
        (jacobiSym (γ 1 0) (γ 1 1).natAbs:ℂ):=by
      have hj:(jacobiSym (γ 1 0) (γ 1 1).natAbs:ℂ)^2=1:=by
        exact_mod_cast jacobiSym.sq_one hP
      rw [pow_succ,pow_mul,hj,one_pow,one_mul]
    have haq:(QF (γ 1 1))⁻¹^(2*k+1) =
        (Qx (γ 1 1):ℂ)^k*(QF (γ 1 1))⁻¹:=by
      have hj:(QF (γ 1 1))⁻¹^2=(Qx (γ 1 1):ℂ):=by
        simp only [QF,Qx]; split_ifs <;> simp [Complex.I_sq]
      rw [pow_succ,pow_mul,hj]
    have hag:=Qfu hx hD hc z
    have hap:0 < (t:ℝ) / (t':ℝ):=by
      have haB:0 < t:=by
        have hh:4*(t:ℤ)=γ 1 0*(r':ℤ):=by
          have:=congr_arg (fun M=>M 1 0) hc
          simpa [Matrix.mul_apply,Fin.sum_univ_two] using this
        have haE:(0:ℤ) < r':=by exact_mod_cast hx
        have haw:(0:ℤ) < t:=by nlinarith
        exact_mod_cast haw
      positivity
    have haf:Qv ((γ 1 0:ℂ)*((Qs r' (s':ℤ) t' hx hD • z:ℍ):ℂ)+(γ 1 1:ℂ)) =
        (Real.sqrt ((t:ℝ) / (t':ℝ)):ℂ)*QE Qk z:=by
      rw [hag,hau,show ((t:ℂ) / (t':ℂ))=(((t:ℝ) / (t':ℝ):ℝ):ℂ) by push_cast; rfl]
      exact QlU hap _
    simp only [QE,h8,haf,mul_pow,haq,h7]
    ring
  have hz:∀ (a:ℤ) (e:ℕ),a % 2=1→ (e=0∨ ¬ (ℓ:ℤ)∣ a) →
      Int.gcd a (4*((ℓ^e:ℕ):ℤ))=1:=by
    intro a e ha he
    set g:=Int.gcd a (4*((ℓ^e:ℕ):ℤ))
    have haj:g∣ 4*ℓ^e:=by
      have h:=Int.gcd_dvd_right a (4*((ℓ^e:ℕ):ℤ))
      exact Int.ofNat_dvd.mp (by push_cast at h ⊢; exact h)
    have h2:¬ 2∣ g:=fun ⟨t,ht⟩=>by
      have:(2:ℤ)∣ a:=dvd_trans ⟨t,by exact_mod_cast ht⟩ (Int.gcd_dvd_left _ _)
      omega
    have haa:Nat.Coprime g 4:=by
      rw [show (4:ℕ)=2^2 by norm_num]
      exact ((Nat.prime_two.coprime_iff_not_dvd).mpr h2).symm.pow_right 2
    have hdℓ:g∣ ℓ^e:=haa.dvd_of_dvd_mul_left haj
    rcases he with rfl | h9
    · exact Nat.eq_one_of_dvd_one (by simpa using hdℓ)
    · have hℓg:¬ ℓ∣ g:=fun ⟨t,ht⟩ =>
        h9 (dvd_trans ⟨t,by exact_mod_cast ht⟩ (Int.gcd_dvd_left _ _))
      have hgℓ:Nat.Coprime g (ℓ^e):=((hℓ.coprime_iff_not_dvd).mpr hℓg).symm.pow_right e
      exact Nat.eq_one_of_dvd_one (hgℓ ▸ Nat.dvd_gcd dvd_rfl hdℓ)
  have hax:∀ x:Idx,∃ (y:Idx) (γ:SL(2,ℤ)),
      γ∈ Gamma0 4 ∧
      !![(matR x:ℤ)+4*(matS x:ℤ),(matS x:ℤ); 4*(matT x:ℤ),(matT x:ℤ)] =
        γ.1*!![(matR y:ℤ),(matS y:ℤ); 0,(matT y:ℤ)] ∧
      term x (Qk • z)=QE Qk z^(2*k+1)*term y z:=by
    intro x
    rcases x with b | b | u
    ·
      by_cases hK:((ℓ^2:ℕ):ℤ)∣ (1+4*(b.val:ℤ))
      ·
        have hg:Int.gcd ((1+4*(b.val:ℤ)) / ((ℓ^2:ℕ):ℤ))
            (4*(((ℓ^2:ℕ):ℤ) / ((ℓ^2:ℕ):ℤ)))=1:=by
          rw [Int.ediv_self (by positivity)]
          refine hz _ 0 ?_ (Or.inl rfl)
          have hmul:=Int.mul_ediv_cancel' hK
          by_contra h
          have h0:((1+4*(b.val:ℤ)) / ((ℓ^2:ℕ):ℤ)) % 2=0:=by omega
          have:(((ℓ^2:ℕ):ℤ)*((1+4*(b.val:ℤ)) / ((ℓ^2:ℕ):ℤ))) % 2=0:=by
            rw [Int.mul_emod,h0]; norm_num
          rw [hmul] at this; omega
        obtain ⟨γ,s',hγ,hq,ho,_,hh,hc⟩ :=
          Qdm (p:=1+4*(b.val:ℤ)) (q:=(b.val:ℤ))
            (r:=((ℓ^2:ℕ):ℤ)) (s:=((ℓ^2:ℕ):ℤ))
            (g:=((ℓ^2:ℕ):ℤ)) (D:=((ℓ^2:ℕ):ℤ))
            (by positivity) (by positivity) dvd_rfl hK dvd_rfl (by ring) hg
        have hG:((ℓ^2:ℕ):ℤ) / ((ℓ^2:ℕ):ℤ)=1:=Int.ediv_self (by positivity)
        have hak:s'=0:=by rw [hG] at ho; omega
        rw [hG,mul_one] at hh
        rw [hG,hak] at hc
        have hγ11:γ 1 1=((ℓ^2:ℕ):ℤ):=by
          have:=congr_arg (fun M=>M 1 1) hc
          simpa [Matrix.mul_apply,Fin.sum_univ_two] using this.symm
        have hγ11_mod4:γ 1 1 % 4=1:=by
          rw [hγ11]; push_cast
          have:(ℓ:ℤ) % 4=1∨ (ℓ:ℤ) % 4=3:=by omega
          rcases this with h | h <;> (rw [sq,Int.mul_emod,h]; norm_num)
        have hi:!![((1:ℕ):ℤ)+4*(b.val:ℤ),(b.val:ℤ);
              4*((ℓ^2:ℕ):ℤ),((ℓ^2:ℕ):ℤ)] =
            γ.1*!![((ℓ^2:ℕ):ℤ),((0:ℕ):ℤ); 0,((1:ℕ):ℤ)]:=by simpa using hc
        refine ⟨Sum.inr (Sum.inr ()),γ,hγ,hi,?_⟩
        simp only [term,wt,matR,matS,matT]
        rw [Qc0 (by norm_num) hℓ2pos hℓ2pos (by norm_num) hi z,
          hf γ hγ _,hB γ 1 b.val (ℓ^2) (ℓ^2) 0 1 hℓ2pos (by norm_num) hγ (by omega)
            hi]
        have hO:jacobiSym 4 (γ 1 1).natAbs=1 :=
          jacobiSym.at_four (Nat.odd_iff.mpr (by omega))
        have hu:(Real.sqrt (((ℓ^2:ℕ):ℝ) / ((1:ℕ):ℝ)):ℂ)=(ℓ:ℂ):=by
          simp [Real.sqrt_sq (Nat.cast_nonneg ℓ)]
        rw [hh,hO,hu]
        simp only [Qx,QF,hγ11_mod4,↓reduceIte,Int.cast_one,inv_one,one_pow,one_mul]
        have hv:(((ℓ^2:ℕ):ℂ))⁻¹*(ℓ:ℂ)^(2*k+1)=(ℓ:ℂ)^(2*k - 1):=by
          have hR:2*k+1=(2*k - 1)+2:=by omega
          rw [Nat.cast_pow,hR,pow_add]; field_simp [hℓ0]
        linear_combination QE Qk z^(2*k+1) *
          f (Qs (ℓ^2) 0 1 hℓ2pos (by norm_num) • z)*hv
      · by_cases hA:(ℓ:ℤ)∣ (1+4*(b.val:ℤ))
        ·
          have hℓ2_div:((ℓ^2:ℕ):ℤ) / (ℓ:ℤ)=(ℓ:ℤ):=by
            rw [Nat.cast_pow,sq,Int.mul_ediv_cancel_left _ (by positivity)]
          have hg:Int.gcd ((1+4*(b.val:ℤ)) / (ℓ:ℤ))
              (4*(((ℓ^2:ℕ):ℤ) / (ℓ:ℤ)))=1:=by
            rw [hℓ2_div]
            have h1:=hz ((1+4*(b.val:ℤ)) / (ℓ:ℤ)) 1 (by
              have hmul:=Int.mul_ediv_cancel' hA
              by_contra h
              have h0:((1+4*(b.val:ℤ)) / (ℓ:ℤ)) % 2=0:=by omega
              have:((ℓ:ℤ)*((1+4*(b.val:ℤ)) / (ℓ:ℤ))) % 2=0:=by
                rw [Int.mul_emod,h0]; norm_num
              rw [hmul] at this; omega) (Or.inr fun ⟨m,hm⟩=>by
              apply hK; refine ⟨m,?_⟩
              have hmul:=Int.mul_ediv_cancel' hA
              rw [hm] at hmul; push_cast; linarith)
            simpa using h1
          have hℓ_dvd_ℓ2:(ℓ:ℤ)∣ ((ℓ^2:ℕ):ℤ):=⟨(ℓ:ℤ),by push_cast; ring⟩
          obtain ⟨γ,s',hγ,hq,ho,_,hh,hc⟩ :=
            Qdm (p:=1+4*(b.val:ℤ)) (q:=(b.val:ℤ))
              (r:=((ℓ^2:ℕ):ℤ)) (s:=((ℓ^2:ℕ):ℤ))
              (g:=(ℓ:ℤ)) (D:=((ℓ^2:ℕ):ℤ))
              (by positivity) (by positivity) hℓ_dvd_ℓ2 hA hℓ_dvd_ℓ2 (by ring) hg
          rw [hℓ2_div] at ho hh hc
          have haz:s'≠ 0:=by
            intro h6
            rw [h6] at hc
            have haC:(b.val:ℤ)=γ 0 1*(ℓ:ℤ):=by
              have:=congr_arg (fun M=>M 0 1) hc
              simpa [Matrix.mul_apply,Fin.sum_univ_two] using this
            have hℓb:(ℓ:ℤ)∣ (b.val:ℤ):=⟨γ 0 1,by linarith⟩
            have hℓ1:(ℓ:ℤ)∣ 1:=by
              have:(1:ℤ)=(1+4*(b.val:ℤ)) - 4*(b.val:ℤ):=by ring
              rw [this]; exact dvd_sub hA (dvd_mul_of_dvd_right hℓb 4)
            have ham:ℓ∣ 1:=Int.ofNat_dvd.mp hℓ1
            have:=Nat.le_of_dvd (by norm_num) ham; have:=hℓ.one_lt; omega
          let b':{u:Fin ℓ // u.val≠ 0}:=⟨⟨s'.toNat,by omega⟩,by dsimp; omega⟩
          have hw:(b'.1.val:ℤ)=s':=Int.toNat_of_nonneg hq
          rw [←hw] at hc
          have hγ11:γ 1 1=(ℓ:ℤ) - 4*(b'.1.val:ℤ):=by
            have hX:((ℓ^2:ℕ):ℤ)=γ 1 0*(b'.1.val:ℤ)+γ 1 1*(ℓ:ℤ):=by
              have:=congr_arg (fun M=>M 1 1) hc
              simpa [Matrix.mul_apply,Fin.sum_univ_two] using this
            rw [hh] at hX
            have:(ℓ:ℤ)*γ 1 1=(ℓ:ℤ)*((ℓ:ℤ) - 4*(b'.1.val:ℤ)):=by
              push_cast at hX; linarith
            exact mul_left_cancel₀ (by positivity) this
          have hγ11_mod4:γ 1 1 % 4=(ℓ:ℤ) % 4:=by rw [hγ11]; omega
          have hl:jacobiSym (4*(ℓ:ℤ)) (γ 1 1).natAbs=jacobiSym (b'.1.val:ℤ) ℓ:=by
            rw [Qjx hℓ hℓ2 hγ11_mod4,hγ11]
            have hab:jacobiSym ((ℓ:ℤ) - 4*(b'.1.val:ℤ)) ℓ =
                jacobiSym ((-1:ℤ)*(4*(b'.1.val:ℤ))) ℓ:=by
              apply jacobiSym.mod_left'
              have:(ℓ:ℤ) - 4*(b'.1.val:ℤ)=(-1:ℤ)*(4*(b'.1.val:ℤ))+(ℓ:ℤ)*1:=by ring
              rw [this,Int.add_mul_emod_self_left]
            have hYℓ:Odd ℓ:=Nat.odd_iff.mpr hℓ_odd
            rw [hab,jacobiSym.mul_left,jacobiSym.mul_left,jacobiSym.at_four hYℓ,one_mul,
              jacobiSym.at_neg_one hYℓ]
            have hae:ZMod.χ₄ (ℓ:ZMod 4)=Qx (ℓ:ℤ):=by
              have:ℓ % 4=1∨ ℓ % 4=3:=by omega
              rcases this with h1 | h3
              · rw [ZMod.χ₄_nat_one_mod_four h1]; simp [Qx,show (ℓ:ℤ) % 4=1 by omega]
              · rw [ZMod.χ₄_nat_three_mod_four h3]; simp [Qx,show (ℓ:ℤ) % 4≠ 1 by omega]
            rw [hae,←mul_assoc,←sq]
            have hai:Qx (ℓ:ℤ)^2=1:=by simp only [Qx]; split_ifs <;> norm_num
            rw [hai,one_mul]
          have hi:!![((1:ℕ):ℤ)+4*(b.val:ℤ),(b.val:ℤ);
                4*((ℓ^2:ℕ):ℤ),((ℓ^2:ℕ):ℤ)] =
              γ.1*!![(ℓ:ℤ),(b'.1.val:ℤ); 0,(ℓ:ℤ)]:=by simpa using hc
          refine ⟨Sum.inr (Sum.inl b'),γ,hγ,hi,?_⟩
          simp only [term,wt,wBetaConst,matR,matS,matT]
          rw [Qc0 (by norm_num) hℓ2pos hℓpos hℓpos hi z,
            hf γ hγ _,hB γ 1 b.val (ℓ^2) ℓ b'.1.val ℓ hℓpos hℓpos hγ (by omega) hi]
          have hu:(Real.sqrt (((ℓ^2:ℕ):ℝ) / (ℓ:ℝ)):ℂ)=(Real.sqrt (ℓ:ℝ):ℂ):=by
            congr 1; congr 1; push_cast; rw [sq,mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hℓ.ne_zero)]
          rw [hh,hl,hu]
          have hJ:Qx (γ 1 1)=Qx (ℓ:ℤ):=by simp [Qx,hγ11_mod4]
          have hF:QF (γ 1 1)=QF (ℓ:ℤ):=by simp [QF,hγ11_mod4]
          rw [hJ,hF]
          have hM:(Real.sqrt (ℓ:ℝ):ℂ)^(2*k+1)=(ℓ:ℂ)^k*(Real.sqrt (ℓ:ℝ):ℂ):=by
            rw [pow_succ,pow_mul,hjℓ_sq]
          rw [hM]
          have hL:(((ℓ^2:ℕ):ℂ))⁻¹*((QF (ℓ:ℤ))⁻¹*((ℓ:ℂ)^k*(Real.sqrt (ℓ:ℝ):ℂ))) =
              (ℓ:ℂ)^(k - 1) / (QF (ℓ:ℤ)*(Real.sqrt (ℓ:ℝ):ℂ)):=by
            have had:k=(k - 1)+1:=by omega
            rw [Nat.cast_pow]
            field_simp [hℓ0,hU,hjℓ0]
            calc (ℓ:ℂ)^k*(Real.sqrt (ℓ:ℝ):ℂ)^2
                = (ℓ:ℂ)^k*(ℓ:ℂ):=by rw [hjℓ_sq]
              _=(ℓ:ℂ)^((k - 1)+1)*(ℓ:ℂ):=by rw [←had]
              _=(ℓ:ℂ)^2*(ℓ:ℂ)^(k - 1):=by rw [pow_succ]; ring
          calc (((ℓ^2:ℕ):ℂ))⁻¹ *
                ((Qx (ℓ:ℤ):ℂ)^k*(QF (ℓ:ℤ))⁻¹*(jacobiSym (b'.1.val:ℤ) ℓ:ℂ) *
                  ((ℓ:ℂ)^k*(Real.sqrt (ℓ:ℝ):ℂ))*QE Qk z^(2*k+1) *
                  f (Qs ℓ (b'.1.val:ℤ) ℓ hℓpos hℓpos • z))
              = QE Qk z^(2*k+1) *
                ((Qx (ℓ:ℤ):ℂ)^k *
                  ((((ℓ^2:ℕ):ℂ))⁻¹*((QF (ℓ:ℤ))⁻¹*((ℓ:ℂ)^k*(Real.sqrt (ℓ:ℝ):ℂ)))) *
                  (jacobiSym (b'.1.val:ℤ) ℓ:ℂ) *
                  f (Qs ℓ (b'.1.val:ℤ) ℓ hℓpos hℓpos • z)):=by ring
            _=QE Qk z^(2*k+1) *
                ((Qx (ℓ:ℤ):ℂ)^k*(ℓ:ℂ)^(k - 1) / (QF (ℓ:ℤ)*(Real.sqrt (ℓ:ℝ):ℂ)) *
                  (jacobiSym (b'.1.val:ℤ) ℓ:ℂ) *
                  f (Qs ℓ (b'.1.val:ℤ) ℓ hℓpos hℓpos • z)):=by rw [hL]; ring
        ·
          have hg:Int.gcd ((1+4*(b.val:ℤ)) / 1) (4*(((ℓ^2:ℕ):ℤ) / 1))=1:=by
            simp only [Int.ediv_one]
            exact hz (1+4*(b.val:ℤ)) 2 (by omega) (Or.inr hA)
          obtain ⟨γ,s',hγ,hq,ho,hp,hh,hc⟩ :=
            Qdm (p:=1+4*(b.val:ℤ)) (q:=(b.val:ℤ))
              (r:=((ℓ^2:ℕ):ℤ)) (s:=((ℓ^2:ℕ):ℤ))
              (g:=1) (D:=((ℓ^2:ℕ):ℤ))
              (by positivity) (by norm_num) (one_dvd _) (one_dvd _) (one_dvd _) (by ring) hg
          simp only [Int.ediv_one] at ho hp hh hc
          let b':Fin (ℓ^2):=⟨s'.toNat,by omega⟩
          have hw:(b'.val:ℤ)=s':=Int.toNat_of_nonneg hq
          rw [←hw] at hc
          have hγ11_mod4:γ 1 1 % 4=1:=by
            have hn:γ 0 0*γ 1 1 - γ 0 1*γ 1 0=1:=by
              have:=γ.2; rw [Matrix.det_fin_two] at this; exact this
            rw [hp,hh] at hn
            have:(1+4*(b.val:ℤ))*γ 1 1 - γ 0 1*(4*((ℓ^2:ℕ):ℤ)) =
                γ 1 1+4*((b.val:ℤ)*γ 1 1 - γ 0 1*((ℓ^2:ℕ):ℤ)):=by ring
            omega
          have hl:jacobiSym (4*((ℓ^2:ℕ):ℤ)) (γ 1 1).natAbs=1:=by
            have hP:Int.gcd (2*(ℓ:ℤ)) (γ 1 1).natAbs=1:=by
              have hn:γ 0 0*γ 1 1 - γ 0 1*γ 1 0=1:=by
                have:=γ.2; rw [Matrix.det_fin_two] at this; exact this
              rw [hh] at hn
              apply Nat.eq_one_of_dvd_one
              have h1:((Int.gcd (2*(ℓ:ℤ)) (γ 1 1).natAbs:ℕ):ℤ)∣ 4*((ℓ^2:ℕ):ℤ) :=
                dvd_trans (Int.gcd_dvd_left _ _) ⟨2*(ℓ:ℤ),by push_cast; ring⟩
              have h2:((Int.gcd (2*(ℓ:ℤ)) (γ 1 1).natAbs:ℕ):ℤ)∣ γ 1 1 :=
                dvd_trans (Int.gcd_dvd_right _ _) (Int.natAbs_dvd.mpr dvd_rfl)
              have h3:((Int.gcd (2*(ℓ:ℤ)) (γ 1 1).natAbs:ℕ):ℤ) ∣
                  γ 0 0*γ 1 1 - γ 0 1*(4*((ℓ^2:ℕ):ℤ)) :=
                dvd_sub (dvd_mul_of_dvd_right h2 _) (dvd_mul_of_dvd_right h1 _)
              rw [hn] at h3
              exact Int.ofNat_dvd.mp h3
            rw [show (4*((ℓ^2:ℕ):ℤ))=(2*(ℓ:ℤ))^2 by push_cast; ring]
            exact jacobiSym.sq_one' hP
          have hi:!![((1:ℕ):ℤ)+4*(b.val:ℤ),(b.val:ℤ);
                4*((ℓ^2:ℕ):ℤ),((ℓ^2:ℕ):ℤ)] =
              γ.1*!![((1:ℕ):ℤ),(b'.val:ℤ); 0,((ℓ^2:ℕ):ℤ)]:=by simpa using hc
          refine ⟨Sum.inl b',γ,hγ,hi,?_⟩
          simp only [term,wt,matR,matS,matT]
          rw [Qc0 (by norm_num) hℓ2pos (by norm_num) hℓ2pos hi z,
            hf γ hγ _,hB γ 1 b.val (ℓ^2) 1 b'.val (ℓ^2) (by norm_num) hℓ2pos hγ
              (by omega) hi]
          rw [hh,hl,div_self (Nat.cast_ne_zero.mpr hℓ2pos.ne'),Real.sqrt_one]
          simp only [Qx,QF,hγ11_mod4,↓reduceIte,Int.cast_one,inv_one,one_pow,
            Complex.ofReal_one,one_mul,mul_one]
          ring
    ·
      have hg:Int.gcd (((ℓ:ℤ)+4*(b.1.val:ℤ)) / 1) (4*((ℓ:ℤ) / 1))=1:=by
        simp only [Int.ediv_one]
        have h1:=hz ((ℓ:ℤ)+4*(b.1.val:ℤ)) 1 (by omega) (Or.inr fun hd=>by
          have hC:(ℓ:ℤ)∣ 4*(b.1.val:ℤ):=by
            have:4*(b.1.val:ℤ)=((ℓ:ℤ)+4*(b.1.val:ℤ)) - (ℓ:ℤ):=by ring
            rw [this]; exact dvd_sub hd dvd_rfl
          have hah:ℓ∣ 4*b.1.val:=Int.ofNat_dvd.mp (by push_cast; exact hC)
          rcases hℓ.dvd_mul.mp hah with h4 | hb
          · have hay:=Nat.le_of_dvd (by norm_num) h4
            have:ℓ=2∨ ℓ=3:=by have:=hℓ.two_le; omega
            rcases this with rfl | rfl
            · exact hℓ2 rfl
            · norm_num at h4
          · exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero b.2) b.1.isLt hb)
        simpa using h1
      obtain ⟨γ,s',hγ,hq,ho,hp,hh,hc⟩ :=
        Qdm (p:=(ℓ:ℤ)+4*(b.1.val:ℤ)) (q:=(b.1.val:ℤ))
          (r:=(ℓ:ℤ)) (s:=(ℓ:ℤ)) (g:=1) (D:=((ℓ^2:ℕ):ℤ))
          (by positivity) (by norm_num) (one_dvd _) (one_dvd _) (one_dvd _)
          (by push_cast; ring) hg
      simp only [Int.ediv_one] at ho hp hh hc
      let b':Fin (ℓ^2):=⟨s'.toNat,by omega⟩
      have hw:(b'.val:ℤ)=s':=Int.toNat_of_nonneg hq
      rw [←hw] at hc
      have hn:γ 0 0*γ 1 1 - γ 0 1*γ 1 0=1:=by
        have:=γ.2; rw [Matrix.det_fin_two] at this; exact this
      rw [hp,hh] at hn
      have hγ11_mod4:γ 1 1 % 4=(ℓ:ℤ) % 4:=by
        have h1:((ℓ:ℤ)*γ 1 1) % 4=1:=by
          have:(ℓ:ℤ)*γ 1 1=1+4*(γ 0 1*(ℓ:ℤ) - (b.1.val:ℤ)*γ 1 1):=by linarith
          omega
        have hℓ4:(ℓ:ℤ) % 4=1∨ (ℓ:ℤ) % 4=3:=by omega
        have hy:γ 1 1 % 4=1∨ γ 1 1 % 4=3:=by
          have:=QcG hγ; omega
        rcases hℓ4 with hℓ4 | hℓ4 <;> rcases hy with hy | hy
        · omega
        · rw [Int.mul_emod,hℓ4,hy] at h1; norm_num at h1
        · rw [Int.mul_emod,hℓ4,hy] at h1; norm_num at h1
        · omega
      have hl:jacobiSym (4*(ℓ:ℤ)) (γ 1 1).natAbs=Qx (ℓ:ℤ)*jacobiSym (b.1.val:ℤ) ℓ:=by
        rw [Qjx hℓ hℓ2 hγ11_mod4]
        congr 1
        have han:(4*(b.1.val:ℤ)*γ 1 1) % (ℓ:ℤ)=1 % (ℓ:ℤ):=by
          have:4*(b.1.val:ℤ)*γ 1 1=1+(ℓ:ℤ)*(4*γ 0 1 - γ 1 1):=by linarith
          rw [this,Int.add_mul_emod_self_left]
        have hV:=jacobiSym.mod_left' (b:=ℓ) han
        rw [jacobiSym.one_left,jacobiSym.mul_left,jacobiSym.mul_left,
          jacobiSym.at_four (Nat.odd_iff.mpr hℓ_odd),one_mul] at hV
        have hQ:Int.gcd (b.1.val:ℤ) ℓ=1:=by
          have:Nat.Coprime b.1.val ℓ :=
            (hℓ.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero b.2) b.1.isLt)).symm
          exact_mod_cast this
        calc jacobiSym (γ 1 1) ℓ
            = jacobiSym (b.1.val:ℤ) ℓ*(jacobiSym (b.1.val:ℤ) ℓ*jacobiSym (γ 1 1) ℓ):=by
              rw [←mul_assoc,←sq,jacobiSym.sq_one hQ,one_mul]
          _=jacobiSym (b.1.val:ℤ) ℓ:=by rw [hV,mul_one]
      have hal:(jacobiSym (b.1.val:ℤ) ℓ:ℂ)*(jacobiSym (b.1.val:ℤ) ℓ:ℂ)=1:=by
        have hQ:Int.gcd (b.1.val:ℤ) ℓ=1:=by
          have:Nat.Coprime b.1.val ℓ :=
            (hℓ.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero b.2) b.1.isLt)).symm
          exact_mod_cast this
        have:=jacobiSym.sq_one hQ; rw [sq] at this; exact_mod_cast this
      have hi:!![(ℓ:ℤ)+4*(b.1.val:ℤ),(b.1.val:ℤ); 4*(ℓ:ℤ),(ℓ:ℤ)] =
          γ.1*!![((1:ℕ):ℤ),(b'.val:ℤ); 0,((ℓ^2:ℕ):ℤ)]:=by simpa using hc
      refine ⟨Sum.inl b',γ,hγ,hi,?_⟩
      simp only [term,wt,wBetaConst,matR,matS,matT]
      rw [Qc0 hℓpos hℓpos (by norm_num) hℓ2pos hi z,
        hf γ hγ _,hB γ ℓ b.1.val ℓ 1 b'.val (ℓ^2) (by norm_num) hℓ2pos hγ (by omega)
          hi]
      have hu:(Real.sqrt ((ℓ:ℝ) / ((ℓ^2:ℕ):ℝ)):ℂ)=(Real.sqrt (ℓ:ℝ):ℂ)⁻¹:=by
        rw [Nat.cast_pow,sq,div_mul_eq_div_div,div_self (Nat.cast_ne_zero.mpr hℓ.ne_zero),
          one_div,Real.sqrt_inv,Complex.ofReal_inv]
      rw [hh,hl,hu]
      have hJ:Qx (γ 1 1)=Qx (ℓ:ℤ):=by simp [Qx,hγ11_mod4]
      have hF:QF (γ 1 1)=QF (ℓ:ℤ):=by simp [QF,hγ11_mod4]
      rw [hJ,hF]
      have hM:((Real.sqrt (ℓ:ℝ):ℂ)⁻¹)^(2*k+1) =
          ((ℓ:ℂ)^k*(Real.sqrt (ℓ:ℝ):ℂ))⁻¹:=by
        rw [inv_pow,pow_succ,pow_mul,hjℓ_sq]
      rw [hM]
      have hao:(Qx (ℓ:ℤ):ℂ)^k*(Qx (ℓ:ℤ):ℂ)^k=1:=by
        rw [←mul_pow,←sq,hW,one_pow]
      have hL:((Qx (ℓ:ℤ):ℂ)^k*(ℓ:ℂ)^(k - 1) / (QF (ℓ:ℤ)*(Real.sqrt (ℓ:ℝ):ℂ))) *
          (jacobiSym (b.1.val:ℤ) ℓ:ℂ) *
          ((Qx (ℓ:ℤ):ℂ)^k*(QF (ℓ:ℤ))⁻¹*((Qx (ℓ:ℤ):ℂ)*(jacobiSym (b.1.val:ℤ) ℓ:ℂ)) *
            ((ℓ:ℂ)^k*(Real.sqrt (ℓ:ℝ):ℂ))⁻¹)=(((ℓ^2:ℕ):ℂ))⁻¹:=by
        have hN :
            ((Qx (ℓ:ℤ):ℂ)^k*(ℓ:ℂ)^(k - 1) / (QF (ℓ:ℤ)*(Real.sqrt (ℓ:ℝ):ℂ))) *
              (jacobiSym (b.1.val:ℤ) ℓ:ℂ) *
              ((Qx (ℓ:ℤ):ℂ)^k*(QF (ℓ:ℤ))⁻¹ *
                ((Qx (ℓ:ℤ):ℂ)*(jacobiSym (b.1.val:ℤ) ℓ:ℂ)) *
                ((ℓ:ℂ)^k*(Real.sqrt (ℓ:ℝ):ℂ))⁻¹) =
            ((Qx (ℓ:ℤ):ℂ)^k*(Qx (ℓ:ℤ):ℂ)^k) *
              ((jacobiSym (b.1.val:ℤ) ℓ:ℂ)*(jacobiSym (b.1.val:ℤ) ℓ:ℂ)) *
              ((Qx (ℓ:ℤ):ℂ)*(QF (ℓ:ℤ))⁻¹^2) *
              ((ℓ:ℂ)^(k - 1) / ((ℓ:ℂ)^k*(Real.sqrt (ℓ:ℝ):ℂ)^2)):=by
          field_simp [hU,hjℓ0,hℓ0]
        rw [hN,hao,hal,har,one_mul,one_mul,←sq,hW,one_mul,hjℓ_sq,
          Nat.cast_pow,show (ℓ:ℂ)^k=(ℓ:ℂ)^(k - 1)*(ℓ:ℂ) by
            rw [←pow_succ,Nat.sub_add_cancel hk]]
        field_simp [hℓ0]
      rw [Int.cast_mul]
      linear_combination QE Qk z^(2*k+1) *
        f (Qs 1 (b'.val:ℤ) (ℓ^2) (by norm_num) hℓ2pos • z)*hL
    ·
      cases u
      have hg:Int.gcd (((ℓ^2:ℕ):ℤ) / 1) (4*((1:ℤ) / 1))=1:=by
        simp only [Int.ediv_one]
        refine hz _ 0 ?_ (Or.inl rfl)
        have hℓZ:(ℓ:ℤ) % 2=1:=by omega
        rw [Nat.cast_pow,sq,Int.mul_emod,hℓZ]; norm_num
      obtain ⟨γ,s',hγ,hq,ho,hp,hh,hc⟩ :=
        Qdm (p:=((ℓ^2:ℕ):ℤ)) (q:=0)
          (r:=1) (s:=1) (g:=1) (D:=((ℓ^2:ℕ):ℤ))
          (by positivity) (by norm_num) (one_dvd _) (one_dvd _) (one_dvd _) (by ring) hg
      simp only [Int.ediv_one,mul_one] at ho hp hh hc
      let b':Fin (ℓ^2):=⟨s'.toNat,by omega⟩
      have hw:(b'.val:ℤ)=s':=Int.toNat_of_nonneg hq
      rw [←hw] at hc
      have hi:!![((ℓ^2:ℕ):ℤ)+4*((0:ℕ):ℤ),((0:ℕ):ℤ);
            4*((1:ℕ):ℤ),((1:ℕ):ℤ)] =
          γ.1*!![((1:ℕ):ℤ),(b'.val:ℤ); 0,((ℓ^2:ℕ):ℤ)]:=by simpa using hc
      have hγ11_mod4:γ 1 1 % 4=1:=by
        have hn:γ 0 0*γ 1 1 - γ 0 1*γ 1 0=1:=by
          have:=γ.2; rw [Matrix.det_fin_two] at this; exact this
        rw [hp,hh] at hn
        have hℓ2_mod4:((ℓ^2:ℕ):ℤ) % 4=1:=by
          push_cast
          have:(ℓ:ℤ) % 4=1∨ (ℓ:ℤ) % 4=3:=by omega
          rcases this with h | h <;> (rw [sq,Int.mul_emod,h]; norm_num)
        have h1:(((ℓ^2:ℕ):ℤ)*γ 1 1) % 4=1:=by
          have:((ℓ^2:ℕ):ℤ)*γ 1 1=1+4*γ 0 1:=by linarith
          omega
        rw [Int.mul_emod,hℓ2_mod4] at h1
        omega
      have hO:jacobiSym 4 (γ 1 1).natAbs=1 :=
        jacobiSym.at_four (Nat.odd_iff.mpr (by have:=QcG hγ; omega))
      refine ⟨Sum.inl b',γ,hγ,hi,?_⟩
      simp only [term,wt,matR,matS,matT]
      rw [Qc0 hℓ2pos (by norm_num) (by norm_num) hℓ2pos hi z,
        hf γ hγ _,hB γ (ℓ^2) 0 1 1 b'.val (ℓ^2) (by norm_num) hℓ2pos hγ (by omega)
          hi]
      have hu:(Real.sqrt (((1:ℕ):ℝ) / ((ℓ^2:ℕ):ℝ)):ℂ)=(ℓ:ℂ)⁻¹:=by
        rw [Nat.cast_one,Nat.cast_pow,one_div,Real.sqrt_inv,Real.sqrt_sq (Nat.cast_nonneg ℓ),
          Complex.ofReal_inv,Complex.ofReal_natCast]
      rw [hh,hO,hu]
      simp only [Qx,QF,hγ11_mod4,↓reduceIte,Int.cast_one,inv_one,one_pow,one_mul]
      have hv:(ℓ:ℂ)^(2*k - 1)*((ℓ:ℂ)⁻¹)^(2*k+1)=(((ℓ^2:ℕ):ℂ))⁻¹:=by
        have hR:2*k+1=(2*k - 1)+2:=by omega
        rw [inv_pow,hR,pow_add,Nat.cast_pow]; field_simp [hℓ0]
      linear_combination QE Qk z^(2*k+1) *
        f (Qs 1 (b'.val:ℤ) (ℓ^2) (by norm_num) hℓ2pos • z)*hv
  choose φ γφ hγφ_mem hγφ_fact hγφ_term using hax
  have hat:Function.Injective φ:=by
    intro x1 x2 hφ
    have hT:∀ x:Idx,
        !![(matR x:ℤ)+4*(matS x:ℤ),(matS x:ℤ); 4*(matT x:ℤ),(matT x:ℤ)] =
        !![(matR x:ℤ),(matS x:ℤ); 0,(matT x:ℤ)]*Qk.1:=by
      intro x; ext i j; fin_cases i <;> fin_cases j <;>
        simp [Qk,Matrix.mul_apply,Fin.sum_univ_two] <;> ring
    have h1:=(hT x1).symm.trans (hγφ_fact x1)
    have h2:=(hT x2).symm.trans (hγφ_fact x2)
    rw [hφ] at h1
    have hac:!![(matR x1:ℤ),(matS x1:ℤ); 0,(matT x1:ℤ)] =
        ((γφ x1*(γφ x2)⁻¹:SL(2,ℤ)).1) *
          !![(matR x2:ℤ),(matS x2:ℤ); 0,(matT x2:ℤ)]:=by
      have hav:Qk.1*(Qk⁻¹).1=1:=congr_arg Subtype.val (mul_inv_cancel Qk)
      have hγi:((γφ x2)⁻¹).1*(γφ x2).1=1:=congr_arg Subtype.val (inv_mul_cancel (γφ x2))
      have hN:!![(matR x1:ℤ),(matS x1:ℤ); 0,(matT x1:ℤ)]*Qk.1 =
          (γφ x1).1*((γφ x2)⁻¹).1*(!![(matR x2:ℤ),(matS x2:ℤ); 0,(matT x2:ℤ)]*Qk.1):=by
        rw [h2,mul_assoc ((γφ x1).1),←mul_assoc (((γφ x2)⁻¹).1),hγi,one_mul,h1]
      have hI:=congr_arg (· * (Qk⁻¹).1) hN
      simp only [mul_assoc,hav,mul_one] at hI
      rw [←mul_assoc] at hI
      exact hI
    have hZ:∀ x:Idx,(matS x:ℤ) < (matT x:ℤ):=fun x=>by
      rcases x with b | b | u
      · exact_mod_cast b.isLt
      · exact_mod_cast b.1.isLt
      · cases u; norm_num
    have h5:∀ x:Idx,(matR x:ℤ)*(matT x:ℤ)=((ℓ^2:ℕ):ℤ):=fun x=>by
      rcases x with _ | _ | u <;> [simp [matR,matT]; (simp [matR,matT]; push_cast; ring); simp [matR,matT]]
    obtain ⟨hr,hs,_⟩:=Qjz (by exact_mod_cast hH x1) (by exact_mod_cast hE x1)
      (by exact_mod_cast hH x2) (by exact_mod_cast hE x2)
      (Nat.cast_nonneg _) (hZ x1) (Nat.cast_nonneg _) (hZ x2)
      ((h5 x1).trans (h5 x2).symm) hac
    have haD:1 < ℓ:=hℓ.one_lt
    have hℓlt:ℓ < ℓ^2:=by nlinarith
    rcases x1 with b1 | b1 | u1 <;> rcases x2 with b2 | b2 | u2
    · congr 1; ext; exact_mod_cast hs
    · simp [matR] at hr; omega
    · simp [matR] at hr; nlinarith
    · simp [matR] at hr; omega
    · congr 1; congr 1; ext; exact_mod_cast hs
    · simp [matR] at hr; nlinarith
    · simp [matR] at hr; nlinarith
    · simp [matR] at hr; nlinarith
    · cases u1; cases u2; rfl
  have has:Function.Bijective φ:=Finite.injective_iff_bijective.mp hat
  rw [hS (Qk • z),hS z,mul_sum]
  calc ∑ x:Idx,term x (Qk • z)
      = ∑ x:Idx,QE Qk z^(2*k+1)*term (φ x) z :=
        sum_congr rfl fun x _=>hγφ_term x
    _=∑ y:Idx,QE Qk z^(2*k+1)*term y z :=
        Fintype.sum_bijective φ has _ _ fun _=>rfl
lemma Qiq {f g:ℍ→ ℂ} (hf:MDiff f) (hg:MDiff g) :
  MDiff (fun z=>f z+g z):=hf.add hg
lemma QjN {f g:ℍ→ ℂ} (hf:MDiff f) (hg:MDiff g) :
  MDiff (fun z=>f z*g z):=hf.mul hg
lemma Qe1 (c:ℂ) {f:ℍ→ ℂ} (hf:MDiff f) :
  MDiff (fun z=>c*f z):=mdifferentiable_const.mul hf
lemma Qmt (ℓ k:ℕ) (hℓ:0 < ℓ) {f:ℍ→ ℂ} (hf:MDiff f) :
  MDiff (Qbn ℓ k hℓ f) :=
 Qiq
  (Qiq
    (Qe1 _ (QdR Finset.univ fun (b:Fin (ℓ^2)) _ =>
      Qen hf 1 (b.val:ℤ) (ℓ^2) (by norm_num) (pow_pos hℓ 2)))
    (Qe1 _ (QdR Finset.univ fun (b:{b:Fin ℓ // b.val≠ 0}) _ =>
      Qe1 _ (Qen hf ℓ (b.1.val:ℤ) ℓ hℓ hℓ))))
  (Qe1 _ (Qen hf (ℓ^2) 0 1 (pow_pos hℓ 2) (by norm_num)))
lemma Qor (ℓ k:ℕ) (hℓ:0 < ℓ) {f:ℍ→ ℂ} {w:ℝ}
  (hf:Qz f w):Qz (Qbn ℓ k hℓ f) w:=by
 unfold Qbn
 refine Qz.add (Qz.add ?_ ?_) ?_
 · refine Qz.const_mul _ (Qz.sum Finset.univ fun b _=>?_)
   exact hf.comp_upperTri 1 (b.val:ℤ) (ℓ^2) (by norm_num) (pow_pos hℓ 2)
 · refine Qz.const_mul _ (Qz.sum Finset.univ fun b _=>?_)
   exact Qz.const_mul _ (hf.comp_upperTri ℓ (b.1.val:ℤ) ℓ hℓ hℓ)
 · exact Qz.const_mul _ (hf.comp_upperTri (ℓ^2) 0 1 (pow_pos hℓ 2) (by norm_num))
open Finset CongruenceSubgroup in
theorem QeH (ℓ:ℕ) (hℓ:ℓ=11∨ ℓ=13∨ ℓ=17)
  (k:ℕ) (hk:1≤ k) (c:Fin (k / 2+1)→ ℤ) :
  let r:=if Even k then 3 else 1
  let m:=(2*k+1+r) / 2
  ∃ f:ModularForm (Gamma0 4) (m:ℤ),
    Qu f (QbB ℓ k (Qbh k c)*Qg^r):=by
 intro r m
 have hp:Nat.Prime ℓ:=by rcases hℓ with rfl | rfl | rfl <;> decide
 have hℓ2:ℓ≠ 2:=by rcases hℓ with rfl | rfl | rfl <;> norm_num
 have hℓpos:0 < ℓ:=hp.pos
 have he:2*m=2*k+1+r:=by
  simp only [m,r]; split_ifs with ha
  · obtain ⟨t,rfl⟩:=ha; omega
  · obtain ⟨t,ht⟩:=Nat.not_even_iff_odd.mp ha; omega
 have hc:Even m:=by
  simp only [m,r]; split_ifs with ha
  · obtain ⟨t,rfl⟩:=ha; exact ⟨t+1,by omega⟩
  · obtain ⟨t,ht⟩:=Nat.not_even_iff_odd.mp ha; exact ⟨t+1,by omega⟩
 let hH:ℍ→ ℂ:=fun z =>
  ∑ j:Fin (k / 2+1),
    (c j:ℂ)*Qm z^(2*k+1 - 4*j.val)*Qn z^(4*j.val)
 let tH:ℍ→ ℂ:=Qbn ℓ k hℓpos hH
 let gH:ℍ→ ℂ:=fun z=>tH z*Qm z^r
 have hd:∀ γ∈ Gamma0 4,∀ w:ℍ,
   hH (γ • w)=QE γ w^(2*k+1)*hH w:=by
  intro γ hγ w
  simp only [hH,mul_sum]
  refine sum_congr rfl fun j _=>?_
  have hj:4*j.val≤ 2*k+1:=by have:=j.isLt; omega
  rw [QdW γ hγ w,mul_pow,pow_mul,QfB γ hγ w,
   mul_pow,←QeU γ hγ w,←pow_mul,←pow_mul]
  have hr:QE γ w^(2*k+1 - 4*j.val)*QE γ w^(4*j.val) =
    QE γ w^(2*k+1):=by rw [←pow_add,Nat.sub_add_cancel hj]
  linear_combination
   (c j:ℂ)*Qm w^(2*k+1 - 4*j.val)*Qn w^(4*j.val)*hr
 have hl:∀ w:ℍ,hH (Qt • w)=hH w:=fun w=>by
  have h:=hd Qt Qcl w
  simp [QE,Qt,ModularGroup.T,QF,Q2,QfR] at h; exact h
 have hu:gH ∣[(m:ℤ)] (-1:SL(2,ℤ))=gH:=by
  ext z; rw [ModularForm.slash_action_eq'_iff]
  simp [zpow_natCast,hc.neg_one_pow]
 have hT:gH ∣[(m:ℤ)] Qt=gH:=by
  ext z; rw [ModularForm.slash_action_eq'_iff]
  simp only [gH,tH]
  rw [QmA ℓ k hℓpos hH hl z,QhU z]
  simp [Qt,ModularGroup.T]
 have hV:gH ∣[(m:ℤ)] Qk=gH:=by
  ext z; rw [ModularForm.slash_action_eq'_iff]
  have hv:=QmK ℓ k hp hℓ2 hk hH hd z
  have hq:=QdW Qk QcK z
  have hf:QE Qk z^(2*m)=(4*(z:ℂ)+1)^(m:ℤ):=by
   obtain ⟨t,ht⟩:=hc
   rw [show 2*m=4*t by omega,pow_mul,QeU Qk QcK z,
    ←pow_mul,zpow_natCast,show 2*t=m by omega]
   simp [Qk]
  simp only [gH,tH]
  rw [hv,hq,mul_pow]
  have ho:((Qk 1 0:ℂ)*(z:ℂ)+(Qk 1 1:ℂ))^(m:ℤ) =
    (4*(z:ℂ)+1)^(m:ℤ):=by simp [Qk]
  rw [ho,←hf,he,pow_add]; ring
 have hg:MDiff hH :=
  QdR univ fun j _ =>
   QjN (Qe1 (c j:ℂ) (Qb7 Qeu _))
    (Qb7 Qd6 _)
 have hn:MDiff gH:=QjN (Qmt ℓ k hℓpos hg) (Qb7 Qeu r)
 have hh:Qz hH (((2*k+1:ℕ):ℝ)*((1:ℝ) / 2)):=by
  refine Qz.sum univ fun j _=>?_
  have hj:4*j.val≤ 2*k+1:=by have:=j.isLt; omega
  have hb:=((QdA.pow (2*k+1 - 4*j.val)).const_mul (c j:ℂ)).mul
   (Qdb.pow (4*j.val))
  have hw:((2*k+1 - 4*j.val:ℕ):ℝ)*((1:ℝ) / 2) +
    ((4*j.val:ℕ):ℝ)*((1:ℝ) / 2)=((2*k+1:ℕ):ℝ)*((1:ℝ) / 2):=by
   have:((2*k+1 - 4*j.val:ℕ):ℝ)+((4*j.val:ℕ):ℝ)=((2*k+1:ℕ):ℝ):=by
    exact_mod_cast Nat.sub_add_cancel hj
   linarith
  rwa [hw] at hb
 have hi:Qz gH (m:ℝ):=by
  have hb:=(Qor ℓ k hℓpos hh).mul (QdA.pow r)
  have hw:((2*k+1:ℕ):ℝ)*((1:ℝ) / 2)+(r:ℝ)*((1:ℝ) / 2)=(m:ℝ):=by
   have:(2:ℝ)*(m:ℝ)=((2*k+1:ℕ):ℝ)+(r:ℝ):=by exact_mod_cast he
   linarith
  rwa [hw] at hb
 obtain ⟨F,hF⟩:=QeX (m:ℤ) (by positivity) gH hu hT hV hn hi
 refine ⟨F,?_⟩
 rw [hF]
 have hs:QM hH (Qbh k c) :=
  QM.sum univ fun j _ =>
   ((Qek.pow _).smul_int (c j)).mul (Qd3.pow _)
 have hm:QM tH (QbB ℓ k (Qbh k c)) :=
  Qly hℓ hk hs
 exact (hm.mul (Qek.pow r)).toHasIntQExp
end
section
def Qdx:Fin 10→ ℤ:=![2,0,12,6,0,0,0,0,0,0]
noncomputable def Q7:PowerSeries ℤ:=Qbh 19 Qdx
def Qd4:Fin 10→ ℤ:=![0,13,6,16,4,4,15,3,15,0]
noncomputable def QbT:PowerSeries ℤ:=Qbh 19 Qd4
def Qd0:Fin 4→ ℤ:=![0,5,-5,0]
noncomputable def QbR:PowerSeries ℤ:=Qbh 7 Qd0
def QdT:Fin 6→ ℤ:=![0,22,10,16,12,9]
noncomputable def QbM:PowerSeries ℤ:=Qbh 10 QdT
noncomputable def Qh (m:ℕ) {R:Type*} [CommSemiring R] (f:PowerSeries R):PowerSeries R :=
 PowerSeries.mk fun n=>if m∣ n then PowerSeries.coeff (n / m) f else 0
open PowerSeries in
lemma QbU (m:ℕ) {R:Type*} [CommSemiring R] (f:PowerSeries R) (n:ℕ) :
  coeff n (Ql m f)=coeff (m*n) f:=by simp [Ql]
open PowerSeries in
lemma QT (m:ℕ) {R:Type*} [CommSemiring R] (f:PowerSeries R) (n:ℕ) :
  coeff n (Qh m f)=if m∣ n then coeff (n / m) f else 0:=by simp [Qh]
open PowerSeries in
lemma Qb5 {R:Type*} [CommRing R] (f:PowerSeries R) (n:ℕ) :
  coeff n (Qj f)=(n:R)*coeff n f:=by simp [Qj]
lemma QiV (m:ℕ) {R:Type*} [CommSemiring R] (f g:PowerSeries R) :
  Qh m (f+g)=Qh m f+Qh m g:=by ext n; simp [Qh]; split_ifs <;> simp
lemma Qir (m:ℕ) {R:Type*} [CommRing R] (f g:PowerSeries R) :
  Qh m (f - g)=Qh m f - Qh m g:=by ext n; simp [Qh]; split_ifs <;> simp
lemma QnA (m:ℕ) (hm:0 < m) {R:Type*} [CommSemiring R] :
  Qh m (1:PowerSeries R)=1:=by
 ext n; simp only [QT,PowerSeries.coeff_one]
 by_cases hn:n=0
 · subst hn; simp
 · split_ifs with hd ha
   · rcases hd with ⟨k,rfl⟩
     rw [Nat.mul_div_cancel_left k hm] at ha; subst ha; exact absurd (mul_zero m) hn
   · rfl
   · rfl
open PowerSeries Finset in
lemma Qde (m:ℕ) (hm:0 < m) {R:Type*} [CommSemiring R] (f g:PowerSeries R) :
  Qh m (f*g)=Qh m f*Qh m g:=by
 ext n; rw [QT,coeff_mul]
 by_cases hd:m∣ n
 · rw [if_pos hd,coeff_mul]; rcases hd with ⟨k,rfl⟩
   rw [Nat.mul_div_cancel_left k hm]; symm
   rw [←sum_filter_of_ne (p:=fun p:ℕ × ℕ=>m∣ p.1∧ m∣ p.2)]
   · refine sum_nbij (fun p=>(p.1 / m,p.2 / m)) ?_ ?_ ?_ ?_
     · intro p hp
       simp only [mem_filter,Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
       rcases hp.2.1 with ⟨a,ha⟩; rcases hp.2.2 with ⟨b,hb⟩
       rw [ha,hb,Nat.mul_div_cancel_left a hm,Nat.mul_div_cancel_left b hm]
       exact Nat.eq_of_mul_eq_mul_left hm (by linarith)
     · intro p1 he p2 hf h
       dsimp only at h
       simp only [mem_coe,mem_filter] at he hf
       exact Prod.ext
        (by rw [←Nat.mul_div_cancel' he.2.1,←Nat.mul_div_cancel' hf.2.1,(Prod.mk.inj h).1])
        (by rw [←Nat.mul_div_cancel' he.2.2,←Nat.mul_div_cancel' hf.2.2,(Prod.mk.inj h).2])
     · intro q hq
       simp only [mem_coe,Finset.HasAntidiagonal.mem_antidiagonal] at hq
       refine ⟨(m*q.1,m*q.2),?_,
        Prod.ext (Nat.mul_div_cancel_left q.1 hm) (Nat.mul_div_cancel_left q.2 hm)⟩
       simp only [mem_coe,mem_filter,Finset.HasAntidiagonal.mem_antidiagonal]
       exact ⟨by rw [←mul_add,hq],dvd_mul_right m q.1,dvd_mul_right m q.2⟩
     · intro p hp; simp only [mem_filter] at hp; simp [QT,hp.2.1,hp.2.2]
   · intro p _ hc; rw [QT,QT] at hc
     by_cases h1:m∣ p.1
     · by_cases h2:m∣ p.2
       · exact ⟨h1,h2⟩
       · simp [h1,h2] at hc
     · simp [h1] at hc
 · rw [if_neg hd,coeff_mul]; symm
   refine sum_eq_zero fun p hp=>?_
   rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
   rw [QT,QT]
   by_cases h1:m∣ p.1
   · have h2:¬ m∣ p.2:=fun h2=>hd (hp ▸ dvd_add h1 h2); simp [h2]
   · simp [h1]
lemma QcX (m:ℕ) (hm:0 < m) {R:Type*} [CommSemiring R] (f:PowerSeries R) (k:ℕ) :
  Qh m (f^k)=(Qh m f)^k:=by
 induction k with
 | zero=>simp [QnA m hm]
 | succ k ih=>rw [pow_succ,pow_succ,Qde m hm,ih]
lemma QdN (m k:ℕ) (hm:0 < m) (hk:0 < k) {R:Type*} [CommSemiring R] (f:PowerSeries R) :
  Qh m (Qh k f)=Qh (m*k) f:=by
 ext n; simp only [QT]
 by_cases ha:m*k∣ n
 · rcases ha with ⟨q,rfl⟩
   have hb:m∣ m*k*q:=⟨k*q,by ring⟩
   rw [if_pos (dvd_mul_right (m*k) q),if_pos hb]
   have hd:m*k*q / m=k*q:=by rw [mul_assoc,Nat.mul_div_cancel_left _ hm]
   rw [hd,if_pos (dvd_mul_right k q),Nat.mul_div_cancel_left q hk,
       Nat.mul_div_cancel_left q (Nat.mul_pos hm hk)]
 · rw [if_neg ha]; split_ifs with hb hc
   · exfalso; rcases hb with ⟨r,rfl⟩; rw [Nat.mul_div_cancel_left r hm] at hc
     rcases hc with ⟨q,rfl⟩; exact ha ⟨q,by ring⟩
   · rfl
   · rfl
lemma Qf2 (m:ℕ) {R S:Type*} [CommSemiring R] [CommSemiring S] (φ:R →+* S) (f:PowerSeries R) :
  (Qh m f).map φ=Qh m (f.map φ):=by ext n; simp only [PowerSeries.coeff_map,QT]; split_ifs <;> simp
lemma QgM (m:ℕ) {R:Type*} [CommSemiring R] (f g:PowerSeries R) :
  Ql m (f+g)=Ql m f+Ql m g:=by ext n; simp [Ql]
lemma QhR (m k:ℕ) {R:Type*} [CommSemiring R] (f:PowerSeries R) :
  Ql m (Ql k f)=Ql (k*m) f:=by ext n; simp [Ql,mul_assoc]
lemma Qhv (m:ℕ) {R S:Type*} [CommSemiring R] [CommSemiring S] (φ:R →+* S) (f:PowerSeries R) :
  (Ql m f).map φ=Ql m (f.map φ):=by ext n; simp [Ql]
lemma Qc4 (m:ℕ) (hm:0 < m) {R:Type*} [CommSemiring R] (f:PowerSeries R) :
  Ql m (Qh m f)=f:=by ext n; simp [Ql,Qh,Nat.mul_div_cancel_left n hm]
open PowerSeries Finset in
lemma Qc3 (m:ℕ) (hm:0 < m) {R:Type*} [CommSemiring R] (f g:PowerSeries R) :
  Ql m (f*Qh m g)=Ql m f*g:=by
 ext n; rw [QbU,coeff_mul,coeff_mul]
 rw [←sum_filter_of_ne (p:=fun p:ℕ × ℕ=>m∣ p.2)]
 · refine sum_nbij (fun p=>(p.1 / m,p.2 / m)) ?_ ?_ ?_ ?_
   · intro p hp
     simp only [mem_filter,Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
     have h1:m∣ p.1:=(Nat.dvd_add_left hp.2).mp (hp.1.symm ▸ dvd_mul_right m n)
     rcases h1 with ⟨a,ha⟩; rcases hp.2 with ⟨b,hb⟩
     rw [ha,hb,Nat.mul_div_cancel_left a hm,Nat.mul_div_cancel_left b hm]
     exact Nat.eq_of_mul_eq_mul_left hm (by linarith)
   · intro p1 hc p2 hd h
     dsimp only at h
     simp only [mem_coe,mem_filter,Finset.HasAntidiagonal.mem_antidiagonal] at hc hd
     have hf:m∣ p1.1:=(Nat.dvd_add_left hc.2).mp (hc.1.symm ▸ dvd_mul_right m n)
     have hg:m∣ p2.1:=(Nat.dvd_add_left hd.2).mp (hd.1.symm ▸ dvd_mul_right m n)
     exact Prod.ext
      (by rw [←Nat.mul_div_cancel' hf,←Nat.mul_div_cancel' hg,(Prod.mk.inj h).1])
      (by rw [←Nat.mul_div_cancel' hc.2,←Nat.mul_div_cancel' hd.2,(Prod.mk.inj h).2])
   · intro q hq
     simp only [mem_coe,Finset.HasAntidiagonal.mem_antidiagonal] at hq
     refine ⟨(m*q.1,m*q.2),?_,
      Prod.ext (Nat.mul_div_cancel_left q.1 hm) (Nat.mul_div_cancel_left q.2 hm)⟩
     simp only [mem_coe,mem_filter,Finset.HasAntidiagonal.mem_antidiagonal]
     exact ⟨by rw [←mul_add,hq],dvd_mul_right m q.2⟩
   · intro p hp
     simp only [mem_filter,Finset.HasAntidiagonal.mem_antidiagonal] at hp
     have h1:m∣ p.1:=(Nat.dvd_add_left hp.2).mp (hp.1.symm ▸ dvd_mul_right m n)
     rw [QT,if_pos hp.2,QbU,Nat.mul_div_cancel' h1]
 · intro p _ he; rw [QT] at he; by_contra h; simp [h] at he
lemma Qj4 (m:ℕ) (hm:0 < m) {R:Type*} [CommSemiring R] (f g:PowerSeries R) :
  Ql m (Qh m f*g)=f*Ql m g:=by rw [mul_comm,Qc3 m hm,mul_comm]
lemma QlI (m p:ℕ) (hp:0 < p) (hcop:Nat.Coprime m p)
  {R:Type*} [CommSemiring R] (f:PowerSeries R) :
  Ql m (Qh p f)=Qh p (Ql m f):=by
 ext n; simp only [QbU,QT]
 by_cases hd:p∣ n
 · rw [if_pos (dvd_mul_of_dvd_right hd m),if_pos hd]; rcases hd with ⟨q,rfl⟩
   rw [Nat.mul_div_cancel_left q hp,
       show m*(p*q) / p=m*q by rw [←mul_assoc,mul_comm m p,mul_assoc,Nat.mul_div_cancel_left _ hp]]
 · rw [if_neg (fun h=>hd (hcop.symm.dvd_of_dvd_mul_left h)),if_neg hd]
def QB (m r:ℕ) {R:Type*} [CommSemiring R] (f:PowerSeries R):Prop :=
 ∀ n:ℕ,n % m≠ r % m→ PowerSeries.coeff n f=0
lemma QB.zero {R:Type*} [CommSemiring R] (m r:ℕ):QB m r (0:PowerSeries R) :=
 fun _ _=>by simp
lemma QB.add {R:Type*} [CommSemiring R] {m r:ℕ} {f g:PowerSeries R}
  (hf:QB m r f) (hg:QB m r g):QB m r (f+g) :=
 fun n hn=>by simp [hf n hn,hg n hn]
lemma QB.neg {R:Type*} [CommRing R] {m r:ℕ} {f:PowerSeries R}
  (hf:QB m r f):QB m r (-f):=fun n hn=>by simp [hf n hn]
open PowerSeries in
lemma QB.C_mul {R:Type*} [CommSemiring R] {m r:ℕ} (c:R) {f:PowerSeries R}
  (hf:QB m r f):QB m r (C c*f) :=
 fun n hn=>by rw [coeff_C_mul,hf n hn,mul_zero]
lemma QB.nat_mul {R:Type*} [CommSemiring R] {m r:ℕ} (c:ℕ) {f:PowerSeries R}
  (hf:QB m r f):QB m r ((c:PowerSeries R)*f):=by
 rw [←map_natCast PowerSeries.C]; exact hf.C_mul (c:R)
lemma QB.mul {R:Type*} [CommSemiring R] {m r1 r2:ℕ} {f g:PowerSeries R}
  (hf:QB m r1 f) (hg:QB m r2 g):QB m (r1+r2) (f*g):=by
 intro n hn; rw [PowerSeries.coeff_mul]
 refine Finset.sum_eq_zero fun p hp=>?_
 rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
 by_cases h1:p.1 % m=r1 % m
 · have h2:p.2 % m≠ r2 % m:=by
    intro h2; apply hn
    calc n % m=(p.1+p.2) % m:=by rw [hp]
     _=(p.1 % m+p.2 % m) % m:=Nat.add_mod ..
     _=(r1 % m+r2 % m) % m:=by rw [h1,h2]
     _=(r1+r2) % m:=(Nat.add_mod ..).symm
   rw [hg p.2 h2,mul_zero]
 · rw [hf p.1 h1,zero_mul]
lemma QB.pow {R:Type*} [CommSemiring R] {m r:ℕ} {f:PowerSeries R}
  (hf:QB m r f) (k:ℕ):QB m (k*r) (f^k):=by
 induction k with
 | zero=>intro n hn; rw [pow_zero,PowerSeries.coeff_one,if_neg]; intro h0; subst h0; exact hn (by simp)
 | succ k ih=>rw [pow_succ,show (k+1)*r=k*r+r by ring]; exact ih.mul hf
lemma QB.map {R S:Type*} [CommSemiring R] [CommSemiring S] (φ:R →+* S) {m r:ℕ}
  {f:PowerSeries R} (hf:QB m r f):QB m r (f.map φ) :=
 fun n hn=>by rw [PowerSeries.coeff_map,hf n hn,map_zero]
lemma QB.of_mod {R:Type*} [CommSemiring R] {m r1 r2:ℕ} {f:PowerSeries R}
  (h:r1 % m=r2 % m) (hf:QB m r1 f):QB m r2 f:=fun n hn=>hf n (by omega)
lemma QB.of_dvd {R:Type*} [CommSemiring R] {m1 m2 r:ℕ} (hd:m2∣ m1)
  {f:PowerSeries R} (hf:QB m1 r f):QB m2 r f:=by
 intro n hn; apply hf n; intro h1; apply hn
 rw [←Nat.mod_mod_of_dvd n hd,h1,Nat.mod_mod_of_dvd r hd]
lemma QgT {R:Type*} [CommSemiring R] {f:PowerSeries R}
  (hf:QB 2 1 f):Ql 2 f=0:=by
 ext n; rw [QbU,map_zero]; exact hf (2*n) (by omega)
open PowerSeries in
lemma Qlv {R:Type*} [CommSemiring R] (f:PowerSeries R) (N k:ℕ) :
  ∀ m≤ N,coeff m (f^k) =
    coeff m (((trunc (N+1) f:Polynomial R):PowerSeries R)^k):=by
 induction k with
 | zero=>intro m _; simp
 | succ k ih =>
   intro m hm; rw [pow_succ,pow_succ,coeff_mul,coeff_mul]
   refine Finset.sum_congr rfl fun p hp=>?_
   rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
   rw [ih p.1 (by omega),Polynomial.coeff_coe,coeff_trunc,if_pos (by omega)]
open PowerSeries in
lemma Qkc (p:ℕ):CharP (PowerSeries (ZMod p)) p:=by
 rw [charP_iff]; intro n; constructor
 · intro hn
   have h0:coeff 0 (n:PowerSeries (ZMod p))=0:=by rw [hn]; simp
   rw [←map_natCast C,coeff_zero_C] at h0
   exact (ZMod.natCast_eq_zero_iff n p).mp h0
 · intro hd; rw [←map_natCast C,(ZMod.natCast_eq_zero_iff n p).mpr hd,map_zero]
open PowerSeries Finset in
lemma Qlx (p:ℕ) [Fact p.Prime] (f:PowerSeries (ZMod p)) :
  f^p=Qh p f:=by
 have hh:CharP (PowerSeries (ZMod p)) p:=Qkc p
 have hi:ExpChar (PowerSeries (ZMod p)) p:=ExpChar.prime ‹Fact p.Prime›.out
 ext n; rw [Qlv f n p n le_rfl,QT]
 set g:PowerSeries (ZMod p):=((trunc (n+1) f:Polynomial (ZMod p)):PowerSeries (ZMod p))
 have hg:g=∑ k∈ range (n+1),C (coeff k f)*X^k:=by
  ext m; rw [map_sum]
  simp only [g,Polynomial.coeff_coe,coeff_trunc,coeff_C_mul_X_pow]
  by_cases hm:m < n+1
  · rw [if_pos hm,sum_eq_single m]
    · simp
    · intro k _ hc; simp [Ne.symm hc]
    · intro hf; exact absurd (mem_range.mpr hm) hf
  · rw [if_neg hm]; symm
    refine sum_eq_zero fun k hk=>?_
    have:=mem_range.mp hk; simp [show m≠ k by omega]
 have hb:g^p=∑ k∈ range (n+1),
   C (coeff k f)*X^(p*k):=by
  have h1:=map_sum (frobenius (PowerSeries (ZMod p)) p)
   (fun k=>C (coeff k f)*X^k) (range (n+1))
  rw [←hg,frobenius_def] at h1; rw [h1]
  refine sum_congr rfl fun k _=>?_
  rw [frobenius_def,mul_pow,←map_pow,ZMod.pow_card,←pow_mul,mul_comm k p]
 rw [hb,map_sum]; simp only [coeff_C_mul_X_pow]
 have he:0 < p:=‹Fact p.Prime›.out.pos
 by_cases hd:p∣ n
 · rw [if_pos hd,sum_eq_single (n / p)]
   · rw [if_pos (Nat.mul_div_cancel' hd).symm]
   · intro k _ ha
     rw [if_neg (fun heq=>ha (by rw [heq,Nat.mul_div_cancel_left k he]))]
   · intro hm; exact absurd (mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_self n p))) hm
 · rw [if_neg hd]
   exact sum_eq_zero fun k _=>if_neg (fun heq=>hd ⟨k,heq⟩)
noncomputable def Qy:PowerSeries ℤ:=Qh 4 Qg
def Qp:PowerSeries ℤ :=
 PowerSeries.mk fun n=>if (Nat.sqrt n)^2=n∧ Odd (Nat.sqrt n) then 2 else 0
lemma Qg3 (n:ℕ) :
  (4∣ n∧ (Nat.sqrt (n / 4))^2=n / 4)↔ ((Nat.sqrt n)^2=n∧ Even (Nat.sqrt n)):=by
 constructor
 · rintro ⟨⟨k,rfl⟩,ha⟩
   rw [Nat.mul_div_cancel_left k (by decide:0 < 4)] at ha
   set r:=Nat.sqrt k
   have hb:(2*r)^2=4*k:=by nlinarith
   have hc:Nat.sqrt (4*k)=2*r:=by rw [←hb,sq,Nat.sqrt_eq]
   rw [hc]; exact ⟨hb,⟨r,by omega⟩⟩
 · rintro ⟨ha,⟨r,hr⟩⟩
   have hn:n=4*r^2:=by nlinarith
   refine ⟨⟨r^2,hn⟩,?_⟩
   rw [hn,Nat.mul_div_cancel_left _ (by decide:0 < 4),sq r,Nat.sqrt_eq,sq]
open PowerSeries in
lemma Qiw (n:ℕ) :
  coeff n Qy =
   if n=0 then 1 else if (Nat.sqrt n)^2=n∧ Even (Nat.sqrt n) then 2 else 0:=by
 rw [Qy,QT]; simp only [Qg,coeff_mk]
 by_cases hn:n=0
 · subst hn; simp
 · rw [if_neg hn]
   by_cases h4:4∣ n
   · rw [if_pos h4]
     have ha:n / 4≠ 0:=by
      rcases h4 with ⟨k,rfl⟩; rw [Nat.mul_div_cancel_left k (by decide:0 < 4)]
      rintro rfl; exact hn rfl
     rw [if_neg ha]
     by_cases hs:(Nat.sqrt (n / 4))^2=n / 4
     · rw [if_pos hs,if_pos ((Qg3 n).mp ⟨h4,hs⟩)]
     · rw [if_neg hs,if_neg (fun h=>hs ((Qg3 n).mpr h).2)]
   · rw [if_neg h4,if_neg (fun h=>h4 ((Qg3 n).mpr h).1)]
lemma Qct:Qg=Qy+Qp:=by
 ext n; rw [map_add,Qiw]; simp only [Qg,Qp,PowerSeries.coeff_mk]
 by_cases hn:n=0
 · subst hn; simp
 · rw [if_neg hn,if_neg hn]
   by_cases hs:(Nat.sqrt n)^2=n
   · rcases Nat.even_or_odd (Nat.sqrt n) with he | ho
     · simp [hs,he,Nat.not_odd_iff_even.mpr he]
     · simp [hs,ho,Nat.not_even_iff_odd.mpr ho]
   · simp [hs]
lemma QeQ:Qf=Qy - Qp:=by
 ext n; rw [map_sub,Qiw]; simp only [Qf,Qp,PowerSeries.coeff_mk]
 by_cases hn:n=0
 · subst hn; simp
 · rw [if_neg hn,if_neg hn]
   by_cases hs:(Nat.sqrt n)^2=n
   · rcases Nat.even_or_odd (Nat.sqrt n) with he | ho
     · simp [hs,he,Nat.not_odd_iff_even.mpr he]
     · simp [hs,ho,Nat.not_even_iff_odd.mpr ho]
   · simp [hs]
lemma QcB:QB 8 1 Qp:=by
 intro n hn; simp only [Qp,PowerSeries.coeff_mk]
 split_ifs with hs
 · exfalso; rcases hs.2 with ⟨k,hk⟩
   have ha:n=(2*k+1)^2:=by rw [←hs.1,hk]
   rcases Nat.even_mul_succ_self k with ⟨m,hm⟩
   have:n=8*m+1:=by nlinarith
   omega
 · rfl
lemma QfS:QB 4 0 Qy:=by
 intro n hn; rw [Qy,QT,if_neg]; intro ⟨k,hk⟩; omega
lemma Qfn:Ql 2 Qg=Qh 2 Qg:=by
 conv_lhs=>rw [Qct]
 rw [QgM,QgT (QcB.of_dvd (by decide)),
     add_zero,Qy,←QdN 2 2 (by decide) (by decide),Qc4 2 (by decide)]
def QL (x:ℤ):ℤ:=if Even x then 1 else -1
lemma QdO (x:ℤ):QL (-x)=QL x:=by simp [QL]
lemma QiH (x y:ℤ):QL (x+y)=QL x*QL y:=by
 simp only [QL,Int.even_add]; by_cases hx:Even x <;> by_cases hy:Even y <;> simp [hx,hy]
lemma Qn2 (x y:ℤ):QL (x - y)=QL x*QL y:=by
 rw [sub_eq_add_neg,QiH,QdO]
noncomputable def QbC (n:ℕ):Finset (ℤ × ℤ) :=
 ((Finset.Icc (-(n:ℤ)) (n:ℤ)) ×ˢ (Finset.Icc (-(n:ℤ)) (n:ℤ))).filter
   (fun p=>p.1^2+p.2^2=(n:ℤ))
open Finset in
lemma QiR (w:ℤ→ ℤ) (hw:∀ x,w (-x)=w x) (n:ℕ) :
  (if n=0 then w 0 else if (Nat.sqrt n)^2=n then 2*w (Nat.sqrt n:ℤ) else 0) =
    ∑ x∈ (Icc (-(n:ℤ)) (n:ℤ)).filter (fun x=>x^2=(n:ℤ)),w x:=by
 by_cases hn:n=0
 · subst hn
   have hb:(Icc (-(0:ℤ)) (0:ℤ)).filter (fun x:ℤ=>x^2=0)={0}:=by ext x; simp
   simp only [↓reduceIte,Nat.cast_zero]; rw [hb,sum_singleton]
 · rw [if_neg hn]
   by_cases ha:(Nat.sqrt n)^2=n
   · rw [if_pos ha]; set r:ℕ:=Nat.sqrt n
     have hf:0 < r:=by
      by_contra hr; have:r=0:=by omega
      rw [this] at ha; norm_num at ha; exact hn ha.symm
     have he:(r:ℤ)≤ (n:ℤ):=by
      have:=Nat.le_self_pow (by decide:2≠ 0) r; omega
     have hb:(Icc (-(n:ℤ)) (n:ℤ)).filter (fun x=>x^2=(n:ℤ)) =
       {(r:ℤ),-(r:ℤ)}:=by
      ext x; simp only [mem_filter,mem_Icc,mem_insert,mem_singleton]
      constructor
      · rintro ⟨_,hx⟩
        exact sq_eq_sq_iff_eq_or_eq_neg.mp (hx.trans (by exact_mod_cast ha.symm))
      · rintro (rfl | rfl)
        · exact ⟨⟨by omega,he⟩,by exact_mod_cast ha⟩
        · exact ⟨⟨by omega,by omega⟩,by rw [neg_sq]; exact_mod_cast ha⟩
     rw [hb,sum_pair (by omega:(r:ℤ)≠ -(r:ℤ)),hw (r:ℤ),two_mul]
   · rw [if_neg ha]; symm
     refine sum_eq_zero fun x hx=>?_
     exfalso; simp only [mem_filter] at hx
     have hc:x.natAbs^2=n:=by
      have h1:((x.natAbs:ℤ)^2)=(n:ℤ):=by rw [Int.natAbs_sq]; exact hx.2
      exact_mod_cast h1
     have hd:Nat.sqrt n=x.natAbs:=by rw [←hc,sq,Nat.sqrt_eq]
     rw [hd] at ha; exact ha hc
open PowerSeries Finset in
lemma Qel (w1 w2:ℤ→ ℤ) (hw1:∀ x,w1 (-x)=w1 x)
  (hw2:∀ x,w2 (-x)=w2 x) (n:ℕ) :
  coeff n
   ((PowerSeries.mk fun k=>if k=0 then w1 0 else if (Nat.sqrt k)^2=k then 2*w1 (Nat.sqrt k) else 0) *
    (PowerSeries.mk fun k=>if k=0 then w2 0 else if (Nat.sqrt k)^2=k then 2*w2 (Nat.sqrt k) else 0)) =
   ∑ p∈ QbC n,w1 p.1*w2 p.2:=by
 rw [coeff_mul]
 have hc:∀ ab∈ Finset.HasAntidiagonal.antidiagonal n,
   (if ab.1=0 then w1 0 else if (Nat.sqrt ab.1)^2=ab.1 then 2*w1 (Nat.sqrt ab.1) else 0) *
   (if ab.2=0 then w2 0 else if (Nat.sqrt ab.2)^2=ab.2 then 2*w2 (Nat.sqrt ab.2) else 0) =
   ∑ p∈ ((Icc (-(ab.1:ℤ)) (ab.1:ℤ)).filter (fun x=>x^2=(ab.1:ℤ))) ×ˢ
         ((Icc (-(ab.2:ℤ)) (ab.2:ℤ)).filter (fun y=>y^2=(ab.2:ℤ))),
     w1 p.1*w2 p.2:=by
  intro ab _
  rw [QiR w1 hw1 ab.1,QiR w2 hw2 ab.2,sum_mul_sum,
      ←sum_product']
 simp only [coeff_mk]
 rw [sum_congr rfl hc,←sum_biUnion]
 · congr 1; ext ⟨x,y⟩
   simp only [mem_biUnion,Finset.HasAntidiagonal.mem_antidiagonal,mem_product,
    mem_filter,mem_Icc,QbC]
   constructor
   · rintro ⟨⟨a,b⟩,hh,⟨⟨hi,hd⟩,hj⟩,⟨⟨he,ha⟩,hf⟩⟩
     exact ⟨⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩,by omega⟩
   · rintro ⟨⟨⟨_,_⟩,⟨_,_⟩⟩,hg⟩
     have hx:((x.natAbs^2:ℕ):ℤ)=x^2:=by push_cast; exact sq_abs x
     have hy:((y.natAbs^2:ℕ):ℤ)=y^2:=by push_cast; exact sq_abs y
     have hd:=abs_le.mp (show |x| ≤ x^2 by nlinarith [abs_nonneg x,sq_abs x])
     have ha:=abs_le.mp (show |y| ≤ y^2 by nlinarith [abs_nonneg y,sq_abs y])
     exact ⟨(x.natAbs^2,y.natAbs^2),by omega,⟨⟨by omega,by omega⟩,hx.symm⟩,
      ⟨⟨by omega,by omega⟩,hy.symm⟩⟩
 · intro ab1 _ ab2 _ hb; dsimp only [Function.onFun]; rw [disjoint_left]; intro ⟨x,y⟩ h1 h2
   simp only [mem_product,mem_filter] at h1 h2
   apply hb; ext <;> omega
lemma QhO :
  Qg=PowerSeries.mk (fun k =>
   if k=0 then (1:ℤ) else if (Nat.sqrt k)^2=k then 2*(1:ℤ) else 0):=by
 ext n; simp [Qg]
lemma QhG :
  Qf=PowerSeries.mk (fun k =>
   if k=0 then QL 0 else if (Nat.sqrt k)^2=k then 2*QL (Nat.sqrt k) else 0):=by
 ext n; simp only [Qf,PowerSeries.coeff_mk,QL]
 by_cases hn:n=0
 · simp [hn]
 · rw [if_neg hn,if_neg hn]
   by_cases hs:(Nat.sqrt n)^2=n
   · rw [if_pos hs,if_pos hs]
     by_cases he:Even (Nat.sqrt n)
     · simp [he,(Int.even_coe_nat (Nat.sqrt n)).mpr he]
     · have ha:¬ Even (Nat.sqrt n:ℤ):=fun h=>he ((Int.even_coe_nat _).mp h)
       simp [he,ha]
   · simp [hs]
open Finset in
lemma Qj8 (m:ℕ) (F:ℤ × ℤ→ ℤ) :
  ∑ p∈ QbC (2*m),F p=∑ q∈ QbC m,F (q.1+q.2,q.1 - q.2):=by
 symm; refine sum_nbij (fun q=>(q.1+q.2,q.1 - q.2)) ?_ ?_ ?_ ?_
 · intro ⟨u,v⟩ hq
   simp only [QbC,mem_filter,mem_product,mem_Icc] at hq ⊢
   have hu:=abs_le.mp (show |u| ≤ u^2 by nlinarith [abs_nonneg u,sq_abs u])
   have hv:=abs_le.mp (show |v| ≤ v^2 by nlinarith [abs_nonneg v,sq_abs v])
   exact ⟨⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩,by push_cast; nlinarith⟩
 · intro ⟨u1,v1⟩ _ ⟨u2,v2⟩ _ h; simp only [Prod.mk.injEq] at h; ext <;> omega
 · intro ⟨x,y⟩ hp
   simp only [mem_coe,QbC,mem_filter,mem_product,mem_Icc] at hp
   have hb:Even (x^2+y^2):=by rw [hp.2]; exact ⟨(m:ℤ),by push_cast; omega⟩
   have ha:Even (x+y):=by
    rw [Int.even_add] at hb ⊢; simpa [sq,Int.even_mul] using hb
   have hc:Even (x - y):=by rw [Int.even_sub]; rwa [Int.even_add] at ha
   rcases ha with ⟨u,hu⟩; rcases hc with ⟨v,hv⟩
   have hd:u^2+v^2=(m:ℤ):=by
    have h1:(u+v)^2+(u - v)^2=(2*m:ℕ):=by
     rw [show u+v=x by omega,show u - v=y by omega]; exact hp.2
    push_cast at h1; nlinarith
   have hf:=abs_le.mp (show |u| ≤ u^2 by nlinarith [abs_nonneg u,sq_abs u])
   have he:=abs_le.mp (show |v| ≤ v^2 by nlinarith [abs_nonneg v,sq_abs v])
   refine ⟨(u,v),?_,by dsimp only; ext <;> omega⟩
   simp only [mem_coe,QbC,mem_filter,mem_product,mem_Icc]
   exact ⟨⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩,hd⟩
 · intro _ _; rfl
lemma QiL {n:ℕ} (hd:¬ 2∣ n) {p:ℤ × ℤ} (hp:p∈ QbC n) :
  QL p.1 = -QL p.2:=by
 simp only [QbC,Finset.mem_filter] at hp
 have ha:¬ Even (p.1^2+p.2^2):=by
  rw [hp.2,Int.even_coe_nat n]; exact fun ⟨k,hk⟩=>hd ⟨k,by omega⟩
 rw [Int.even_add] at ha; simp only [sq,Int.even_mul] at ha
 simp only [QL]; by_cases hx:Even p.1 <;> by_cases hy:Even p.2 <;> simp [hx,hy] at ha ⊢
open Finset in
lemma QeS:Qg*Qf=Qh 2 (Qf^2):=by
 ext n
 conv_lhs=>rw [QhO,QhG]
 rw [Qel (fun _=>1) QL (fun _=>rfl) QdO,QT,sq]
 by_cases hd:2∣ n
 · rw [if_pos hd]; rcases hd with ⟨m,rfl⟩
   rw [Nat.mul_div_cancel_left m (by decide:0 < 2),QhG,
       Qel QL QL QdO QdO,Qj8]
   exact sum_congr rfl fun q _=>by simp [Qn2]
 · rw [if_neg hd]
   have ha:∑ p∈ QbC n,(1:ℤ)*QL p.2=∑ p∈ QbC n,(1:ℤ)*QL p.1:=by
    refine sum_nbij (fun p=>(p.2,p.1)) ?_ ?_ ?_ ?_
    · intro p hp; simp only [QbC,mem_filter,mem_product,mem_Icc] at hp ⊢
      exact ⟨⟨hp.1.2,hp.1.1⟩,by linarith⟩
    · intro _ _ _ _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
    · intro p hp; refine ⟨(p.2,p.1),?_,rfl⟩
      simp only [mem_coe,QbC,mem_filter,mem_product,mem_Icc] at hp ⊢
      exact ⟨⟨hp.1.2,hp.1.1⟩,by linarith⟩
    · intro _ _; rfl
   have hz:∑ p∈ QbC n,(1:ℤ)*QL p.2+∑ p∈ QbC n,(1:ℤ)*QL p.1=0:=by
    rw [←sum_add_distrib]
    exact sum_eq_zero fun p hp=>by have:=QiL hd hp; linarith
   linarith
open PowerSeries Finset in
lemma Qoj :
  Qg^2+Qf^2=2*Qh 2 (Qg^2):=by
 ext n; rw [map_add,sq,sq]
 conv_lhs =>
  rw [QhO,QhG,
      Qel (fun _=>1) (fun _=>1) (fun _=>rfl) (fun _=>rfl),
      Qel QL QL QdO QdO]
 rw [←sum_add_distrib,show (2:PowerSeries ℤ)=C 2 from rfl,
     coeff_C_mul,QT]
 by_cases hd:2∣ n
 · rw [if_pos hd]; rcases hd with ⟨m,rfl⟩
   rw [Nat.mul_div_cancel_left m (by decide:0 < 2),QhO,
       Qel (fun _=>1) (fun _=>1) (fun _=>rfl) (fun _=>rfl),
       Qj8,mul_sum]
   refine sum_congr rfl fun q _=>?_
   have hp:QL (q.1+q.2)*QL (q.1 - q.2)=1:=by
    rw [←QiH,show (q.1+q.2)+(q.1 - q.2)=2*q.1 by ring]; simp [QL]
   linarith
 · rw [if_neg hd,mul_zero]
   refine sum_eq_zero fun p hp=>?_
   have ho:=QiL hd hp
   have ha:QL p.2*QL p.2=1:=by simp only [QL]; split_ifs <;> norm_num
   rw [ho]; linear_combination -ha
lemma Qjj:Qy^2 - Qp^2=Qh 2 (Qf^2):=by
 calc Qy^2 - Qp^2=(Qy+Qp)*(Qy - Qp):=by ring
  _=Qg*Qf:=by rw [←Qct,←QeQ]
  _=Qh 2 (Qf^2):=QeS
open PowerSeries in
lemma QgG:Qy^2+Qp^2=Qh 2 (Qg^2):=by
 have h:2*(Qy^2+Qp^2)=2*Qh 2 (Qg^2):=by
  calc 2*(Qy^2+Qp^2)=(Qy+Qp)^2+(Qy - Qp)^2:=by ring
   _=Qg^2+Qf^2:=by rw [←Qct,←QeQ]
   _=2*Qh 2 (Qg^2):=Qoj
 ext n; have hn:=congrArg (coeff n) h
 have hC:∀ g:PowerSeries ℤ,coeff n (2*g)=2*coeff n g :=
  fun g=>by rw [show (2:PowerSeries ℤ)=C 2 from rfl,coeff_C_mul]
 rw [hC,hC] at hn; omega
lemma Qof:Qy^4 - Qp^4=Qh 4 Qd:=by
 calc Qy^4 - Qp^4=(Qy^2+Qp^2)*(Qy^2 - Qp^2):=by ring
  _=Qh 2 (Qg^2)*Qh 2 (Qf^2):=by rw [QgG,Qjj]
  _=Qh 2 ((Qg*Qf)^2):=by rw [←Qde 2 (by decide),mul_pow]
  _=Qh 2 ((Qh 2 (Qf^2))^2):=by rw [QeS]
  _=Qh 2 (Qh 2 (Qf^4)):=by rw [←QcX 2 (by decide),←pow_mul]
  _=Qh 4 Qd:=by rw [QdN 2 2 (by decide) (by decide),Qd]
lemma Qoc:Ql 2 (Qg^2)=Qg^2:=by
 have hb:Qg^2=Qh 2 (Qg^2)+2*(Qy*Qp):=by
  calc Qg^2=(Qy+Qp)^2:=by rw [Qct]
   _=(Qy^2+Qp^2)+2*(Qy*Qp):=by ring
   _=Qh 2 (Qg^2)+2*(Qy*Qp):=by rw [QgG]
 have ha:QB 2 1 (2*(Qy*Qp)):=by
  have h1:=(QfS.of_dvd (by decide:2∣ 4)).mul (QcB.of_dvd (by decide:2∣ 8))
  simpa using h1.nat_mul 2
 conv_lhs=>rw [hb]
 rw [QgM,Qc4 2 (by decide),QgT ha,add_zero]
theorem QjF (hoverp:QA*Qf=1) :
  Ql 4 QA*Qd=Qg^3:=by
 have h1:QA*Qh 2 (Qf^2)=Qg:=by
  calc QA*Qh 2 (Qf^2)=QA*(Qg*Qf):=by rw [QeS]
   _=(QA*Qf)*Qg:=by ring
   _=Qg:=by rw [hoverp,one_mul]
 have h2:Ql 2 QA*Qf^2=Qh 2 Qg:=by
  have:=congrArg (Ql 2) h1
  rwa [Qc3 2 (by decide),Qfn] at this
 have h3:Ql 2 QA*Qh 2 Qd=Qh 2 Qg*Qg^2:=by
  calc Ql 2 QA*Qh 2 Qd=Ql 2 QA*Qh 2 ((Qf^2)^2):=by rw [Qd,←pow_mul]
   _=Ql 2 QA*(Qh 2 (Qf^2))^2:=by rw [QcX 2 (by decide)]
   _=Ql 2 QA*(Qg*Qf)^2:=by rw [QeS]
   _=(Ql 2 QA*Qf^2)*Qg^2:=by ring
   _=Qh 2 Qg*Qg^2:=by rw [h2]
 have h4:=congrArg (Ql 2) h3
 rw [Qc3 2 (by decide),QhR,Qj4 2 (by decide),Qoc] at h4
 simpa [pow_succ,mul_comm,mul_left_comm,mul_assoc] using h4
set_option maxHeartbeats 800000 in
theorem Qot (hoverp:QA*Qf=1) :
  (Ql 16 QA).map (Int.castRingHom (ZMod 7))*(Qd^4).map (Int.castRingHom (ZMod 7)) =
    (Qg^7*(Qe^2 - Qe*Qd+Qd^2)).map (Int.castRingHom (ZMod 7)):=by
 have:Fact (Nat.Prime 7):=⟨by decide⟩
 set φ:=Int.castRingHom (ZMod 7)
 set o:=QA.map φ; set t3:=Qg.map φ; set t4:=Qf.map φ
 set X7:=Qe.map φ; set Y7:=Qd.map φ
 have hl:Ql 4 o*Y7=t3^3:=by
  have:=congrArg (PowerSeries.map φ) (QjF hoverp); simpa only [map_mul,map_pow,Qhv] using this
 have hg:t3*t4=Qh 2 (t4^2):=by
  have:=congrArg (PowerSeries.map φ) QeS; simpa only [map_mul,map_pow,Qf2] using this
 have hc:Y7=t4^4:=by simp [Y7,Qd,t4]
 have hp:X7=t3^4:=by simp [X7,Qe,t3]
 have hi:Ql 4 o*Qh 2 (Y7^2)=t3^7:=by
  calc Ql 4 o*Qh 2 (Y7^2)=Ql 4 o*Qh 2 ((t4^2)^4):=by rw [hc,←pow_mul,←pow_mul]
   _=Ql 4 o*(Qh 2 (t4^2))^4:=by rw [QcX 2 (by decide)]
   _=Ql 4 o*(t3*t4)^4:=by rw [hg]
   _=(Ql 4 o*Y7)*t3^4:=by rw [hc]; ring
   _=t3^7:=by rw [hl]; ring
 have hb:Ql 2 t3=Qh 2 t3:=by
  have:=congrArg (PowerSeries.map φ) Qfn; simpa only [Qhv,Qf2] using this
 have hm:Ql 2 (t3^7)=Qh 2 (t3^7):=by
  rw [Qlx 7 t3,QlI 2 7 (by decide) (by decide),hb,
      QdN 7 2 (by decide) (by decide),mul_comm 7 2,←QdN 2 7 (by decide) (by decide)]
 have hu:Ql 8 o*Y7^2=Qh 2 (t3^7):=by
  have:=congrArg (Ql 2) hi; rw [Qc3 2 (by decide),QhR,hm] at this; simpa using this
 have hq:Ql 8 o*Qh 2 (Y7^4)=Qh 2 (t3^7)*t3^8:=by
  calc Ql 8 o*Qh 2 (Y7^4)=Ql 8 o*Qh 2 ((t4^2)^8):=by rw [hc,←pow_mul,←pow_mul]
   _=Ql 8 o*(Qh 2 (t4^2))^8:=by rw [QcX 2 (by decide)]
   _=Ql 8 o*(t3*t4)^8:=by rw [hg]
   _=(Ql 8 o*Y7^2)*t3^8:=by rw [hc]; ring
   _=Qh 2 (t3^7)*t3^8:=by rw [hu]
 have hj:Ql 2 (t3^8)=X7^2 - X7*Y7+Y7^2:=by
  set A7:=Qy.map φ; set B7:=Qp.map φ
  have ho:t3=A7+B7:=by simpa only [map_add] using congrArg (PowerSeries.map φ) Qct
  have hs:A7^2+B7^2=Qh 2 (t3^2):=by
   simpa only [map_add,map_pow,Qf2] using congrArg (PowerSeries.map φ) QgG
  have hd:A7^2 - B7^2=Qh 2 (t4^2):=by
   simpa only [map_sub,map_pow,Qf2] using congrArg (PowerSeries.map φ) Qjj
  have hn:(7:PowerSeries (ZMod 7))=0:=by
   rw [←map_ofNat PowerSeries.C 7,show (7:ZMod 7)=0 from rfl,map_zero]
  have hk:t3^8=Qh 2 (X7^2 - X7*Y7+Y7^2) +
    (8*A7^7+56*A7^5*B7^2+56*A7^3*B7^4+8*A7*B7^6)*B7:=by
   have hV:Qh 2 (X7^2 - X7*Y7+Y7^2) =
     (A7^2+B7^2)^4 - (A7^2+B7^2)^2*(A7^2 - B7^2)^2+(A7^2 - B7^2)^4:=by
    rw [hs,hd,←QcX 2 (by decide),←QcX 2 (by decide),←QcX 2 (by decide),
        ←QcX 2 (by decide),←Qde 2 (by decide),←Qir,←QiV]
    congr 1; rw [hp,hc]; ring
   rw [hV,ho]
   linear_combination (4*A7^6*B7^2+8*A7^4*B7^4+4*A7^2*B7^6)*hn
  have he:QB 2 0 A7:=(QfS.of_dvd (by decide:2∣ 4)).map φ
  have ha:QB 2 1 B7:=(QcB.of_dvd (by decide:2∣ 8)).map φ
  have hf:QB 2 0 (B7^2):=(ha.pow 2).of_mod rfl
  have hr:QB 2 0 (8*A7^7+56*A7^5*B7^2+56*A7^3*B7^4+8*A7*B7^6):=by
   have h1:QB 2 0 (8*A7^7):=((he.pow 7).of_mod rfl).nat_mul 8
   have h2:QB 2 0 (56*A7^5*B7^2):=by
    rw [mul_assoc]; exact (((he.pow 5).mul hf).of_mod rfl).nat_mul 56
   have h3:QB 2 0 (56*A7^3*B7^4):=by
    rw [mul_assoc,show B7^4=(B7^2)^2 by ring]
    exact (((he.pow 3).mul (hf.pow 2)).of_mod rfl).nat_mul 56
   have h4:QB 2 0 (8*A7*B7^6):=by
    rw [mul_assoc,show B7^6=(B7^2)^3 by ring]
    exact ((he.mul (hf.pow 3)).of_mod rfl).nat_mul 8
   exact ((h1.add h2).add h3).add h4
  have ht:Ql 2 ((8*A7^7+56*A7^5*B7^2+56*A7^3*B7^4+8*A7*B7^6)*B7)=0 :=
   QgT ((hr.mul ha).of_mod rfl)
  rw [hk,QgM,Qc4 2 (by decide),ht,add_zero]
 have hh:=congrArg (Ql 2) hq
 rw [Qc3 2 (by decide),QhR,Qj4 2 (by decide),hj,
     show 8*2=16 from rfl] at hh
 simp only [Qhv,map_pow,map_mul,map_add,map_sub]
 exact hh
noncomputable def Qbw:PowerSeries ℤ:=Qh 16 Qg
noncomputable def Qbu:PowerSeries ℤ:=Qh 4 Qp
noncomputable def QR:PowerSeries ℤ:=Qy^4
noncomputable def Q0:PowerSeries ℤ:=(Qbw - Qbu)^4
lemma Qmy:Qy=Qbw+Qbu:=by
 rw [Qy,Qct,QiV,Qbw,Qbu,Qy,QdN 4 4 (by decide) (by decide)]
lemma QmQ:Qbw - Qbu=Qh 4 Qf:=by
 rw [QeQ,Qir,Qbw,Qbu,Qy,QdN 4 4 (by decide) (by decide)]
lemma Qi1:Qp^4=QR - Q0:=by
 have hW:Q0=Qh 4 Qd:=by rw [Q0,QmQ,←QcX 4 (by decide),Qd]
 have h1:=Qof; rw [←hW] at h1; rw [QR]; linear_combination -h1
lemma QfH:QB 8 0 Qbw:=by
 intro n hn; rw [Qbw,QT,if_neg]; intro ⟨k,hk⟩; omega
lemma QfD:QB 8 4 Qbu:=by
 intro n hn; rw [Qbu,QT]; split_ifs with hd
 · rcases hd with ⟨k,rfl⟩; rw [Nat.mul_div_cancel_left k (by decide:0 < 4)]
   exact QcB k (by omega)
 · rfl
def QV {R:Type*} [CommRing R] (f g:PowerSeries R):Prop :=
 ∃ x y:PowerSeries R,QB 8 0 x∧ QB 8 4 y∧ f=x+y∧ g=x - y
lemma QV.zero {R:Type*} [CommRing R]:QV (0:PowerSeries R) 0 :=
 ⟨0,0,QB.zero 8 0,QB.zero 8 4,by simp,by simp⟩
lemma QV.one {R:Type*} [CommRing R]:QV (1:PowerSeries R) 1 :=
 ⟨1,0,by simpa using (QB.zero 8 0).pow 0,QB.zero 8 4,by simp,by simp⟩
lemma QV.add {R:Type*} [CommRing R] {f1 g1 f2 g2:PowerSeries R}
  (h1:QV f1 g1) (h2:QV f2 g2):QV (f1+f2) (g1+g2):=by
 rcases h1 with ⟨x1,y1,hd,ha,rfl,rfl⟩; rcases h2 with ⟨x2,y2,hb,hc,rfl,rfl⟩
 exact ⟨x1+x2,y1+y2,hd.add hb,ha.add hc,by ring,by ring⟩
open PowerSeries in
lemma QV.C_mul {R:Type*} [CommRing R] (c:R) {f g:PowerSeries R}
  (h:QV f g):QV (C c*f) (C c*g):=by
 rcases h with ⟨x,y,hx,hy,rfl,rfl⟩
 exact ⟨C c*x,C c*y,hx.C_mul c,hy.C_mul c,by ring,by ring⟩
lemma QV.mul {R:Type*} [CommRing R] {f1 g1 f2 g2:PowerSeries R}
  (h1:QV f1 g1) (h2:QV f2 g2):QV (f1*f2) (g1*g2):=by
 rcases h1 with ⟨x1,y1,hd,ha,rfl,rfl⟩; rcases h2 with ⟨x2,y2,hb,hc,rfl,rfl⟩
 exact ⟨x1*x2+y1*y2,x1*y2+y1*x2,(hd.mul hb).add ((ha.mul hc).of_mod rfl),
  (hd.mul hc).add ((ha.mul hb).of_mod rfl),by ring,by ring⟩
lemma QV.pow {R:Type*} [CommRing R] {f g:PowerSeries R}
  (h:QV f g) (k:ℕ):QV (f^k) (g^k):=by
 induction k with
 | zero=>simpa using QV.one
 | succ k ih=>rw [pow_succ,pow_succ]; exact ih.mul h
lemma QV.symm {R:Type*} [CommRing R] {f g:PowerSeries R}
  (h:QV f g):QV g f:=by
 rcases h with ⟨x,y,hx,hy,rfl,rfl⟩; exact ⟨x,-y,hx,hy.neg,by ring,by ring⟩
lemma QV.map {R S:Type*} [CommRing R] [CommRing S] (φ:R →+* S)
  {f g:PowerSeries R} (h:QV f g):QV (f.map φ) (g.map φ):=by
 rcases h with ⟨x,y,hx,hy,rfl,rfl⟩; exact ⟨x.map φ,y.map φ,hx.map φ,hy.map φ,by simp,by simp⟩
open PowerSeries in
lemma QnK:QV QR Q0:=by
 refine ⟨Qbw^4+C 6*Qbw^2*Qbu^2+Qbu^4,
  C 4*Qbw^3*Qbu+C 4*Qbw*Qbu^3,?_,?_,?_,?_⟩
 · exact (((QfH.pow 4).of_mod rfl).add
    (by rw [mul_assoc]; exact (((QfH.pow 2).mul (QfD.pow 2)).of_mod rfl).C_mul 6)).add
    ((QfD.pow 4).of_mod rfl)
 · have h1:QB 8 4 (C 4*Qbw^3*Qbu):=by
    rw [mul_assoc]; exact (((QfH.pow 3).mul QfD).of_mod rfl).C_mul 4
   have h2:QB 8 4 (C 4*Qbw*Qbu^3):=by
    rw [mul_assoc]; exact ((QfH.mul (QfD.pow 3)).of_mod rfl).C_mul 4
   exact h1.add h2
 · rw [QR,Qmy,show C (4:ℤ)=4 from rfl,show C (6:ℤ)=6 from rfl]; ring
 · rw [Q0,show C (4:ℤ)=4 from rfl,show C (6:ℤ)=6 from rfl]; ring
open PowerSeries in
lemma Qlk {p:ℕ} (inv2:ZMod p) (h2:(2:ZMod p)*inv2=1)
  {f g:PowerSeries (ZMod p)} (hsp:QV f g) (hanti:f+g=0):QB 8 4 f:=by
 rcases hsp with ⟨x,y,hx,hy,rfl,rfl⟩
 have hb:C (2:ZMod p)*x=0:=by
  rw [show C (2:ZMod p)*x=(x+y)+(x - y) by rw [show C (2:ZMod p)=2 from rfl]; ring,hanti]
 have ha:x=0:=by
  calc x=C (1:ZMod p)*x:=by simp
   _=C (inv2*2)*x:=by rw [mul_comm inv2 2,h2]
   _=C inv2*(C 2*x):=by rw [map_mul,mul_assoc]
   _=0:=by rw [hb,mul_zero]
 rw [ha,zero_add]; exact hy
open PowerSeries in
lemma Qnt {p:ℕ} (inv2:ZMod p) (h2:(2:ZMod p)*inv2=1)
  {f g:PowerSeries (ZMod p)} (hsp:QV f g) (hsym:f=g):QB 8 0 f:=by
 rcases hsp with ⟨x,y,hx,hy,rfl,rfl⟩
 have ha:C (2:ZMod p)*y=0:=by
  rw [show C (2:ZMod p)*y=(x+y) - (x - y) by rw [show C (2:ZMod p)=2 from rfl]; ring,hsym,sub_self]
 have hb:y=0:=by
  calc y=C (1:ZMod p)*y:=by simp
   _=C (inv2*2)*y:=by rw [mul_comm inv2 2,h2]
   _=C inv2*(C 2*y):=by rw [map_mul,mul_assoc]
   _=0:=by rw [ha,mul_zero]
 rw [hb,add_zero]; exact hx
abbrev Qb:ℕ:=65536
def QG (bound:ℕ):ℕ→ ℕ→ Bool
 | 0,v=>decide (v < bound)
 | k+1,v=>let s:=Qb^(2^k); QG bound k (v % s) && QG bound k (v / s)
def Q6 (p k lhs c:ℕ):Bool :=
 decide (c≤ lhs) && ((lhs - c) % p == 0) && QG p k c && QG 2800 k ((lhs - c) / p)
def Q1 (r:ℕ):ℕ→ ℕ→ ℕ
 | 0,v=>(v / Qb^r) % Qb
 | k+1,v=>let big:=Qb^(4*2^k); let sm:=Qb^(2^k); Q1 r k (v % big)+sm*Q1 r k (v / big)
def Qcg (p d:ℕ):ℕ→ ℕ→ ℕ→ Bool
 | 0,i,v=>if d < i then true else (((v / Qb^i) % Qb)+((v / Qb^(d - i)) % Qb)) % p == 0
 | k+1,i,v=>Qcg p d k i v && Qcg p d k (i+2^k) v
def Qdg (p d:ℕ):ℕ→ ℕ→ ℕ→ Bool
 | 0,i,v=>if d < i then true else ((v / Qb^i) % Qb) % p == ((v / Qb^(d - i)) % Qb) % p
 | k+1,i,v=>Qdg p d k i v && Qdg p d k (i+2^k) v
noncomputable def Qc {p:ℕ} (u w:PowerSeries (ZMod p)) (d v:ℕ):PowerSeries (ZMod p) :=
 ∑ i∈ Finset.range (d+1),(((v / Qb^i) % Qb:ℕ):PowerSeries (ZMod p))*u^(d - i)*w^i
open PowerSeries in
lemma QbK (p n:ℕ):(((n % p:ℕ):PowerSeries (ZMod p)))=(n:PowerSeries (ZMod p)):=by
 rw [←map_natCast C,←map_natCast C,ZMod.natCast_mod]
lemma QfC (p:ℕ):(p:PowerSeries (ZMod p))=0:=by
 rw [←map_natCast PowerSeries.C,ZMod.natCast_self,map_zero]
lemma Qbz {bound:ℕ} (hb:bound≤ Qb) :
  ∀ k v:ℕ,QG bound k v=true →
    v < Qb^(2^k)∧ ∀ i:ℕ,(v / Qb^i) % Qb < bound:=by
 intro k
 induction k with
 | zero =>
   intro v hv; simp only [QG,decide_eq_true_eq] at hv
   refine ⟨by simpa using lt_of_lt_of_le hv hb,fun i=>?_⟩
   cases i with
   | zero=>simp only [pow_zero,Nat.div_one,Nat.mod_eq_of_lt (lt_of_lt_of_le hv hb)]; exact hv
   | succ i =>
     have:v < Qb^(i+1):=lt_of_lt_of_le (lt_of_lt_of_le hv hb)
      (Nat.le_self_pow (Nat.succ_ne_zero i) Qb)
     rw [Nat.div_eq_of_lt this]; simp; omega
 | succ k ih =>
   intro v hv
   simp only [QG,Bool.and_eq_true] at hv
   set s:=Qb^(2^k)
   have hc:=ih (v % s) hv.1
   have ha:=ih (v / s) hv.2
   have hd:0 < Qb:=by decide
   have hj:0 < s:=pow_pos hd _
   have hg:s*s=Qb^(2^(k+1)):=by
    simp only [s,←pow_add,pow_succ]; ring_nf
   refine ⟨?_,fun i=>?_⟩
   · have h1:v=v % s+s*(v / s):=(Nat.mod_add_div v s).symm
     rw [h1,←hg]
     have:v / s+1≤ s:=ha.1
     nlinarith [hc.1]
   · by_cases hi:i < 2^k
     · have he:Qb^(i+1)∣ s:=pow_dvd_pow Qb hi
       have hh:(v / Qb^i) % Qb=((v % s) / Qb^i) % Qb:=by
        rcases he with ⟨t,ht⟩
        have h1:v=v % s+s*(v / s):=(Nat.mod_add_div v s).symm
        have hmul:s*(v / s)=Qb^i*(Qb*(t*(v / s))):=by rw [ht,pow_succ]; ring
        conv_lhs=>rw [h1,hmul]
        rw [Nat.add_mul_div_left _ _ (pow_pos hd i),Nat.add_mul_mod_self_left]
       rw [hh]; exact hc.2 i
     · have hf:Qb^i=s*Qb^(i - 2^k):=by
        simp only [s,←pow_add]; congr 1; omega
       rw [hf,←Nat.div_div_eq_div_mul]; exact ha.2 (i - 2^k)
open Finset in
lemma QcM :
  ∀ (N v:ℕ),v < Qb^N→ v=∑ i∈ range N,((v / Qb^i) % Qb)*Qb^i:=by
 intro N
 induction N with
 | zero=>intro v hv; simp at hv; simp [hv]
 | succ N ih =>
   intro v hv
   have ha:0 < Qb:=by decide
   have hb:v / Qb < Qb^N:=by
    rw [Nat.div_lt_iff_lt_mul ha]; rwa [pow_succ] at hv
   rw [sum_range_succ']
   simp only [pow_zero,Nat.div_one,mul_one,pow_succ',←Nat.div_div_eq_div_mul]
   have h1:=ih (v / Qb) hb
   have h2:∑ k∈ range N,(v / Qb / Qb^k % Qb)*(Qb*Qb^k) =
     Qb*∑ k∈ range N,(v / Qb / Qb^k % Qb)*Qb^k:=by
    rw [mul_sum]; refine sum_congr rfl fun _ _=>by ring
   rw [h2,←h1,add_comm,Nat.mod_add_div]
open Finset in
lemma QdP :
  ∀ (N:ℕ) (f:ℕ→ ℕ),(∀ i < N,f i < Qb) →
    (∑ i∈ range N,f i*Qb^i) < Qb^N ∧
    ∀ r < N,((∑ i∈ range N,f i*Qb^i) / Qb^r) % Qb=f r:=by
 intro N
 induction N with
 | zero=>intro f _; simp
 | succ N ih =>
   intro f hf
   have ha:0 < Qb:=by decide
   have ih':=ih (fun i=>f (i+1)) (fun i hi=>hf (i+1) (by omega))
   have hsum:∑ i∈ range (N+1),f i*Qb^i =
     f 0+Qb*∑ i∈ range N,f (i+1)*Qb^i:=by
    rw [sum_range_succ',mul_sum,add_comm]
    simp only [pow_zero,mul_one,pow_succ']
    congr 1; refine sum_congr rfl fun _ _=>by ring
   rw [hsum]
   set S:=∑ i∈ range N,f (i+1)*Qb^i
   have h0:f 0 < Qb:=hf 0 (Nat.zero_lt_succ N)
   refine ⟨?_,fun r hr=>?_⟩
   · rw [pow_succ']; have:S+1≤ Qb^N:=ih'.1; nlinarith
   · cases r with
     | zero=>simp [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h0]
     | succ r =>
       rw [pow_succ',←Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ ha,
           Nat.div_eq_of_lt h0,zero_add]
       exact ih'.2 r (by omega)
open Finset in
lemma QgB {p k d lhs c:ℕ} (hp:p≤ 23) (hd:d < 2^k)
  (hchk:Q6 p k lhs c=true) (u w:PowerSeries (ZMod p)) :
  Qc u w d lhs=Qc u w d c:=by
 simp only [Q6,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hchk
 rcases hchk with ⟨⟨⟨hj,hh⟩,hc⟩,hq⟩
 set q:=(lhs - c) / p
 have hf:lhs=c+p*q:=by
  have:p*q=lhs - c:=Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hh)
  omega
 have hb:=Qbz (le_trans hp (by decide:23≤ Qb)) k c hc
 have ha:=Qbz (by decide:2800≤ Qb) k q hq
 have hsum:lhs=∑ i∈ range (2^k),
   ((c / Qb^i) % Qb+p*((q / Qb^i) % Qb))*Qb^i:=by
  conv_lhs=>rw [hf,QcM (2^k) c hb.1,QcM (2^k) q ha.1]
  rw [mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun _ _=>by ring
 have hg:=(QdP (2^k)
  (fun i=>(c / Qb^i) % Qb+p*((q / Qb^i) % Qb))
  (fun i _=>by have h1:=hb.2 i; have h2:=ha.2 i; nlinarith)).2
 refine sum_congr rfl fun i hi=>?_
 have he:i < 2^k:=lt_of_lt_of_le (mem_range.mp hi) (by omega)
 rw [hsum,hg i he,Nat.cast_add,Nat.cast_mul,QfC p,zero_mul,add_zero]
open Finset in
lemma Qkq {da db a b:ℕ}
  (ha_lt:a < Qb^(da+1)) (hb_lt:b < Qb^(db+1)) :
  a*b=∑ r∈ range (da+db+1),
   (∑ x∈ Finset.HasAntidiagonal.antidiagonal r,
     ((a / Qb^x.1) % Qb)*((b / Qb^x.2) % Qb))*Qb^r:=by
 have hb:∀ i,da < i→ (a / Qb^i) % Qb=0:=fun i hi=>by
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le ha_lt (Nat.pow_le_pow_right (by decide) hi))]; simp
 have hc:∀ j,db < j→ (b / Qb^j) % Qb=0:=fun j hj=>by
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le hb_lt (Nat.pow_le_pow_right (by decide) hj))]; simp
 conv_lhs=>rw [QcM (da+1) a ha_lt,QcM (db+1) b hb_lt]
 rw [sum_mul_sum]
 have he:∀ r∈ range (da+db+1),
   (∑ x∈ Finset.HasAntidiagonal.antidiagonal r,
     ((a / Qb^x.1) % Qb)*((b / Qb^x.2) % Qb))*Qb^r =
   ∑ x∈ (range (da+1) ×ˢ range (db+1)).filter (fun x=>x.1+x.2=r),
     (((a / Qb^x.1) % Qb)*Qb^x.1)*(((b / Qb^x.2) % Qb)*Qb^x.2):=by
  intro r _
  rw [sum_mul,←sum_filter_of_ne (p:=fun x:ℕ × ℕ=>x.1≤ da∧ x.2≤ db)]
  · refine sum_congr ?_ fun x hx=>?_
    · ext ⟨i,j⟩
      simp only [mem_filter,Finset.HasAntidiagonal.mem_antidiagonal,mem_product,
       mem_range]; omega
    · simp only [mem_filter] at hx; rw [←hx.2,pow_add]; ring
  · intro x _ ha; by_contra h
    rcases (show da < x.1∨ db < x.2 by omega) with h1 | h2
    · simp [hb x.1 h1] at ha
    · simp [hc x.2 h2] at ha
 have hd:range (da+1) ×ˢ range (db+1) =
   (range (da+db+1)).biUnion
     (fun r=>(range (da+1) ×ˢ range (db+1)).filter (fun x=>x.1+x.2=r)):=by
  ext ⟨i,j⟩
  simp only [mem_biUnion,mem_range,mem_filter,mem_product]
  exact ⟨fun h=>⟨i+j,by omega,h,rfl⟩,fun ⟨_,_,h,_⟩=>h⟩
 rw [sum_congr rfl he,←sum_biUnion,←hd]
 · rw [sum_product]
 intro r1 _ r2 _ ha; dsimp only [Function.onFun]; rw [disjoint_left]; intro x h1 h2
 simp only [mem_filter] at h1 h2; exact ha (h1.2.symm.trans h2.2)
open Finset in
lemma Qjg {p da db a b:ℕ}
  (ha_lt:a < Qb^(da+1)) (hb_lt:b < Qb^(db+1))
  (hcarry:∀ r≤ da+db,
    (∑ x∈ Finset.HasAntidiagonal.antidiagonal r,
      ((a / Qb^x.1) % Qb)*((b / Qb^x.2) % Qb)) < Qb)
  (u w:PowerSeries (ZMod p)) :
  Qc u w da a*Qc u w db b=Qc u w (da+db) (a*b):=by
 have hb:∀ i,da < i→ (a / Qb^i) % Qb=0:=fun i hi=>by
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le ha_lt (Nat.pow_le_pow_right (by decide) hi))]; simp
 have hf:∀ j,db < j→ (b / Qb^j) % Qb=0:=fun j hj=>by
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le hb_lt (Nat.pow_le_pow_right (by decide) hj))]; simp
 let f:ℕ→ ℕ:=fun r =>
  ∑ x∈ Finset.HasAntidiagonal.antidiagonal r,
    ((a / Qb^x.1) % Qb)*((b / Qb^x.2) % Qb)
 have hc:a*b=∑ r∈ range (da+db+1),f r*Qb^r:=Qkq ha_lt hb_lt
 have hg:=(QdP (da+db+1) f (fun r hr=>hcarry r (by omega))).2
 rw [Qc,Qc,Qc,sum_mul_sum]
 have he:∀ r∈ range (da+db+1),
   (((a*b / Qb^r) % Qb:ℕ):PowerSeries (ZMod p))*u^(da+db - r)*w^r =
   ∑ x∈ (range (da+1) ×ˢ range (db+1)).filter (fun x=>x.1+x.2=r),
     (((a / Qb^x.1) % Qb:ℕ):PowerSeries (ZMod p))*u^(da - x.1)*w^x.1 *
     ((((b / Qb^x.2) % Qb:ℕ):PowerSeries (ZMod p))*u^(db - x.2)*w^x.2):=by
  intro r hr
  have hd:r < da+db+1:=mem_range.mp hr
  rw [hc,hg r hd]
  simp only [f,Nat.cast_sum,Nat.cast_mul,sum_mul]
  rw [←sum_filter_of_ne (p:=fun x:ℕ × ℕ=>x.1≤ da∧ x.2≤ db)]
  · refine sum_congr ?_ fun x hx=>?_
    · ext ⟨i,j⟩
      simp only [mem_filter,Finset.HasAntidiagonal.mem_antidiagonal,mem_product,
       mem_range]; omega
    · simp only [mem_filter,mem_product,mem_range] at hx
      have hk:da+db - r=(da - x.1)+(db - x.2):=by omega
      rw [hk,←hx.2,pow_add,pow_add]; ring
  · intro x _ ha; by_contra h
    rcases (show da < x.1∨ db < x.2 by omega) with h1 | h2
    · simp [hb x.1 h1] at ha
    · simp [hf x.2 h2] at ha
 have hh:range (da+1) ×ˢ range (db+1) =
   (range (da+db+1)).biUnion
     (fun r=>(range (da+1) ×ˢ range (db+1)).filter (fun x=>x.1+x.2=r)):=by
  ext ⟨i,j⟩
  simp only [mem_biUnion,mem_range,mem_filter,mem_product]
  exact ⟨fun h=>⟨i+j,by omega,h,rfl⟩,fun ⟨_,_,h,_⟩=>h⟩
 rw [sum_congr rfl he,←sum_biUnion,←hh]
 · rw [sum_product]
 intro r1 _ r2 _ ha; dsimp only [Function.onFun]; rw [disjoint_left]; intro x h1 h2
 simp only [mem_filter] at h1 h2; exact ha (h1.2.symm.trans h2.2)
open Finset in
lemma QN {p:ℕ} (u w:PowerSeries (ZMod p)) (ka kb kc da db a b c:ℕ)
    (hp:p≤ 23:=by decide) (hr:da < 2^ka:=by decide) (hq:db < 2^kb:=by decide)
    (hf:da+db < 2^kc:=by decide) (hg:(da+1)*p*p≤ Qb:=by decide)
    (ha:QG p ka a=true:=by rfl) (hb:QG p kb b=true:=by rfl)
    (hd:a < Qb^(da+1):=by decide) (hl:b < Qb^(db+1):=by decide)
    (ho:Q6 p kc (a*b) c=true:=by rfl) :
    Qc u w da a*Qc u w db b=Qc u w (da+db) c:=by
  have hk:=Qbz (le_trans hp (by decide:23≤ Qb)) ka a ha
  have hm:=Qbz (le_trans hp (by decide:23≤ Qb)) kb b hb
  have hn:∀ r≤ da+db,
      (∑ x∈ Finset.HasAntidiagonal.antidiagonal r,
        ((a / Qb^x.1) % Qb)*((b / Qb^x.2) % Qb)) < Qb:=by
    intro r _
    have hh:∀ i,da < i→ (a / Qb^i) % Qb=0:=fun i hi=>by
      rw [Nat.div_eq_of_lt (lt_of_lt_of_le hd (Nat.pow_le_pow_right (by decide) hi))]; simp
    calc ∑ x∈ Finset.HasAntidiagonal.antidiagonal r,((a / Qb^x.1) % Qb)*((b / Qb^x.2) % Qb)
        = ∑ x∈ (Finset.HasAntidiagonal.antidiagonal r).filter (fun x=>x.1≤ da),
            ((a / Qb^x.1) % Qb)*((b / Qb^x.2) % Qb):=by
          symm; refine sum_filter_of_ne fun x _ hj=>?_
          by_contra h; simp [hh x.1 (by omega)] at hj
      _≤ ∑ _∈ (Finset.HasAntidiagonal.antidiagonal r).filter (fun x=>x.1≤ da),(p - 1)*(p - 1):=by
          refine sum_le_sum fun x _=>Nat.mul_le_mul (Nat.le_sub_one_of_lt (hk.2 x.1)) (Nat.le_sub_one_of_lt (hm.2 x.2))
      _≤ (da+1)*((p - 1)*(p - 1)):=by
          rw [Finset.sum_const,smul_eq_mul]
          refine Nat.mul_le_mul_right _ ?_
          have he:Function.Injective (fun x:{x // x∈ (Finset.HasAntidiagonal.antidiagonal r).filter (fun x=>x.1≤ da)}=>(⟨x.1.1,by have:=(mem_filter.mp x.2).2; omega⟩:Fin (da+1))):=by
            intro x y h; ext
            · exact congrArg Fin.val h
            · have hx:=Finset.HasAntidiagonal.mem_antidiagonal.mp (mem_filter.mp x.2).1
              have hy:=Finset.HasAntidiagonal.mem_antidiagonal.mp (mem_filter.mp y.2).1
              have h1:=congrArg Fin.val h; dsimp only at h1; omega
          simpa using Fintype.card_le_of_injective _ he
      _ < Qb:=by
          by_cases hc:p=0
          · subst hc; simp
          · exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul'' (Nat.sub_lt (Nat.pos_of_ne_zero hc) Nat.one_pos) (Nat.sub_lt (Nat.pos_of_ne_zero hc) Nat.one_pos)) (Nat.succ_pos da)) (by simpa [mul_assoc] using hg)
  rw [Qjg hd hl hn,QgB hp hf ho]
def Qbi (p k d1 b1:ℕ):ℕ→ List ℕ→ Bool
 | _,[]=>true
 | _,[_]=>true
 | d,a :: b :: rest =>
   decide (d < 2^k∧ d1 < 2^k∧ d+d1 < 2^k∧ (d+1)*p*p≤ Qb ∧
    a < Qb^(d+1)∧ b1 < Qb^(d1+1)) &&
   QG p k a && QG p k b1 && Q6 p k (a*b1) b &&
   Qbi p k d1 b1 (d+d1) (b :: rest)
lemma QbX {p k d1 b1:ℕ} (hp:p≤ 23)
  {u w g1:PowerSeries (ZMod p)} (hb1:Qc u w d1 b1=g1) :
  ∀ (tab:List ℕ) (d0:ℕ) (g0:PowerSeries (ZMod p)),
    Qbi p k d1 b1 d0 tab=true →
    (∀ a rest,tab=a :: rest→ Qc u w d0 a=g0) →
    ∀ j < tab.length,Qc u w (d0+d1*j) (tab.getD j 0)=g0*g1^j:=by
 intro tab
 induction tab with
 | nil=>intro _ _ _ _ j hj; simp at hj
 | cons a rest ih =>
   intro d0 g0 ha h0 j hj
   cases j with
   | zero=>simpa using h0 a rest rfl
   | succ j =>
     cases rest with
     | nil=>simp at hj
     | cons b rest' =>
       simp only [Qbi,Bool.and_eq_true,decide_eq_true_eq] at ha
       rcases ha with ⟨⟨⟨⟨⟨hd,hk,he,hg,halt,hh⟩,hi⟩,hc⟩,hmul⟩,hf⟩
       have hb:Qc u w (d0+d1) b=g0*g1:=by
        rw [←h0 a (b :: rest') rfl,←hb1]
        exact (QN u w k k k d0 d1 a b1 b hp hd hk he hg hi hc halt hh hmul).symm
       have hrec:=ih (d0+d1) (g0*g1) hf (fun _ _ heq=>by cases heq; exact hb) j (by simpa using hj)
       simpa [List.getD_cons_succ,show d0+d1*(j+1)=d0+d1+d1*j by ring,pow_succ',mul_assoc] using hrec
def Qbm (ts:List (ℕ × ℕ × ℕ × ℕ)):ℕ :=
 ts.foldl (fun acc (c,sh,_,v)=>acc+c*Qb^sh*v) 0
noncomputable def QJ {p:ℕ} (u w:PowerSeries (ZMod p)) (d:ℕ)
  (ts:List (ℕ × ℕ × ℕ × ℕ)):PowerSeries (ZMod p) :=
 (ts.map fun (c,sh,di,v) =>
   (c:PowerSeries (ZMod p))*u^(d - di - sh)*w^sh*Qc u w di v).sum
lemma Qjl (ts:List (ℕ × ℕ × ℕ × ℕ)) :
  Qbm ts=(ts.map fun t=>t.1*Qb^t.2.1*t.2.2.2).sum:=by
 have ha:∀ (l:List (ℕ × ℕ × ℕ × ℕ)) (acc:ℕ),
   l.foldl (fun a (c,sh,_,v)=>a+c*Qb^sh*v) acc =
    acc+(l.map fun t=>t.1*Qb^t.2.1*t.2.2.2).sum:=by
  intro l; induction l with
  | nil=>intro acc; simp
  | cons t l ih=>intro acc; simp only [List.foldl_cons,List.map_cons,List.sum_cons,ih]; ring
 simpa [Qbm] using ha ts 0
open Finset in
lemma Qn0 {p:ℕ} (u w:PowerSeries (ZMod p)) (d c sh di v:ℕ)
  (hle:sh+di≤ d) (_hv:v < Qb^(di+1)) :
  (c:PowerSeries (ZMod p))*u^(d - di - sh)*w^sh*Qc u w di v =
    ∑ r∈ range (d+1),
      ((if sh≤ r∧ r≤ sh+di then c*((v / Qb^(r - sh)) % Qb) else 0:ℕ):PowerSeries (ZMod p)) *
        u^(d - r)*w^r:=by
 rw [Qc,mul_sum]; symm
 rw [←sum_filter_of_ne (p:=fun r=>sh≤ r∧ r≤ sh+di)]
 · refine sum_nbij (fun r=>r - sh) ?_ ?_ ?_ ?_
   · intro r hr; simp only [mem_filter,mem_range] at hr ⊢; omega
   · intro r1 ha r2 hc h; dsimp only at h; simp only [mem_coe,mem_filter] at ha hc; omega
   · intro i hi; simp only [mem_coe,mem_range] at hi
     refine ⟨sh+i,?_,by dsimp only; omega⟩
     simp only [mem_coe,mem_filter,mem_range]; omega
   · intro r hr; simp only [mem_filter] at hr
     rw [if_pos hr.2,Nat.cast_mul,
         show u^(d - r)=u^(d - di - sh)*u^(di - (r - sh)) by rw [←pow_add]; congr 1; omega,
         show w^r=w^sh*w^(r - sh) by rw [←pow_add]; congr 1; omega]
     ring
 · intro r _ hb; by_contra h; simp [h] at hb
open Finset in
lemma Qmu (d c sh di v:ℕ) (hle:sh+di≤ d) (hv:v < Qb^(di+1)) :
  c*Qb^sh*v =
   ∑ r∈ range (d+1),
     (if sh≤ r∧ r≤ sh+di then c*((v / Qb^(r - sh)) % Qb) else 0)*Qb^r:=by
 conv_lhs=>rw [QcM (di+1) v hv]
 rw [mul_sum]; symm
 rw [←sum_filter_of_ne (p:=fun r=>sh≤ r∧ r≤ sh+di)]
 · refine sum_nbij (fun r=>r - sh) ?_ ?_ ?_ ?_
   · intro r hr; simp only [mem_filter,mem_range] at hr ⊢; omega
   · intro r1 ha r2 hc h; dsimp only at h; simp only [mem_coe,mem_filter] at ha hc; omega
   · intro i hi; simp only [mem_coe,mem_range] at hi
     refine ⟨sh+i,?_,by dsimp only; omega⟩
     simp only [mem_coe,mem_filter,mem_range]; omega
   · intro r hr; simp only [mem_filter] at hr
     rw [if_pos hr.2,show Qb^r=Qb^sh*Qb^(r - sh) by rw [←pow_add]; congr 1; omega]
     ring
 · intro r _ hb; by_contra h; simp [h] at hb
open Finset in
lemma QbV {p k d res:ℕ} {ts:List (ℕ × ℕ × ℕ × ℕ)}
  (hp:p≤ 23) (hd:d < 2^k)
  (hvalid:∀ t∈ ts,t.2.1+t.2.2.1≤ d∧ t.2.2.2 < Qb^(t.2.2.1+1) ∧
    ∀ r,(t.2.2.2 / Qb^r) % Qb < p)
  (hsum_lt:(ts.map fun t=>t.1).sum*p < Qb)
  (hchk:Q6 p k (Qbm ts) res=true) (u w:PowerSeries (ZMod p)) :
  QJ u w d ts=Qc u w d res:=by
 let f:ℕ→ ℕ:=fun r =>
  (ts.map fun t=>if t.2.1≤ r∧ r≤ t.2.1+t.2.2.1 then t.1*((t.2.2.2 / Qb^(r - t.2.1)) % Qb) else 0).sum
 have ha:∀ r < d+1,f r < Qb:=by
  intro r _
  have hc:f r≤ (ts.map fun t=>t.1).sum*p:=by
   clear hsum_lt hchk
   induction ts with
   | nil=>simp [f]
   | cons t l ih =>
     simp only [f,List.map_cons,List.sum_cons,add_mul]
     have ht:=hvalid t (List.mem_cons_self ..)
     have h1:(if t.2.1≤ r∧ r≤ t.2.1+t.2.2.1 then t.1*((t.2.2.2 / Qb^(r - t.2.1)) % Qb) else 0)≤ t.1*p:=by
      split_ifs
      · exact Nat.mul_le_mul_left _ (Nat.le_of_lt (ht.2.2 _))
      · exact Nat.zero_le _
     have h2:=ih (fun x hx=>hvalid x (List.mem_cons_of_mem _ hx))
     exact Nat.add_le_add h1 h2
  exact lt_of_le_of_lt hc hsum_lt
 have hb:Qbm ts=∑ r∈ range (d+1),f r*Qb^r:=by
  rw [Qjl]
  clear hsum_lt hchk ha
  induction ts with
  | nil=>simp [f]
  | cons t l ih =>
    simp only [List.map_cons,List.sum_cons,f,add_mul,sum_add_distrib]
    have ht:=hvalid t (List.mem_cons_self ..)
    rw [Qmu d t.1 t.2.1 t.2.2.1 t.2.2.2 ht.1 ht.2.1,
        ih (fun x hx=>hvalid x (List.mem_cons_of_mem _ hx))]
 have he:QJ u w d ts =
   ∑ r∈ range (d+1),(f r:PowerSeries (ZMod p))*u^(d - r)*w^r:=by
  clear hsum_lt hchk ha hb
  induction ts with
  | nil=>simp [QJ,f]
  | cons t l ih =>
    rw [QJ,List.map_cons,List.sum_cons,
        show (l.map fun (c,sh,di,v)=>(c:PowerSeries (ZMod p))*u^(d - di - sh)*w^sh*Qc u w di v).sum=QJ u w d l from rfl]
    simp only [f,List.map_cons,List.sum_cons,Nat.cast_add,add_mul,sum_add_distrib]
    have ht:=hvalid t (List.mem_cons_self ..)
    rw [Qn0 u w d t.1 t.2.1 t.2.2.1 t.2.2.2 ht.1 ht.2.1,
        ih (fun x hx=>hvalid x (List.mem_cons_of_mem _ hx))]
 have hf:=(QdP (d+1) f ha).2
 rw [he,←QgB hp hd hchk]
 refine sum_congr rfl fun r hr=>?_
 rw [hb,hf r (mem_range.mp hr)]
open Finset in
lemma Qn6 {p:ℕ} (u w:PowerSeries (ZMod p))
    (ka kb kc da db a0 a1 a2 a3 b0 b1 b2 b3 c:ℕ)
    (hp:p≤ 23:=by decide) (hN:da < 2^ka:=by decide) (hM:db < 2^kb:=by decide)
    (hI:da+db < 2^kc:=by decide) (hP:4*(db+1)*p*p < Qb:=by decide)
    (he:QG p ka a0=true:=by rfl) (hi:QG p ka a1=true:=by rfl)
    (hg:QG p ka a2=true:=by rfl) (hf:QG p ka a3=true:=by rfl)
    (hc:QG p kb b0=true:=by rfl) (hm:QG p kb b1=true:=by rfl)
    (hh:QG p kb b2=true:=by rfl) (hk:QG p kb b3=true:=by rfl)
    (hC:a0 < Qb^(da+1):=by decide) (hF:a1 < Qb^(da+1):=by decide)
    (hv:a2 < Qb^(da+1):=by decide) (hG:a3 < Qb^(da+1):=by decide)
    (ht:b0 < Qb^(db+1):=by decide) (hD:b1 < Qb^(db+1):=by decide)
    (hL:b2 < Qb^(db+1):=by decide) (hE:b3 < Qb^(db+1):=by decide)
    (hu:Q6 p kc (a0*b0+a1*b1+a2*b2+a3*b3) c=true:=by rfl) :
    Qc u w da a0*Qc u w db b0+Qc u w da a1*Qc u w db b1 +
    Qc u w da a2*Qc u w db b2+Qc u w da a3*Qc u w db b3 =
      Qc u w (da+db) c:=by
  have h1:∀ a b,QG p ka a=true→ QG p kb b=true →
      a < Qb^(da+1)→ b < Qb^(db+1) →
      Qc u w da a*Qc u w db b=Qc u w (da+db) (a*b) ∧
      a*b < Qb^(da+db+1) ∧
      ∀ r≤ da+db,((a*b / Qb^r) % Qb) < (db+1)*p*p:=by
    intro a b ha hb halt hl
    have hn:=Qbz (le_trans hp (by decide:23≤ Qb)) ka a ha
    have hw:=Qbz (le_trans hp (by decide:23≤ Qb)) kb b hb
    have hJ:∀ j,db < j→ (b / Qb^j) % Qb=0:=fun j hj=>by
      rw [Nat.div_eq_of_lt (lt_of_lt_of_le hl (Nat.pow_le_pow_right (by decide) hj))]; simp
    have hd:∀ r≤ da+db,(∑ x∈ Finset.HasAntidiagonal.antidiagonal r,
        ((a / Qb^x.1) % Qb)*((b / Qb^x.2) % Qb)) < (db+1)*p*p:=by
      intro r _
      calc ∑ x∈ Finset.HasAntidiagonal.antidiagonal r,((a / Qb^x.1) % Qb)*((b / Qb^x.2) % Qb)
          = ∑ x∈ (Finset.HasAntidiagonal.antidiagonal r).filter (fun x=>x.2≤ db),
              ((a / Qb^x.1) % Qb)*((b / Qb^x.2) % Qb):=by
            symm; refine sum_filter_of_ne fun x _ hK=>?_
            by_contra h; simp [hJ x.2 (by omega)] at hK
        _≤ ∑ _∈ (Finset.HasAntidiagonal.antidiagonal r).filter (fun x=>x.2≤ db),(p - 1)*(p - 1) :=
            sum_le_sum fun x _=>Nat.mul_le_mul (Nat.le_sub_one_of_lt (hn.2 x.1)) (Nat.le_sub_one_of_lt (hw.2 x.2))
        _≤ (db+1)*((p - 1)*(p - 1)):=by
            rw [Finset.sum_const,smul_eq_mul]; refine Nat.mul_le_mul_right _ ?_
            have hA:Function.Injective (fun x:{x // x∈ (Finset.HasAntidiagonal.antidiagonal r).filter (fun x=>x.2≤ db)}=>(⟨x.1.2,by have:=(mem_filter.mp x.2).2; omega⟩:Fin (db+1))):=by
              intro x y h; ext
              · have hx:=Finset.HasAntidiagonal.mem_antidiagonal.mp (mem_filter.mp x.2).1
                have hy:=Finset.HasAntidiagonal.mem_antidiagonal.mp (mem_filter.mp y.2).1
                have h2:=congrArg Fin.val h; dsimp only at h2; omega
              · exact congrArg Fin.val h
            simpa using Fintype.card_le_of_injective _ hA
        _ < (db+1)*p*p:=by
            by_cases hz:p=0
            · exfalso; subst hz; have:=hn.2 0; omega
            · rw [mul_assoc]; exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul'' (by omega) (by omega)) (Nat.succ_pos db)
    have hq:∀ r≤ da+db,(∑ x∈ Finset.HasAntidiagonal.antidiagonal r,
        ((a / Qb^x.1) % Qb)*((b / Qb^x.2) % Qb)) < Qb :=
      fun r hr=>lt_of_lt_of_le (hd r hr) (by nlinarith)
    have ho:=Qkq halt hl
    have hs:=QdP (da+db+1) _ (fun r hr=>hq r (by omega))
    refine ⟨Qjg halt hl hq u w,by rw [ho]; exact hs.1,fun r hr=>?_⟩
    rw [ho,hs.2 r (by omega)]; exact hd r hr
  have p0:=h1 a0 b0 he hc hC ht
  have p1:=h1 a1 b1 hi hm hF hD
  have p2:=h1 a2 b2 hg hh hv hL
  have p3:=h1 a3 b3 hf hk hG hE
  rw [p0.1,p1.1,p2.1,p3.1,←QgB hp hI hu]
  let g:ℕ→ ℕ:=fun r =>
    ((a0*b0 / Qb^r) % Qb)+((a1*b1 / Qb^r) % Qb) +
    ((a2*b2 / Qb^r) % Qb)+((a3*b3 / Qb^r) % Qb)
  have hB:∀ r < da+db+1,g r < Qb:=fun r hr=>by
    have h0:=p0.2.2 r (by omega); have hO:=p1.2.2 r (by omega)
    have h2:=p2.2.2 r (by omega); have h3:=p3.2.2 r (by omega)
    dsimp only [g]; linarith
  have hsum:a0*b0+a1*b1+a2*b2+a3*b3=∑ r∈ range (da+db+1),g r*Qb^r:=by
    conv_lhs =>
      rw [QcM (da+db+1) (a0*b0) p0.2.1,
          QcM (da+db+1) (a1*b1) p1.2.1,
          QcM (da+db+1) (a2*b2) p2.2.1,
          QcM (da+db+1) (a3*b3) p3.2.1]
    simp only [←sum_add_distrib,g,add_mul]
  have hH:=(QdP (da+db+1) g hB).2
  simp only [Qc,←sum_add_distrib]
  refine sum_congr rfl fun r hr=>?_
  rw [hsum,hH r (mem_range.mp hr)]; dsimp only [g]; push_cast; ring
lemma QiU (r:ℕ) (hr:r < 4) :
  ∀ (k v:ℕ),
    Q1 r k v < Qb^(2^k) ∧
    ∀ j < 2^k,((Q1 r k v) / Qb^j) % Qb=(v / Qb^(4*j+r)) % Qb:=by
 intro k
 induction k with
 | zero =>
   intro v; simp only [Q1,pow_zero,pow_one]
   have hf:(v / Qb^r) % Qb < Qb:=Nat.mod_lt _ (by decide)
   refine ⟨hf,fun j hj=>?_⟩
   have hh:j=0:=by omega
   subst hh; simp [Nat.mod_eq_of_lt hf]
 | succ k ih =>
   intro v; simp only [Q1]
   set big:=Qb^(4*2^k); set sm:=Qb^(2^k)
   have ha:0 < Qb:=by decide
   have hb:=ih (v % big); have hd:=ih (v / big)
   have hl:sm*sm=Qb^(2^(k+1)):=by simp only [sm,←pow_add,pow_succ]; ring_nf
   refine ⟨?_,fun j hj=>?_⟩
   · rw [←hl]; have:Q1 r k (v / big)+1≤ sm:=hd.1; nlinarith [hb.1]
   · by_cases he:j < 2^k
     · have hc:Qb^(j+1)∣ sm:=pow_dvd_pow Qb he
       rcases hc with ⟨t,ht⟩
       have h1:(Q1 r k (v % big)+sm*Q1 r k (v / big)) / Qb^j % Qb =
         (Q1 r k (v % big) / Qb^j) % Qb:=by
        rw [ht,show Qb^(j+1)*t*Q1 r k (v / big) =
            Qb^j*(Qb*(t*Q1 r k (v / big))) by rw [pow_succ]; ring,
            Nat.add_mul_div_left _ _ (pow_pos ha j),Nat.add_mul_mod_self_left]
       rw [h1,hb.2 j he]
       have hi:Qb^(4*j+r+1)∣ big:=pow_dvd_pow Qb (by omega)
       rcases hi with ⟨t2,hg⟩
       have hv:v=v % big+big*(v / big):=(Nat.mod_add_div v big).symm
       have hmul:big*(v / big)=Qb^(4*j+r)*(Qb*(t2*(v / big))):=by rw [hg,pow_succ]; ring
       conv_rhs=>rw [hv,hmul]
       rw [Nat.add_mul_div_left _ _ (pow_pos ha _),Nat.add_mul_mod_self_left]
     · have hk:Qb^j=sm*Qb^(j - 2^k):=by
        simp only [sm,←pow_add]; congr 1; omega
       rw [hk,←Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (pow_pos ha _),
           Nat.div_eq_of_lt hb.1,zero_add,hd.2 (j - 2^k) (by omega)]
       rw [Nat.div_div_eq_div_mul]
       congr 2; simp only [big,←pow_add]; congr 1; omega
lemma Qn9 (p d:ℕ) :
  ∀ (k i0 v:ℕ),Qcg p d k i0 v=true →
    ∀ i,i0≤ i→ i < i0+2^k→ i≤ d →
      (((v / Qb^i) % Qb)+((v / Qb^(d - i)) % Qb)) % p=0:=by
 intro k
 induction k with
 | zero =>
   intro i0 v h i hb hc ha
   have hi:i=i0:=by omega
   subst hi; simp only [Qcg,show ¬ d < i by omega,↓reduceIte,beq_iff_eq] at h; exact h
 | succ k ih =>
   intro i0 v h i hb hc ha
   simp only [Qcg,Bool.and_eq_true] at h
   by_cases hd:i < i0+2^k
   · exact ih i0 v h.1 i hb hd ha
   · exact ih (i0+2^k) v h.2 i (by omega) (by rw [pow_succ] at hc; omega) ha
lemma Qoi (p d:ℕ) :
  ∀ (k i0 v:ℕ),Qdg p d k i0 v=true →
    ∀ i,i0≤ i→ i < i0+2^k→ i≤ d →
      ((v / Qb^i) % Qb) % p=((v / Qb^(d - i)) % Qb) % p:=by
 intro k
 induction k with
 | zero =>
   intro i0 v h i hb hc ha
   have hi:i=i0:=by omega
   subst hi; simp only [Qdg,show ¬ d < i by omega,↓reduceIte,beq_iff_eq] at h; exact h
 | succ k ih =>
   intro i0 v h i hb hc ha
   simp only [Qdg,Bool.and_eq_true] at h
   by_cases hd:i < i0+2^k
   · exact ih i0 v h.1 i hb hd ha
   · exact ih (i0+2^k) v h.2 i (by omega) (by rw [pow_succ] at hc; omega) ha
open Finset in
lemma QiB (p d v:ℕ) :
  let φ:=Int.castRingHom (ZMod p)
  QV (Qc (QR.map φ) (Q0.map φ) d v) (Qc (Q0.map φ) (QR.map φ) d v):=by
 set φ:=Int.castRingHom (ZMod p)
 set U:=QR.map φ; set W:=Q0.map φ
 have ha:QV U W:=QnK.map φ
 simp only [Qc]
 induction range (d+1) using Finset.induction_on with
 | empty=>simpa using QV.zero
 | insert i s hi ih =>
   rw [sum_insert hi,sum_insert hi]
   refine QV.add ?_ ih
   have hC:=((ha.pow (d - i)).mul (ha.symm.pow i)).C_mul (((v / Qb^i) % Qb:ℕ):ZMod p)
   simpa only [map_natCast,mul_assoc] using hC
open Finset in
lemma Qj5 {p d k v:ℕ} (inv2:ZMod p) (h2:(2:ZMod p)*inv2=1)
  (hd:d < 2^k) (hanti:Qcg p d k 0 v=true) :
  QB 8 4 (Qc (QR.map (Int.castRingHom (ZMod p))) (Q0.map (Int.castRingHom (ZMod p))) d v):=by
 set φ:=Int.castRingHom (ZMod p); set U:=QR.map φ; set W:=Q0.map φ
 refine Qlk inv2 h2 (QiB p d v) ?_
 simp only [Qc]
 have hb:∑ i∈ range (d+1),(((v / Qb^i) % Qb:ℕ):PowerSeries (ZMod p))*W^(d - i)*U^i =
   ∑ i∈ range (d+1),(((v / Qb^(d - i)) % Qb:ℕ):PowerSeries (ZMod p))*U^(d - i)*W^i:=by
  refine sum_nbij (fun i=>d - i) ?_ ?_ ?_ ?_
  · intro i hi; simp only [mem_range] at hi ⊢; omega
  · intro i1 ha i2 hc h; dsimp only at h; simp only [mem_coe,mem_range] at ha hc; omega
  · intro j hj; simp only [mem_coe,mem_range] at hj
    exact ⟨d - j,mem_coe.mpr (mem_range.mpr (by omega)),by dsimp only; omega⟩
  · intro i hi; simp only [mem_range] at hi; rw [show d - (d - i)=i by omega]; ring
 rw [hb,←sum_add_distrib]
 refine sum_eq_zero fun i hi=>?_
 have he:=mem_range.mp hi
 have hz:(((v / Qb^i) % Qb:ℕ):PowerSeries (ZMod p)) +
   (((v / Qb^(d - i)) % Qb:ℕ):PowerSeries (ZMod p))=0:=by
  rw [←Nat.cast_add,←QbK p,
      Qn9 p d k 0 v hanti i (Nat.zero_le _) (by omega) (by omega)]; simp
 linear_combination (U^(d - i)*W^i)*hz
open Finset in
lemma Qna {p d k v:ℕ} (inv2:ZMod p) (h2:(2:ZMod p)*inv2=1)
  (hd:d < 2^k) (hsym:Qdg p d k 0 v=true) :
  QB 8 0 (Qc (QR.map (Int.castRingHom (ZMod p))) (Q0.map (Int.castRingHom (ZMod p))) d v):=by
 set φ:=Int.castRingHom (ZMod p); set U:=QR.map φ; set W:=Q0.map φ
 refine Qnt inv2 h2 (QiB p d v) ?_
 simp only [Qc]
 have hb:∑ i∈ range (d+1),(((v / Qb^i) % Qb:ℕ):PowerSeries (ZMod p))*W^(d - i)*U^i =
   ∑ i∈ range (d+1),(((v / Qb^(d - i)) % Qb:ℕ):PowerSeries (ZMod p))*U^(d - i)*W^i:=by
  refine sum_nbij (fun i=>d - i) ?_ ?_ ?_ ?_
  · intro i hi; simp only [mem_range] at hi ⊢; omega
  · intro i1 ha i2 hc h; dsimp only at h; simp only [mem_coe,mem_range] at ha hc; omega
  · intro j hj; simp only [mem_coe,mem_range] at hj
    exact ⟨d - j,mem_coe.mpr (mem_range.mpr (by omega)),by dsimp only; omega⟩
  · intro i hi; simp only [mem_range] at hi; rw [show d - (d - i)=i by omega]; ring
 rw [hb]
 refine sum_congr rfl fun i hi=>?_
 have he:=mem_range.mp hi
 have heq:(((v / Qb^i) % Qb:ℕ):PowerSeries (ZMod p)) =
   (((v / Qb^(d - i)) % Qb:ℕ):PowerSeries (ZMod p)):=by
  rw [←QbK p ((v / Qb^i) % Qb),←QbK p ((v / Qb^(d - i)) % Qb),
      Qoi p d k 0 v hsym i (Nat.zero_le _) (by omega) (by omega)]
 rw [heq]
open PowerSeries Finset in
lemma Qkl {p d k r0 r ab:ℕ} (hr0:r0 < 4) (hr:r < 4) (hle:r≤ r0)
  (hd:d < 2^k) (n:ℕ) (hn:n % 4=r) :
  coeff n (Qc (Qy.map (Int.castRingHom (ZMod p))) (Qp.map (Int.castRingHom (ZMod p))) (4*d+r0) ab) =
   coeff n ((Qy.map (Int.castRingHom (ZMod p)))^(r0 - r) *
    (Qp.map (Int.castRingHom (ZMod p)))^r *
    Qc (QR.map (Int.castRingHom (ZMod p))) (QR.map (Int.castRingHom (ZMod p)) - Q0.map (Int.castRingHom (ZMod p))) d (Q1 r k ab)):=by
 set φ:=Int.castRingHom (ZMod p)
 set A:=Qy.map φ; set B:=Qp.map φ; set U:=QR.map φ; set V:=U - Q0.map φ
 have hg:A^4=U:=by simp [A,U,QR]
 have hh:B^4=V:=by
  have:=congrArg (PowerSeries.map φ) Qi1; simpa [B,U,V] using this
 have hf:QB 4 0 A:=QfS.map φ
 have hi:QB 4 1 B:=(QcB.of_dvd (by decide)).map φ
 have hb:∀ m,m % 4≠ r →
   coeff n ((((ab / Qb^m) % Qb:ℕ):PowerSeries (ZMod p)) *
    A^(4*d+r0 - m)*B^m)=0:=by
  intro m hm
  have hs:QB 4 (m % 4)
    ((((ab / Qb^m) % Qb:ℕ):PowerSeries (ZMod p))*A^(4*d+r0 - m)*B^m):=by
   rw [mul_assoc]
   exact ((((hf.pow _).mul (hi.pow m)).of_mod (by simp)).nat_mul _)
  exact hs n (by omega)
 rw [Qc,map_sum,←sum_filter_of_ne (p:=fun m=>m % 4=r)]
 · rw [Qc,mul_sum,map_sum]
   refine sum_nbij (fun m=>m / 4) ?_ ?_ ?_ ?_
   · intro m hm; simp only [mem_filter,mem_range] at hm ⊢; omega
   · intro m1 he m2 hc h; dsimp only at h; simp only [mem_coe,mem_filter] at he hc; omega
   · intro j hj; simp only [mem_coe,mem_range] at hj
     refine ⟨4*j+r,?_,by dsimp only; omega⟩
     simp only [mem_coe,mem_filter,mem_range]; omega
   · intro m hm; simp only [mem_filter,mem_range] at hm
     have hj:m / 4 < 2^k:=by omega
     rw [(QiU r hr k ab).2 (m / 4) hj,show 4*(m / 4)+r=m by omega]
     congr 1
     rw [show A^(4*d+r0 - m)=A^(r0 - r)*(A^4)^(d - m / 4) by rw [←pow_mul,←pow_add]; congr 1; omega,
         show B^m=B^r*(B^4)^(m / 4) by rw [←pow_mul,←pow_add]; congr 1; omega,hg,hh]
     ring
 · intro m _ ha; by_contra h; exact ha (hb m h)
lemma Qgp {p d k ab p3:ℕ} (inv2:ZMod p) (h2:(2:ZMod p)*inv2=1)
  (hd:d < 2^k) (hanti:Qcg p d k 0 p3=true)
  (heq:Qc (QR.map (Int.castRingHom (ZMod p))) (QR.map (Int.castRingHom (ZMod p)) - Q0.map (Int.castRingHom (ZMod p))) d (Q1 3 k ab) =
    Qc (QR.map (Int.castRingHom (ZMod p))) (Q0.map (Int.castRingHom (ZMod p))) d p3) :
  ∀ n:ℕ,n % 8=3 →
    PowerSeries.coeff n (Qc (Qy.map (Int.castRingHom (ZMod p))) (Qp.map (Int.castRingHom (ZMod p))) (4*d+3) ab)=0:=by
 intro n hn
 have h1:=Qkl (p:=p) (d:=d) (k:=k) (r0:=3) (r:=3) (ab:=ab)
  (by decide) (by decide) le_rfl hd n (by omega)
 simp only [Nat.sub_self,pow_zero,one_mul] at h1
 rw [h1,heq]
 have hs:QB 8 7 ((Qp.map (Int.castRingHom (ZMod p)))^3 *
   Qc (QR.map (Int.castRingHom (ZMod p))) (Q0.map (Int.castRingHom (ZMod p))) d p3) :=
  (((QcB.map _).pow 3).mul (Qj5 inv2 h2 hd hanti)).of_mod rfl
 exact hs n (by omega)
lemma Qfw {R:Type*} [CommRing R] (f g:PowerSeries R) :
  Qj (f+g)=Qj f+Qj g:=by ext n; simp [Qj,mul_add]
open PowerSeries in
lemma QjT {R:Type*} [CommRing R] (c:R) (f:PowerSeries R) :
  Qj (C c*f)=C c*Qj f:=by
 ext n; simp only [Qb5,coeff_C_mul]; ring
lemma Qil {R:Type*} [CommRing R]:Qj (0:PowerSeries R)=0:=by
 ext n; simp [Qj]
lemma QdM {R:Type*} [CommRing R]:Qj (1:PowerSeries R)=0:=by
 ext n; simp only [Qb5,PowerSeries.coeff_one,map_zero]; split_ifs with h <;> simp [h]
open Finset in
lemma Qc6 {R:Type*} [CommRing R] (f g:PowerSeries R) :
  Qj (f*g)=Qj f*g+f*Qj g:=by
 ext n
 simp only [Qb5,map_add,PowerSeries.coeff_mul,mul_sum,←sum_add_distrib]
 refine sum_congr rfl fun p hp=>?_
 rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp; rw [←hp,Nat.cast_add]; ring
lemma QdY {R:Type*} [CommRing R] {f L:PowerSeries R}
  (hf:Qj f=L*f) (k:ℕ):Qj (f^k)=(k:PowerSeries R)*L*f^k:=by
 induction k with
 | zero=>simp [QdM]
 | succ k ih=>rw [pow_succ,Qc6,ih,hf,Nat.cast_add,Nat.cast_one]; ring
lemma QkA {R S:Type*} [CommRing R] [CommRing S] (φ:R →+* S) (f:PowerSeries R) :
  (Qj f).map φ=Qj (f.map φ):=by ext n; simp [Qj]
open PowerSeries in
lemma Qff {R:Type*} [CommRing R] (f:PowerSeries R) (k n:ℕ) :
  coeff n (Qj^[k] f)=(n:R)^k*coeff n f:=by
 induction k generalizing f with
 | zero=>simp
 | succ k ih=>rw [Function.iterate_succ_apply,ih,Qb5,pow_succ']; ring
lemma Qmx {R:Type*} [CommRing R] {y yi L:PowerSeries R}
  (hyi:yi*y=1) (hy:Qj y=L*y):Qj yi = -L*yi:=by
 have h0:Qj (yi*y)=0:=by rw [hyi,QdM]
 rw [Qc6,hy] at h0
 have h1:=congrArg (fun z=>z*yi) h0
 simp only [zero_mul,add_mul] at h1
 have ha:y*yi=1:=by rw [mul_comm,hyi]
 have h2:Qj yi*(y*yi)+L*(yi*y)*yi=0:=by linear_combination h1
 rw [ha,hyi,mul_one,mul_one] at h2; linear_combination h2
open PowerSeries in
lemma Qkd (p:ℕ) :
  ∃ yi:PowerSeries (ZMod p),yi*Qd.map (Int.castRingHom (ZMod p))=1:=by
 set Y:=Qd.map (Int.castRingHom (ZMod p))
 have ha:constantCoeff Y=1:=by
  rw [←coeff_zero_eq_constantCoeff,coeff_map,Qd,
      coeff_zero_eq_constantCoeff,map_pow,←coeff_zero_eq_constantCoeff]
  have hb:coeff 0 Qf=1:=by simp [Qf]
  rw [hb]; simp
 have hu:IsUnit Y:=isUnit_iff_constantCoeff.mpr (by rw [ha]; exact isUnit_one)
 exact ⟨((hu.unit⁻¹:(PowerSeries (ZMod p))ˣ):PowerSeries (ZMod p)),Units.inv_mul hu.unit⟩
abbrev Qw:=List (ℕ × ℕ)
abbrev QC:=List Qw
def Qc2 (p j1 c1:ℕ):Qw→ Qw
 | []=>if c1 % p == 0 then [] else [(j1,c1 % p)]
 | (j2,c2) :: t2 =>
   if j2 < j1 then (j2,c2) :: Qc2 p j1 c1 t2
   else if j1 < j2 then (if c1 % p == 0 then (j2,c2) :: t2 else (j1,c1 % p) :: (j2,c2) :: t2)
   else let s:=(c1+c2) % p; if s == 0 then t2 else (j1,s) :: t2
def QP (p:ℕ):Qw→ Qw→ Qw
 | [],b=>b
 | (j1,c1) :: t1,b=>QP p t1 (Qc2 p j1 c1 b)
def QbJ (p c dj:ℕ):Qw→ Qw
 | []=>[]
 | (j,v) :: t=>let nv:=(v*c) % p; if nv == 0 then QbJ p c dj t else (j+dj,nv) :: QbJ p c dj t
noncomputable def Qi {p:ℕ} (y:PowerSeries (ZMod p)):Qw→ PowerSeries (ZMod p)
 | []=>0
 | (j,c) :: t=>(c:PowerSeries (ZMod p))*y^j+Qi y t
lemma Qjp {p:ℕ} (y:PowerSeries (ZMod p)) (j1 c1:ℕ) :
  ∀ b:Qw,Qi y (Qc2 p j1 c1 b)=(c1:PowerSeries (ZMod p))*y^j1+Qi y b
 | []=>by
   unfold Qc2; split_ifs with hz
   · have:(c1:PowerSeries (ZMod p))=0:=by rw [←QbK p,beq_iff_eq.mp hz]; simp
     simp [Qi,this]
   · simp [Qi,QbK]
 | (j2,c2) :: t2=>by
   unfold Qc2; dsimp only; split_ifs with h1 h2 hc hs
   · simp only [Qi,Qjp y j1 c1 t2]; ring
   · have:(c1:PowerSeries (ZMod p))=0:=by rw [←QbK p,beq_iff_eq.mp hc]; simp
     simp [Qi,this]
   · simp only [Qi,QbK]
   · have hj:j1=j2:=by omega
     subst hj
     have hz:(c1:PowerSeries (ZMod p))+(c2:PowerSeries (ZMod p))=0:=by
      rw [←Nat.cast_add,←QbK p,beq_iff_eq.mp hs]; simp
     simp only [Qi]; linear_combination -(y^j1)*hz
   · have hj:j1=j2:=by omega
     subst hj; simp only [Qi,QbK,Nat.cast_add]; ring
lemma QjV {p:ℕ} (y:PowerSeries (ZMod p)) :
  ∀ a b:Qw,Qi y (QP p a b)=Qi y a+Qi y b
 | [],b=>by simp [QP,Qi]
 | (j1,c1) :: t1,b=>by simp only [QP,Qi,QjV y t1,Qjp]; ring
lemma QeL {p:ℕ} (y:PowerSeries (ZMod p)) (c dj:ℕ) :
  ∀ a:Qw,Qi y (QbJ p c dj a)=(c:PowerSeries (ZMod p))*y^dj*Qi y a
 | []=>by simp [QbJ,Qi]
 | (j,v) :: t=>by
   unfold QbJ; dsimp only; split_ifs with hz
   · have hvz:(v:PowerSeries (ZMod p))*(c:PowerSeries (ZMod p))=0:=by
      rw [←Nat.cast_mul,←QbK p,beq_iff_eq.mp hz]; simp
     simp only [Qi,QeL y c dj t]; linear_combination -(y^j*y^dj)*hvz
   · simp only [Qi,QeL y c dj t,QbK,Nat.cast_mul,pow_add]; ring
noncomputable def Qq {p:ℕ} (x y:PowerSeries (ZMod p)):QC→ PowerSeries (ZMod p)
 | []=>0
 | q :: qs=>Qi y q+x*Qq x y qs
def Q5 (p:ℕ):QC→ QC→ QC
 | [],b=>b | a,[]=>a | q1 :: t1,q2 :: t2=>QP p q1 q2 :: Q5 p t1 t2
lemma Qc9 {p:ℕ} (x y:PowerSeries (ZMod p)) :
  ∀ a b:QC,Qq x y (Q5 p a b)=Qq x y a+Qq x y b
 | [],b=>by simp [Q5,Qq]
 | q1 :: t1,[]=>by simp [Q5,Qq]
 | q1 :: t1,q2 :: t2=>by simp only [Q5,Qq,QjV,Qc9 x y t1 t2]; ring
def Qdj (p di dj c:ℕ) (P:QC):QC :=
 if c % p == 0 then [] else List.replicate di [] ++ P.map (QbJ p c dj)
lemma Qlp {p:ℕ} (x y:PowerSeries (ZMod p)) (di dj c:ℕ) (P:QC) :
  Qq x y (Qdj p di dj c P)=(c:PowerSeries (ZMod p))*x^di*y^dj*Qq x y P:=by
 unfold Qdj; split_ifs with hz
 · have:(c:PowerSeries (ZMod p))=0:=by rw [←QbK p,beq_iff_eq.mp hz]; simp
   simp [Qq,this]
 · have ha:∀ n (Q:QC),Qq x y (List.replicate n [] ++ Q)=x^n*Qq x y Q:=by
    intro n; induction n with
    | zero=>intro Q; simp
    | succ n ih=>intro Q; simp only [List.replicate_succ,List.cons_append,Qq,Qi,zero_add,ih,pow_succ']; ring
   rw [ha]
   suffices h:Qq x y (P.map (QbJ p c dj))=(c:PowerSeries (ZMod p))*y^dj*Qq x y P by rw [h]; ring
   induction P with
   | nil=>simp [Qq]
   | cons q qs ih=>simp only [List.map_cons,Qq,QeL,ih]; ring
noncomputable def Qbs {p:ℕ} (x y:PowerSeries (ZMod p)):List (ℕ × ℕ × ℕ)→ PowerSeries (ZMod p)
 | []=>0
 | (di,dj,c) :: ms=>(c:PowerSeries (ZMod p))*x^di*y^dj+Qbs x y ms
def Qco (p:ℕ) (ms:List (ℕ × ℕ × ℕ)) (P:QC):QC :=
 ms.foldl (fun acc (di,dj,c)=>Q5 p acc (Qdj p di dj c P)) []
lemma QgC {p:ℕ} (x y:PowerSeries (ZMod p)) (ms:List (ℕ × ℕ × ℕ)) (P:QC) :
  Qq x y (Qco p ms P)=Qbs x y ms*Qq x y P:=by
 have ha:∀ (l:List (ℕ × ℕ × ℕ)) (acc:QC),
   Qq x y (l.foldl (fun a (di,dj,c)=>Q5 p a (Qdj p di dj c P)) acc) =
    Qq x y acc+Qbs x y l*Qq x y P:=by
  intro l; induction l with
  | nil=>intro acc; simp [Qbs]
  | cons m l ih=>rcases m with ⟨di,dj,c⟩; intro acc; simp only [List.foldl_cons,Qbs]; rw [ih,Qc9,Qlp]; ring
 simp [Qco,ha,Qq]
def QdU (p dE:ℕ) (repl:List (ℕ × ℕ × ℕ)) (P:QC):QC :=
 let P1:=([]:Qw) :: P
 match P1.drop dE with | []=>P1 | q :: _=>Q5 p (P1.take dE) (Qco p repl [q])
def Qca (p dE:ℕ) (repl:List (ℕ × ℕ × ℕ)) (P:QC):QC :=
 P.foldr (fun q acc=>Q5 p [q] (QdU p dE repl acc)) []
lemma Qhn {p dE:ℕ} (hdE:1≤ dE) {x y:PowerSeries (ZMod p)}
  {repl:List (ℕ × ℕ × ℕ)} (hE:x^dE=Qbs x y repl)
  (hrepl:∀ m∈ repl,m.1 < dE) (P:QC) :
  (Qca p dE repl P).length≤ dE∧ Qq x y (Qca p dE repl P)=Qq x y P:=by
 have hc:∀ d (Q:QC),Qq x y Q=Qq x y (Q.take d)+x^d*Qq x y (Q.drop d):=by
  intro d; induction d with
  | zero=>intro Q; simp [Qq]
  | succ d ih=>intro Q; cases Q with | nil=>simp [Qq] | cons q qs=>simp only [List.take_succ_cons,List.drop_succ_cons,Qq]; rw [ih qs,pow_succ']; ring
 have hf:∀ d (a b:QC),a.length≤ d→ b.length≤ d→ (Q5 p a b).length≤ d:=by
  intro d; induction d with
  | zero=>intro a b ha hb; cases a <;> cases b <;> simp_all [Q5]
  | succ d ih=>intro a b ha hb; cases a with | nil=>exact hb | cons _ as=>cases b with | nil=>exact ha | cons _ bs=>exact Nat.succ_le_succ (ih as bs (by simpa using ha) (by simpa using hb))
 have hi:∀ (q:Qw),(Qco p repl [q]).length≤ dE:=by
  intro q; unfold Qco
  have hh:∀ (l:List (ℕ × ℕ × ℕ)) (acc:QC),(∀ m∈ l,m.1 < dE)→ acc.length≤ dE →
    (l.foldl (fun a (di,dj,c)=>Q5 p a (Qdj p di dj c [q])) acc).length≤ dE:=by
   intro l; induction l with
   | nil=>intro acc _ h; exact h
   | cons m l ih =>
     rcases m with ⟨di,dj,c⟩; intro acc hm ha; simp only [List.foldl_cons]
     refine ih _ (fun z hz=>hm z (List.mem_cons_of_mem _ hz)) (hf dE acc _ ha ?_)
     unfold Qdj; split_ifs
     · simp
     · have:=hm (di,dj,c) (List.mem_cons_self ..); simp [List.length_append,List.length_replicate]; omega
  exact hh repl [] hrepl (by simp)
 induction P with
 | nil=>simp [Qca,Qq]
 | cons q qs ih =>
   set acc:=Qca p dE repl qs
   have hmul:(QdU p dE repl acc).length≤ dE∧ Qq x y (QdU p dE repl acc)=x*Qq x y acc:=by
    unfold QdU; dsimp only; set P1:=([]:Qw) :: acc
    have hg:Qq x y P1=x*Qq x y acc:=by simp [P1,Qq,Qi]
    have he:=hc dE P1; rw [hg] at he
    cases hd:P1.drop dE with
    | nil =>
      have hl:(P1.drop dE).length=P1.length - dE:=List.length_drop
      rw [hd] at hl; simp [P1] at hl; exact ⟨by simp [P1]; omega,hg⟩
    | cons r rest =>
      have hj:rest=[]:=by
       have hl:(P1.drop dE).length=P1.length - dE:=List.length_drop
       rw [hd] at hl; cases rest with | nil=>rfl | cons _ _=>simp [P1] at hl; have:=ih.1; omega
      subst hj
      refine ⟨hf dE _ _ (by simp) (hi r),?_⟩
      rw [Qc9,QgC,←hE]; rw [hd] at he; simpa [Qq] using he.symm
   change (Q5 p [q] (QdU p dE repl acc)).length≤ dE ∧
    Qq x y (Q5 p [q] (QdU p dE repl acc))=Qq x y (q :: qs)
   exact ⟨hf dE [q] _ (by simpa using hdE) hmul.1,by rw [Qc9,hmul.2,ih.2]; simp [Qq]⟩
def QcC (p c_shift:ℕ):Qw→ Qw
 | []=>[]
 | (j,v) :: t=>let nv:=(v*(4*j+c_shift)) % p; if nv == 0 then QcC p c_shift t else (j,nv) :: QcC p c_shift t
def QeA (p:ℕ) (i:ℕ):QC→ QC
 | []=>[]
 | q :: qs=>QbJ p ((3+4*i) % p) 0 q :: QeA p (i+1) qs
def QS (p dE s:ℕ) (repl L3 L4:List (ℕ × ℕ × ℕ)) (P:QC):QC :=
 let c_shift:=(p - (4*s) % p) % p
 Qca p dE repl (Q5 p (Qco p L3 (QeA p 0 P)) (Qco p L4 (P.map (QcC p c_shift))))
open PowerSeries in
lemma QjH {p dE s:ℕ} (hp:0 < p) (hdE:1≤ dE)
  {t3 t4 x y yi:PowerSeries (ZMod p)} {repl L3 L4:List (ℕ × ℕ × ℕ)}
  (hx:x=t3^4) (hy:y=t4^4) (hyi:yi*y=1)
  (hT3:Qj t3=Qbs x y L3*t3)
  (hT4:Qj t4=Qbs x y L4*t4)
  (hE:x^dE=Qbs x y repl)
  (hrepl:∀ m∈ repl,m.1 < dE) (P:QC) :
  Qj (t3^3*yi^s*Qq x y P) =
   t3^3*yi^s*Qq x y (QS p dE s repl L3 L4 P):=by
 set L3v:=Qbs x y L3; set L4v:=Qbs x y L4
 have hb:Qj x=4*L3v*x:=by rw [hx,QdY hT3 4]; norm_num
 have ha:Qj y=4*L4v*y:=by rw [hy,QdY hT4 4]; norm_num
 have hc:Qj yi = -(4*L4v)*yi:=Qmx hyi ha
 have hj:Qj (t3^3)=3*L3v*t3^3:=by rw [QdY hT3 3]; norm_num
 have he:Qj (yi^s) = -(4*(s:PowerSeries (ZMod p)))*L4v*yi^s:=by
  rw [QdY hc s]; ring
 have hm:(((p - (4*s) % p) % p:ℕ):PowerSeries (ZMod p)) = -(4*(s:PowerSeries (ZMod p))):=by
  rw [QbK,←map_natCast C]
  rw [Nat.cast_sub (Nat.le_of_lt (Nat.mod_lt _ hp)),ZMod.natCast_self,zero_sub,ZMod.natCast_mod,
      map_neg,Nat.cast_mul,map_mul,map_natCast]; norm_num
 have hY:∀ (i:ℕ) (q:Qw),
   Qj (t3^3*yi^s*x^i*Qi y q) =
    t3^3*yi^s*x^i *
     (L3v*Qi y (QbJ p ((3+4*i) % p) 0 q) +
      L4v*Qi y (QcC p ((p - (4*s) % p) % p) q)):=by
  intro i q
  have hi:Qj (x^i)=(4*(i:PowerSeries (ZMod p)))*L3v*x^i:=by
   rw [QdY hb i]; ring
  induction q with
  | nil=>simp [Qi,QbJ,QcC,Qil,mul_zero]
  | cons p0 t ih =>
    rcases p0 with ⟨j,v⟩
    have hk:Qj (y^j)=(4*(j:PowerSeries (ZMod p)))*L4v*y^j:=by
     rw [QdY ha j]; ring
    have hg:Qj ((v:PowerSeries (ZMod p))*y^j)=(v:PowerSeries (ZMod p))*Qj (y^j):=by
     rw [←map_natCast C,QjT]
    have hd:Qj (t3^3*yi^s*x^i*((v:PowerSeries (ZMod p))*y^j)) =
      t3^3*yi^s*x^i *
       (L3v*(((3+4*i:ℕ):PowerSeries (ZMod p))*(v:PowerSeries (ZMod p))*y^j) +
        L4v*(((4*j+(p - (4*s) % p) % p:ℕ):PowerSeries (ZMod p))*(v:PowerSeries (ZMod p))*y^j)):=by
     rw [Qc6,Qc6,Qc6,hj,he,hi,hg,hk]
     simp only [Nat.cast_add,Nat.cast_mul,hm]; norm_num; ring
    have hh:Qi y (QbJ p ((3+4*i) % p) 0 ((j,v) :: t)) =
      ((3+4*i:ℕ):PowerSeries (ZMod p))*(v:PowerSeries (ZMod p))*y^j +
      Qi y (QbJ p ((3+4*i) % p) 0 t):=by
     rw [QeL,QeL,Qi,QbK,pow_zero,mul_one]; ring
    have hn:Qi y (QcC p ((p - (4*s) % p) % p) ((j,v) :: t)) =
      ((4*j+(p - (4*s) % p) % p:ℕ):PowerSeries (ZMod p))*(v:PowerSeries (ZMod p))*y^j +
      Qi y (QcC p ((p - (4*s) % p) % p) t):=by
     conv_lhs=>unfold QcC
     dsimp only; split_ifs with hz
     · have hf:(v:PowerSeries (ZMod p))*((4*j+(p - (4*s) % p) % p:ℕ):PowerSeries (ZMod p))=0:=by
        rw [←Nat.cast_mul,←QbK p,beq_iff_eq.mp hz]; simp
       linear_combination -(y^j)*hf
     · simp only [Qi,QbK,Nat.cast_mul]; ring
    simp only [Qi]
    rw [show t3^3*yi^s*x^i*((v:PowerSeries (ZMod p))*y^j+Qi y t) =
        t3^3*yi^s*x^i*((v:PowerSeries (ZMod p))*y^j)+t3^3*yi^s*x^i*Qi y t by ring,
        Qfw,hd,ih,hh,hn]; ring
 have hl:∀ (i:ℕ) (Q:QC),
   Qj (t3^3*yi^s*x^i*Qq x y Q) =
    t3^3*yi^s*x^i *
     (L3v*Qq x y (QeA p i Q)+L4v*Qq x y (Q.map (QcC p ((p - (4*s) % p) % p)))):=by
  intro i Q; induction Q generalizing i with
  | nil=>simp [Qq,QeA,Qil,mul_zero]
  | cons q qs ih =>
    simp only [Qq,QeA,List.map_cons]
    rw [show t3^3*yi^s*x^i*(Qi y q+x*Qq x y qs) =
        t3^3*yi^s*x^i*Qi y q+t3^3*yi^s*x^(i+1)*Qq x y qs by rw [pow_succ]; ring,
        Qfw,hY i q,ih (i+1),pow_succ]; ring
 have h0:=hl 0 P; simp only [pow_zero,mul_one] at h0
 rw [h0,QS,(Qhn hdE hE hrepl _).2,Qc9,QgC,QgC]
def Qfb (s:ℕ) (P:QC):Bool:=P.all fun q=>q.all fun p0=>decide (s≤ p0.1)
def Qbo (s:ℕ) (P:QC):QC:=P.map fun q=>q.map fun (j,c)=>(j - s,c)
lemma Qj6 {p:ℕ} (x y:PowerSeries (ZMod p)) (s:ℕ) :
  ∀ P:QC,Qfb s P=true→ Qq x y P=y^s*Qq x y (Qbo s P):=by
 have hy:∀ q:Qw,(q.all fun p0=>decide (s≤ p0.1))=true →
   Qi y q=y^s*Qi y (q.map fun (j,c)=>(j - s,c)):=by
  intro q; induction q with
  | nil=>intro _; simp [Qi]
  | cons p0 t ih =>
    rcases p0 with ⟨j,c⟩; intro h
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    simp only [List.map_cons,Qi,ih h.2]
    rw [show y^j=y^s*y^(j - s) by rw [←pow_add]; congr 1; omega]
    ring
 intro P; induction P with
 | nil=>intro _; simp [Qbo,Qq]
 | cons q qs ih =>
   intro h; simp only [Qfb,List.all_cons,Bool.and_eq_true] at h
   rw [Qbo,List.map_cons,Qq,Qq,
       show qs.map (fun q=>q.map fun (j,c)=>(j - s,c))=Qbo s qs from rfl,
       hy q h.1,ih h.2]
   ring
def QbY (dE targetDeg:ℕ) (eTab:List ℕ) (P:QC):List (ℕ × ℕ × ℕ × ℕ) :=
 let rec go (i:ℕ):QC→ List (ℕ × ℕ × ℕ × ℕ)
  | []=>[]
  | q :: qs =>
    (q.map fun (j,c)=>let k:=(targetDeg - (i+j)) / dE; (c,j,dE*k,eTab.getD k 0)) ++ go (i+1) qs
 go 0 P
def Qet (dE targetDeg nTab:ℕ):ℕ→ QC→ Bool
 | _,[]=>true
 | i,q :: qs =>
   (q.all fun p0=>decide (i+p0.1≤ targetDeg∧ (targetDeg - (i+p0.1)) % dE=0 ∧
     (targetDeg - (i+p0.1)) / dE < nTab)) && Qet dE targetDeg nTab (i+1) qs
lemma Qiz {p dE targetDeg:ℕ} {x y:PowerSeries (ZMod p)}
  {eTab:List ℕ} (heTab:∀ k < eTab.length,Qc x y (dE*k) (eTab.getD k 0)=1) :
  ∀ (i:ℕ) (P:QC),
    Qet dE targetDeg eTab.length i P=true →
    QJ x y targetDeg (QbY.go dE targetDeg eTab i P)=x^i*Qq x y P:=by
 intro i P; induction P generalizing i with
 | nil=>intro _; simp [QbY.go,QJ,Qq]
 | cons q qs ih =>
   intro ha
   simp only [Qet,Bool.and_eq_true] at ha
   rw [QbY.go,QJ,List.map_append,List.sum_append,Qq]
   have hd:(List.map (fun (c,sh,di,v)=>(c:PowerSeries (ZMod p))*x^(targetDeg - di - sh)*y^sh*Qc x y di v)
     (QbY.go dE targetDeg eTab (i+1) qs)).sum=QJ x y targetDeg (QbY.go dE targetDeg eTab (i+1) qs):=rfl
   rw [hd,ih (i+1) ha.2]
   suffices hq:((q.map fun (j,c)=>let k:=(targetDeg - (i+j)) / dE; (c,j,dE*k,eTab.getD k 0)).map
     fun (c,sh,di,v)=>(c:PowerSeries (ZMod p))*x^(targetDeg - di - sh)*y^sh*Qc x y di v).sum =
     x^i*Qi y q by rw [hq,pow_succ]; ring
   have hb:=ha.1; clear ha
   induction q with
   | nil=>simp [Qi]
   | cons p0 t iht =>
     rcases p0 with ⟨j,c⟩
     simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hb
     simp only [List.map_cons,List.sum_cons,Qi]
     rw [iht hb.2,heTab _ hb.1.2.2,mul_one]
     have hc:targetDeg - dE*((targetDeg - (i+j)) / dE) - j=i:=by
      have:=Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hb.1.2.1); omega
     rw [hc]; ring
lemma QjC (p:ℕ) [Fact p.Prime] (n:ℕ)
  (hj:jacobiSym (n:ℤ) p=1) :
  (n:ZMod p)^(p / 2)=1∧ (n:ZMod p)^(2*(p / 2))=1:=by
 have hb:legendreSym p (n:ℤ)=1:=by rw [jacobiSym.legendreSym.to_jacobiSym p (n:ℤ)]; exact hj
 have ha:(n:ZMod p)^(p / 2)=1:=by
  have h1:=legendreSym.eq_pow p (n:ℤ); rw [hb] at h1; simpa using h1.symm
 exact ⟨ha,by rw [mul_comm,pow_mul,ha,one_pow]⟩
def QgJ:ℕ:=0x10007000400010001000400070001
def QhV:ℕ:=0x1000300100006000b000e000e000b0006001000030001
def QfY:ℕ:=0x600010000000300090001000e000e0001000900030000000100060000
def QgQ:ℕ:=0x3000e0000
def Qgj:ℕ:=0x100080005000a0001000a000500080001
def Qhw:ℕ:=0x1000c0014000d000c000a0004000a000c000d0014000c0001
def Qho:ℕ:=0x10010000500080003001500040009000d00090004001500030008000500100001
def Qha:ℕ:=0x1000f0005000d0001000d0005000f0001
def QgF:ℕ:=0x1000b0014000a000c000d0004000d000c000a0014000b0001
def QhP:ℕ:=0x100070005000f000300020004000e000d000e000400020003000f000500070001
def QgZ:ℕ:=0x100030006000a000f00150005000d00160009001400090016000d00050015000f000a000600030001
def QgA:ℕ:=0x1000c0010000b0007000700030000000c0010000e0010000c0000000300070007000b0010000c0001
def QhL:ℕ:=0x10004001500120004000b000c0003000f000a0009000a000f0003000c000b00040012001500040001
def QhA:ℕ:=0x10013001500050004000c000c0014000f000d0009000d000f0014000c000c00040005001500130001
def Qg0:ℕ:=0x1000b0010000c0007001000030000000c0007000e0007000c0000000300100007000c0010000b0001
def Qgy:ℕ:=0x80011000000110009001600070007001400100014000700070016000900110000001100080000
def QfF:ℕ:=0x8000200110011000300080006000e0004000d000d0004000e00060008000300110011000200080000
def Qgz:ℕ:=0x11000a000a00110000
def Qgu:QC:=[[],[(0,3),(3,6),(6,3)],[(2,2)]]
def QhN:QC:=[[(2,4),(5,4),(8,3),(11,3)],[(1,1),(4,5),(7,6),(10,2)],[(0,5),(3,5),(6,2),(9,2)]]
def Qev:QC:=[[(0,1),(3,1),(6,4),(9,4),(12,4),(15,4)],[(2,1),(5,6),(8,1),(11,3),(14,4)],[(1,3),(4,2),(7,5),(10,1),(13,5)]]
def Qgi:QC:=[[],[(0,4),(3,1),(18,4)],[(2,5)]]
def QgR:QC:=[[(2,3),(5,3)],[(1,6),(4,2),(7,4)],[(0,2),(3,2),(6,6)]]
def Qfk:QC:=[[(0,6),(3,6),(6,5),(9,5)],[(2,6),(5,1),(8,4),(11,1)],[(1,4),(4,5),(7,1),(10,5)]]
def Qdk:ℕ:=0x6000500050006
def QkE:ℕ:=0x1000400010003000100040001
def QlE:ℕ:=0x6000100030000000100010000000300010006
def Qe8:ℕ:=0x100010000000000000000000000010001
def Qhf:ℕ:=0x1000500030003000500010000000100050003000300050001
def QkR:ℕ:=0x10002000100000000000000000002000400020000000000000000000100020001
def QlP:ℕ:=0x100060001000600010006000100020005000200050002000500020001000600010006000100060001
def Qg9:ℕ:=0x1000300030001000000000000000300020002000300000000000000030002000200030000000000000001000300030001
def Qig:ℕ:=0x10000000000000000000000000004000000000000000000000000000600000000000000000000000000040000000000000000000000000001
def Qgr:ℕ:=0x100060000000000000000000000060001
def Qlc:ℕ:=0x1000200030004000500060000000600050004000300020001
def Qhp:ℕ:=0x10005000100000000000000000005000400050000000000000000000100050001
def QgY:ℕ:=0x100010001000100010001000100050005000500050005000500050001000100010001000100010001
def Qf8:ℕ:=0x1000400030006000000000000000400020005000300000000000000030005000200040000000000000006000300040001
def QhH:ℕ:=0x10000000000000000000000000003000000000000000000000000000600000000000000000000000000030000000000000000000000000001
def Qgk:ℕ:=0x100040006000400010000000000010004000600040001
def Qgs:ℕ:=0x10003000200050004000600000000000000000000000000000000000600040005000200030001
def Qgf:ℕ:=0x10006000400030003000400060004000400050002000200050004000600040005000200020005000400040006000400030003000400060001
def Qie:ℕ:=0x10003000100020002000100030000000400060005000500060004000500040006000500050006000400000003000100020002000100030001
def Qg6:ℕ:=0x10002000200020002000200020000000500050005000500050005000500050005000500050005000500000002000200020002000200020001
def QhJ:ℕ:=0x10001000400040003000300060003000400020002000500050003000600030005000500020002000400030006000300030004000400010001
def Qge:ℕ:=0x4000200000003000500030003000500030001000600010001000600010001000600010003000500030003000500030000000200040000
def Qd1:ℕ:=0x40000000000060005000000000001000000000000000400000000000300050002000100020000000300060000000000060003000000020001000200050003000000000004000000000000000100000000000500060000000000040000
def QeG:ℕ:=0x60002000300050000000000020004000500010000
def Qk7:ℕ:=0x100050001
def QlR:ℕ:=0x6000300040001
def Ql9:ℕ:=0x10003000600030001
def Qlu:ℕ:=0x600050004000300020001
def Ql8:ℕ:=0x1000100010001000100010001
def QnF:ℕ:=0x60000000000000000000000000001
def Qm6:ℕ:=0x100060000000000000000000000060001
def Qoa:ℕ:=0x6000200060000000000000000000100050001
def Qmm:ℕ:=0x10004000300060000000000000006000300040001
def Qk4:ℕ:=0x600040001000400060000000000010003000600030001
def Qgx:QC:=[[(2,4),(11,14),(20,7)],[(1,1),(10,14),(19,10)],[(0,1),(9,9),(18,3)],[(8,9),(17,16)],[(7,13),(16,18)],[(6,15),(15,11)],[(14,11)],[(4,18),(13,2)],[(3,9),(12,5)]]
def Qhs:QC:=[[(3,1),(12,17),(21,3),(30,18)],[(2,8),(11,18),(20,9),(29,12)],[(1,10),(10,10),(19,13),(28,17)],[(0,1),(9,7),(18,17),(27,3)],[(8,14),(17,7),(26,13)],[(7,15)],[(6,9),(15,8),(24,6)],[(5,1),(14,18),(23,6)],[(4,6),(13,1),(22,17)]]
def QgV:QC:=[[(4,9),(13,13),(22,7),(31,15),(40,2)],[(3,2),(12,4),(21,11),(30,9),(39,13)],[(2,9),(11,5),(20,12),(29,6),(38,3)],[(10,14),(19,15),(28,2),(37,4)],[(0,1),(9,3),(18,14),(27,6),(36,5)],[(8,17),(17,12),(26,10),(35,6)],[(7,14),(16,18),(25,5),(34,16)],[(6,18),(15,10),(24,9),(33,2)],[(5,4),(14,11),(23,16),(32,9)]]
def QgK:QC:=[[(5,4),(14,4),(23,16),(32,11),(41,10),(50,17)],[(4,15),(13,9),(22,11),(31,10),(40,9),(49,13)],[(3,16),(21,11),(30,10),(39,18),(48,11)],[(2,4),(11,13),(20,12),(29,9),(38,5)],[(1,9),(10,6),(19,3),(28,8),(37,15),(46,3)],[(0,1),(9,4),(18,15),(27,10),(36,5),(45,4)],[(8,9),(17,18),(26,18),(35,18),(44,3)],[(7,5),(16,11),(25,6),(34,16),(43,10)],[(6,11),(15,14),(24,9),(33,14),(42,11)]]
def Qg2:QC:=[[(6,14),(15,6),(24,3),(33,16),(42,10),(51,10),(60,16)],[(5,10),(14,16),(23,12),(32,13),(41,18),(50,9),(59,5)],[(4,6),(13,1),(22,8),(31,12),(49,8),(58,6)],[(3,10),(12,13),(21,1),(30,15),(39,14),(57,11)],[(2,15),(20,15),(29,10),(38,4),(47,3),(56,11)],[(1,18),(10,5),(19,7),(28,7),(37,14),(46,5),(55,3)],[(0,1),(9,2),(27,7),(36,17),(45,4),(54,9)],[(8,8),(17,18),(26,5),(35,4),(44,10)],[(7,13),(16,8),(25,4),(34,5),(43,14),(52,4)]]
def QgE:QC:=[[(7,17),(16,8),(25,17),(34,7),(43,6),(52,8),(61,18),(70,10)],[(6,2),(15,16),(24,17),(33,2),(42,13),(60,3),(69,15)],[(5,14),(14,13),(23,10),(32,9),(41,14),(50,8),(59,11),(68,17)],[(4,12),(13,10),(22,5),(31,18),(40,10),(49,12),(58,11),(67,3)],[(3,13),(12,3),(21,1),(30,17),(39,5),(48,12),(57,12),(66,11)],[(2,1),(11,9),(20,1),(29,4),(38,2),(47,9),(56,15),(65,16)],[(1,8),(10,10),(19,2),(28,14),(37,7),(46,8),(55,8),(64,10)],[(0,1),(9,13),(18,10),(27,17),(36,7),(45,2),(54,15),(63,18)],[(8,4),(17,12),(26,15),(35,10),(44,10),(53,10),(62,6)]]
def Qgc:QC:=[[(8,18),(17,9),(26,9),(44,18),(53,10),(62,10),(71,14),(80,2)],[(16,1),(25,3),(34,16),(43,3),(52,18),(61,7),(70,5),(79,4)],[(6,13),(15,18),(24,18),(33,8),(42,11),(51,3),(60,18),(69,18),(78,11)],[(5,13),(14,14),(23,5),(32,17),(41,11),(50,6),(59,12),(68,13),(77,3)],[(4,7),(13,2),(22,9),(31,4),(40,2),(49,10),(58,11),(76,11)],[(12,17),(21,4),(30,14),(39,16),(48,18),(57,15),(66,6),(75,3)],[(2,3),(11,7),(20,10),(29,12),(38,4),(47,11),(56,7),(65,16),(74,10)],[(1,17),(28,7),(37,11),(46,3),(55,18),(64,8),(73,6)],[(0,1),(9,12),(18,10),(27,11),(36,7),(45,15),(54,2),(63,7),(72,18)]]
def Qh9:QC:=[[(0,18),(9,13),(18,14),(27,3),(36,14),(45,1),(54,18),(63,17),(72,4),(81,2),(90,5)],[(8,11),(17,1),(26,13),(35,15),(44,2),(53,2),(62,7),(71,8),(80,6),(89,11)],[(7,8),(16,12),(25,7),(34,10),(43,7),(52,12),(61,18),(70,3),(79,17),(88,11)],[(6,13),(15,11),(24,14),(33,6),(42,5),(51,18),(60,5),(69,18),(78,11),(87,6)],[(5,2),(14,7),(23,2),(32,15),(41,8),(50,12),(59,15),(68,15),(86,13)],[(4,16),(13,14),(22,9),(31,9),(40,6),(49,10),(67,9),(76,10),(85,7)],[(3,12),(12,8),(21,10),(30,15),(39,3),(48,13),(57,6),(66,3),(75,3),(84,3)],[(2,14),(11,12),(20,13),(29,18),(47,1),(56,18),(74,16),(83,8)],[(1,2),(10,14),(19,16),(28,10),(37,3),(46,3),(55,13),(64,7),(73,2),(82,14)]]
def Qew:QC:=[[(1,8),(10,18),(19,4),(28,9),(37,7),(46,9),(55,17),(64,8),(82,10),(91,5),(100,10)],[(0,18),(9,10),(18,4),(27,12),(36,10),(45,1),(54,7),(63,5),(72,3),(81,13),(90,15)],[(17,2),(26,2),(35,16),(44,7),(62,2),(80,16),(89,13),(98,7)],[(7,3),(16,16),(25,13),(34,2),(43,4),(52,15),(61,6),(70,14),(79,3),(88,8),(97,9)],[(6,9),(15,9),(24,12),(33,14),(42,18),(51,2),(60,13),(69,12),(78,15),(87,2),(96,1)],[(5,18),(14,8),(23,3),(32,1),(41,11),(50,10),(68,1),(77,13),(86,11),(95,13)],[(4,2),(22,1),(31,12),(40,5),(49,5),(58,12),(67,7),(76,12),(85,7),(94,5)],[(3,16),(12,6),(21,10),(30,6),(39,14),(48,9),(57,8),(66,16),(75,15),(84,1),(93,10)],[(2,9),(11,4),(20,8),(29,8),(38,18),(47,2),(56,1),(65,6),(74,3),(83,5),(92,17)]]
def Qhl:QC:=[[(2,11),(11,13),(20,5)],[(1,18),(10,15),(19,14)],[(0,18),(9,6),(18,18)],[(8,14),(17,5)],[(7,5),(16,3)],[(15,14)],[(5,13),(14,8)],[(4,18),(13,11)],[(3,18),(12,1)]]
def Qgw:QC:=[[(3,5),(12,2),(21,5),(30,15)],[(2,15),(11,12),(20,14),(29,9)],[(1,9),(19,7),(28,14)],[(0,18),(9,11),(18,17),(27,11)],[(8,11),(17,17),(26,5)],[(7,12),(16,2),(25,7)],[(6,15),(15,16),(24,14)],[(5,17),(14,14),(23,13)],[(22,16)]]
def QhS:QC:=[[(4,17),(13,12),(22,15),(31,10)],[(3,13),(12,7),(21,4),(30,4),(39,2)],[(2,6),(11,9),(20,1),(29,4),(38,11)],[(10,17),(19,12),(28,9),(37,5)],[(0,18),(9,16),(18,13),(36,11)],[(8,4),(17,17),(26,10),(35,2)],[(7,4),(16,18),(25,11),(34,8)],[(6,2),(15,7),(33,18)],[(5,12),(14,16),(23,18),(32,17)]]
def QhQ:QC:=[[(5,16),(14,17),(23,14),(32,3),(41,6),(50,14)],[(4,16),(13,5),(22,13),(31,10),(40,16),(49,5)],[(3,5),(12,14),(21,15),(30,13),(39,12),(48,9)],[(11,12),(20,15),(29,13),(38,16),(47,2)],[(1,10),(10,12),(19,18),(28,14),(46,6)],[(0,18),(9,14),(18,15),(27,1),(36,16),(45,13)],[(8,16),(17,7),(26,17),(35,14),(44,6)],[(16,18),(25,15),(34,7),(43,4)],[(6,14),(15,1),(24,5),(33,4),(42,6)]]
def QhC:QC:=[[(6,1),(24,10),(33,18),(42,9),(51,17),(60,4)],[(5,3),(23,12),(32,16),(41,12),(50,17),(59,1)],[(13,6),(22,17),(31,2),(40,7),(49,10),(58,6)],[(3,9),(12,2),(21,8),(30,7),(39,17),(57,16)],[(11,8),(20,7),(29,1),(38,4),(47,2),(56,2)],[(1,1),(10,8),(19,15),(28,7),(37,18),(46,6),(55,9)],[(0,18),(9,17),(18,15),(27,10),(45,8),(54,2)],[(8,12),(17,18),(26,10),(35,1),(44,18),(53,6)],[(7,15),(16,18),(25,11),(34,10),(43,13),(52,15)]]
def Qh5:QC:=[[(7,2),(16,12),(25,14),(34,17),(43,14),(52,10),(61,13),(70,10)],[(6,17),(15,5),(24,2),(33,8),(42,9),(51,4),(60,8),(69,12)],[(5,13),(14,16),(23,8),(32,16),(41,14),(50,12),(59,8),(68,7)],[(4,3),(13,8),(22,7),(31,17),(40,10),(49,5),(58,16)],[(3,4),(12,2),(21,1),(30,17),(39,12),(48,10),(57,15),(66,8)],[(2,3),(11,4),(20,1),(29,12),(38,16),(47,8),(56,2)],[(1,11),(10,7),(19,13),(28,13),(37,17),(46,18),(64,16)],[(0,18),(9,10),(18,14),(27,18),(36,4),(45,12),(54,13),(63,5)],[(8,5),(17,7),(26,2),(35,10),(44,3),(53,18),(62,18)]]
def Qg1:QC:=[[(8,13),(17,12),(26,7),(35,17),(44,9),(53,9),(62,10),(71,10),(80,4)],[(7,16),(25,6),(34,6),(43,9),(61,11),(70,16),(79,14)],[(6,2),(15,13),(24,6),(42,6),(51,9),(60,10),(69,9),(78,7)],[(5,4),(14,8),(23,11),(32,9),(50,8),(59,5),(68,13),(77,10)],[(4,13),(13,8),(22,13),(31,7),(40,1),(49,7),(58,12),(67,8),(76,4)],[(3,4),(12,3),(21,14),(30,2),(39,2),(48,6),(57,16),(66,7),(75,15)],[(2,12),(11,9),(29,13),(38,16),(47,17),(56,13),(65,3),(74,5)],[(1,2),(10,13),(19,8),(28,1),(37,14),(55,18),(64,8),(73,14)],[(0,18),(9,2),(18,7),(27,14),(36,7),(45,14),(54,7),(63,17),(72,10)]]
def QhT:QC:=[[(0,1),(9,7),(18,13),(27,15),(36,2),(45,13),(54,15),(63,9),(72,6),(81,3),(90,11)],[(8,17),(17,10),(26,12),(35,5),(44,13),(53,18),(62,18),(71,14),(80,12),(89,1)],[(7,1),(16,17),(25,16),(34,7),(43,12),(52,14),(61,2),(70,17),(79,1),(88,1)],[(6,8),(15,5),(33,14),(42,2),(51,18),(60,2),(69,16),(78,5),(87,7)],[(5,15),(14,17),(23,11),(32,18),(41,12),(50,14),(59,2),(68,6),(77,18),(86,11)],[(4,6),(13,8),(22,17),(31,6),(40,7),(49,4),(67,6),(76,6),(85,17)],[(3,1),(12,11),(21,7),(30,16),(39,2),(48,2),(57,4),(66,3),(75,17),(84,12)],[(2,9),(11,2),(20,6),(29,15),(38,17),(47,13),(56,6),(65,14),(74,16),(83,5)],[(1,17),(10,9),(19,8),(28,9),(37,7),(46,1),(55,13),(64,15),(73,13),(82,4)]]
def QfZ:QC:=[[(1,11),(10,14),(19,12),(28,5),(37,5),(46,4),(55,1),(64,11),(73,9),(82,7),(91,5),(100,17)],[(0,1),(9,3),(18,6),(27,1),(36,3),(45,4),(54,10),(63,5),(72,1),(81,4),(90,14),(99,4)],[(8,10),(26,17),(35,4),(44,14),(53,8),(62,17),(71,7),(89,11),(98,3)],[(7,8),(16,10),(25,15),(34,14),(43,5),(52,6),(61,11),(70,4),(88,10),(97,16)],[(6,3),(15,15),(24,3),(33,3),(51,12),(60,11),(69,8),(78,9),(87,7),(96,11)],[(5,11),(14,1),(23,3),(32,14),(41,14),(50,4),(59,14),(68,7),(77,11),(86,15),(95,18)],[(4,9),(13,10),(22,17),(31,7),(40,3),(49,12),(67,7),(76,9),(85,13),(94,13)],[(3,11),(12,3),(21,7),(30,15),(39,8),(48,3),(57,11),(66,16),(75,2),(84,1),(93,3)],[(2,6),(11,7),(20,4),(29,17),(38,7),(47,2),(56,7),(65,11),(74,7),(83,15),(92,13)]]
def QcT:ℕ:=0x12000e000f000c00080008000c000f000e0012
def Qk6:ℕ:=0x1000a000e0010000d0011000e00100001000600010010000e0011000d0010000e000a0001
def QmD:ℕ:=0x120004000800000011000f001100100004000000120012000f000c000c000f001200120000000400100011000f00110000000800040012
def Qm3:ℕ:=0x10001000e0008000a00010000000700020002000400040004000700110004000a000900000009000a00040011000700040004000400020002000700000001000a0008000e00010001
def Qk2:ℕ:=0x12000d000f000600090006000c0008000c0006000b0004000d000b0004000e00100009000d0002000d0003000100010003000d0002000d00090010000e0004000b000d0004000b0006000c0008000c000600090006000f000d0012
def Qok:ℕ:=0x1000b00000007000b000b0010000200100000000e0003000f00030005001200100000001100100012000300090000001200000001000e00010000001200000009000300120010001100000010001200050003000f0003000e0000001000020010000b000b00070000000b0001
def QkT:ℕ:=0x1200030011001200120002000c0000000400040008000c000b00050009000000070010000c000d000000120001001100120009000e0003000200070012001200120012000700020003000e000900120011000100120000000d000c00100007000000090005000b000c0008000400040000000c000200120012001100030012
def QlA:ℕ:=0x10002000a0006000400120004000c0001000f000a00100005000e000f0000000e0007000d00050004000f0000000e000b000a0002000a000e00090012000c0007000600090005000b0005000900060007000c00120009000e000a0002000a000b000e0000000f00040005000d0007000e0000000f000e00050010000a000f0001000c0004001200040006000a00020001
def QnU:ℕ:=0x12000c000e0005000f0006000d001000030006000d0003000e0008000400020001000800020001000800010012001100010009000f0006000b000a0006001200000001000200030005000c000100060000000000060001000c0005000300020001000000120006000a000b0006000f0009000100110012000100080001000200080001000200040008000e0003000d000600030010000d0006000f0005000e000c0012
def QkO:ℕ:=0x1000c00060011000200030001000e000d000d000600100005000500080000000200020007000a00040005000d000b000600110005000f00120005001100040011000000000010000400000000000e0005000e0011001200000006000000120011000e0005000e00000000000400100000000000110004001100050012000f000500110006000b000d00050004000a000700020002000000080005000500100006000d000d000e00010003000200110006000c0001
def QbN:ℕ:=0x300070004000b0003000700020011000f000a000f0009000d001100100000000500000006000a001000060004000a000e000e000d000e0004000a00100008001000070004000b000300100004000600000004000f0008000800120007000c00100006000b000200010003000600030011000f000b001000030002000500070006000900040011000600120003000d0012000b000000020008000100000007001000020008000f0003000c000f000e000200090009000800070003000800070011000f0000
def Q4:ℕ:=0x10004000600040001
def Qbx:ℕ:=0x1000f0006000f0001
def Qcu:ℕ:=0x1000300030001
def QcQ:ℕ:=0x1000800090012000d0012000900080001
def Qdz:ℕ:=0x1000b00090001000d00010009000b0001
def QcA:ℕ:=0x1000c0009000b0001000d000c000d0001000b0009000c0001
def QdI:ℕ:=0x100070009000800010006000c000600010008000900070001
def QcY:ℕ:=0x1001000060009000f0011000900020007000200090011000f0009000600100001
def Qdu:ℕ:=0x100030006000a000f0002000900110007001100090002000f000a000600030001
def QdC:ℕ:=0x100010000000000000000000000000000000000000000000000000000000000000000000000010001
def Qex:ℕ:=0x100120000000000000000000000000000000000000000000000000000000000000000000000120001
def Qdo:ℕ:=0x10005000a000a00050001000000000000000000000000000000000000000000000000000000010005000a000a00050001
def Qdl:ℕ:=0x1000e000a0009000500120000000000000000000000000000000000000000000000000000001200050009000a000e0001
def QhW:ℕ:=0x1000900110008000c000c00080011000900010000000000000000000000000000000000000001000900110008000c000c0008001100090001
def QhI:ℕ:=0x1000a0011000b000c0007000800020009001200000000000000000000000000000000000000120009000200080007000c000b0011000a0001
def QfN:ℕ:=0x1000a0007000600010005000100060007000a00010000000000000000000000000000000000020001000e000c0002000a0002000c000e00010002000000000000000000000000000000000001000a0007000600010005000100060007000a0001
def Qfl:ℕ:=0x100090007000d0001000e0001000d00070009000100000000000000000000000000000000001100010005000c0011000a0011000c00050001001100000000000000000000000000000000000100090007000d0001000e0001000d000700090001
def Qfx:ℕ:=0x1000f000a0012001000010008000d000d0008000100100012000a000f000100000000000000030007000b0010000a000300050001000100050003000a0010000b0007000300000000000000030007000b0010000a000300050001000100050003000a0010000b000700030000000000000001000f000a0012001000010008000d000d0008000100100012000a000f0001
def Qfc:ℕ:=0x10004000a00010010001200080006000d000b0001000300120009000f0012000000000000001000070008001000090003000e0001001200050010000a0003000b000c00030000000000000003000c000b0003000a0010000500120001000e0003000900100008000700100000000000000012000f0009001200030001000b000d00060008001200100001000a00040001
def Qe3:ℕ:=0x10005000500040003000100080007000c000b00120010000f000e000e001200000000000000010005000500040003000100080007000c000b00120010000f000e000e00120000000000000012000e000e000f00100012000b000c000700080001000300040005000500010000000000000012000e000e000f00100012000b000c00070008000100030004000500050001
def QfX:ℕ:=0x1000e0005000f000300120008000c000c000800120003000f0005000e000100000000000000120005000e000400100001000b00070007000b000100100004000e0005001200000000000000120005000e000400100001000b00070007000b000100100004000e000500120000000000000001000e0005000f000300120008000c000c000800120003000f0005000e0001
def QdS:ℕ:=0x10007000200100010000200070001
def Qgo:ℕ:=0x1000b0011000d0007000600060007000d0011000b0001
def Qhu:ℕ:=0x1000f000a0012001000010008000d000d0008000100100012000a000f0001
def Qhd:ℕ:=0x10000000000000000000000000000000000000000000000000000000000000000000000000001
def Qgm:ℕ:=0x100040006000400010000000000000000000000000000000000000000000000000000000000010004000600040001
def QhY:ℕ:=0x1000f0006000f0001000000000000000000000000000000000000000000000000000000000001000f0006000f0001
def QgI:ℕ:=0x10007000d00110009000d000c000300080003000b00110011000b000300080003000c000d00090011000d00070001
def Qhz:ℕ:=0x100120008000b001100020006000d0007000c000d00060006000d000c0007000d000600020011000b000800120001
def Qgl:ℕ:=0x1000a000a0011000900070012000500060002000c00110011000c0002000600050012000700090011000a000a0001
def QgL:ℕ:=0x100020000001100120000000000000000000000000000000000000000000000000000000000120011000000020001
def Qh1:ℕ:=0x1000300120008000d000e000e000d0008001200030001
def Qf9:ℕ:=0x10001000f000f00060006000f000f0001000100000000000000000000000000000000000000010001000f000f00060006000f000f00010001
def Qh7:ℕ:=0x1000c0001000a000e000e000a0001000c00010000000000000000000000000000000000000001000c0001000a000e000e000a0001000c0001
def QgH:ℕ:=0x10004000d000d000e0007000c000b0001001100010009000b000f0008000f000b0009000100110001000b000c0007000e000d000d00040001
def Qh6:ℕ:=0x1000f000d0006000e000c000c0008000100020001000a000b000400080004000b000a0001000200010008000c000c000e0006000d000f0001
def Qh8:ℕ:=0x1000700010009000e0005000a0012000c00120000000000000000000000000000000000000012000c0012000a0005000e0009000100070001
def Qik:ℕ:=0x10012000f00040006000d000f000400010012000000000000000000000000000000000000001200010004000f000d00060004000f00120001
def Qbq:ℕ:=0x120001
def QcL:ℕ:=0x100110001
def Qn7:ℕ:=0x12000300100001
def QlQ:ℕ:=0x1000f0006000f0001
def Qnm:ℕ:=0x1200050009000a000e0001
def Qol:ℕ:=0x1000d000f0012000f000d0001
def QmR:ℕ:=0x1200070011001000030002000c0001
def QnL:ℕ:=0x1000b00090001000d00010009000b0001
def QlT:ℕ:=0x120009000200080007000c000b0011000a0001
def Qob:ℕ:=0x100090007000d0001000e0001000d000700090001
def QmP:ℕ:=0x12000b0002000d000c0006000d00070006001100080001
def QnR:ℕ:=0x100070009000800010006000c000600010008000900070001
def Qom:ℕ:=0x12000d001100010007000e000d00060005000c0012000200060001
def Qlw:ℕ:=0x10005000f0010000d000c000100070001000c000d0010000f00050001
def QnE:ℕ:=0x12000f0009001200030001000b000d00060008001200100001000a00040001
def Qm9:ℕ:=0x100030006000a000f0002000900110007001100090002000f000a000600030001
def Qn1:ℕ:=0x1200110010000f000e000d000c000b000a000900080007000600050004000300020001
def Qno:ℕ:=0x1000100010001000100010001000100010001000100010001000100010001000100010001
def Qny:ℕ:=0x120000000000000000000000000000000000000000000000000000000000000000000000000001
def QlD:ℕ:=0x100120000000000000000000000000000000000000000000000000000000000000000000000120001
def QkQ:ℕ:=0x12000200120000000000000000000000000000000000000000000000000000000000000000000100110001
def Qlh:ℕ:=0x10010000300120000000000000000000000000000000000000000000000000000000000000012000300100001
def QkF:ℕ:=0x120004000d00040012000000000000000000000000000000000000000000000000000000000001000f0006000f0001
def Qgg:ℕ:=0x1000050001000500080005000c000e000200080000000c000000070000000c000000080002000e000c0005000800050001000500100000
def QfQ:ℕ:=0x10000f00000011000400110005000a0010000000120006000e000e000800040008000a00080008000a000800040008000e000e0006001200000010000a00050011000400110000000f00100000
def Qhb:ℕ:=0x1100060001000e00050012000d00020000
def QjA:ℕ:=0xc0005000a0012000e0006000a000b00050012000d000b000b000d00120005000b000a0006000e0012000a0005000c
def QiC:ℕ:=0xb0003000e00070006001000080002000e0006000c000d000d000c0006000e00020008001000060007000e0003000b
def QjE:ℕ:=0x110007000200120012000b000400100006000f0001000b000b0001000f000600100004000b00120012000200070011
def QiO:ℕ:=0x1000070001000700100000000000000000000000000000000000000000000000000000000000100007000100070010
def QeP:ℕ:=0x1200080011000f001100120009000e0011000a0003000d0003000f000900100005000800100004000c000f000300050004000900100006000f0009001200100007000b000c00020000000f000800030009000400030007000b000f000d000b000b000d000f000b000700030004000900030008000f00000002000c000b0007001000120009000f000600100009000400050003000f000c000400100008000500100009000f0003000d0003000a0011000e000900120011000f001100080012
def Qio:ℕ:=0x1200090006000f0012000500010003000000080006000400040006000800000003000100050012000f000600090012
def Qi8:ℕ:=0xc0005000f0007000b001000040010000500100012000d000d001200100005001000040010000b0007000f0005000c
def Qin:ℕ:=0xa001200000000000f00070004000700040012000e00040004000e00120004000700040007000f000000000012000a
def Qki:ℕ:=0x20008000c000800020000000000000000000000000000000000000000000000000000000000020008000c00080002
def QeC:ℕ:=0x4000500080007000e00070010000c000a000c00010011000800070004000c000d00100005000f000e000f000a0001000d0008000b0010000e0007000f001100110012000000000007000e0003001200110009000d0001000200080004000800080004000800020001000d0009001100120003000e000700000000001200110011000f0007000e0010000b0008000d0001000a000f000e000f00050010000d000c00040007000800110001000c000a000c00100007000e0007000800050004
def QiK:ℕ:=0x8000f000f000d000a0007000f0009000a00000007000f000f00070000000a0009000f0007000a000d000f000f0008
def Qjw:ℕ:=0xa000600030011000c0012000d0008000c000b0011000700070011000b000c0008000d0012000c001100030006000a
def Qjs:ℕ:=0xc000a000800100005000c000d000a00020006000800020002000800060002000a000d000c000500100008000a000c
def QiA:ℕ:=0xf0003000e0003000f00000000000000000000000000000000000000000000000000000000000f0003000e0003000f
def QeO:ℕ:=0x7000e0008000d00110001000200100000000c0012000000090012000c000f00000010000600020004000f0008000600040008000d000e0001000a00050010000a00050004000200080003000e0006001200100010000f00110004000000000000000000040011000f0010001000120006000e00030008000200040005000a00100005000a0001000e000d0008000400060008000f00040002000600100000000f000c0012000900000012000c00000010000200010011000d0008000e0007
def Qka:ℕ:=0xe000b0009000a0001000800040011000100030006001200120006000300010011000400080001000a0009000b000e
def QjR:ℕ:=0x500020009000900070008000100030007000100010009000900010001000700030001000800070009000900020005
def Qit:ℕ:=0xc000b00100007001100020004000f00020011001000030003001000110002000f00040002001100070010000b000c
def Qjo:ℕ:=0xa000200030002000a00000000000000000000000000000000000000000000000000000000000a000200030002000a
def QeI:ℕ:=0x3000d000f00120002000f000f000200040008000c0011000300110009001000030003000e000e0008000e0008000c000e00040000000400080004000c00010011000f0000000b0012000300070003000e0011000d00050008000f000e000b000b000e000f00080005000d0011000e0003000700030012000b0000000f00110001000c00040008000400000004000e000c0008000e0008000e000e0003000300100009001100030011000c000800040002000f000f00020012000f000d0003
def Qke:ℕ:=0x400020009000100110004001200120006000900110010001000110009000600120012000400110001000900020004
def Qi3:ℕ:=0x30010000a0011000e000a000f000b0002000c0002000600060002000c0002000b000f000a000e0011000a00100003
def QiF:ℕ:=0x90009000700070004000f000e000a00040006000b000b000b000b00060004000a000e000f00040007000700090009
def Qjb:ℕ:=0x90000000d000c0006000b000b0004000400070000000900090000000700040004000b000b0006000c000d00000009
def Qes:ℕ:=0x6001100090004000700090012000900070000000b0010000f001000100009001200060003000f0000000f000a000000070003000d0006000c00120010000f0008000100110011000a000100050002000800080004000a000a000900090012001200090009000a000a000400080008000200050001000a0011001100010008000f00100012000c0006000d000300070000000a000f0000000f000300060012000900100010000f0010000b0000000700090012000900070004000900110006
def Qby:ℕ:=0x100010008000e00010008000f000200090012000b000e00020011000300070010000a0004000d00000011000a000e001000030003000c000c00070012000900050006000a0010000d0002000d0009000c000a000e00030012000800100005000f0000001000000008000d0002000f000200120003000700030001000e000700000004000a00010008000c000e000a000f000600120001000d0004000e00000000000200020004001200120001001200080007000e0003000b0006000f0000
def Qgt:ℕ:=0x40009000e000000070012001200010001000c00000005000a000f000700050000000e000c
def Qfj:ℕ:=0x3000f000b00090003000d000200110009000c0009000a000d000000110004000d000a000e
def QfE:ℕ:=0x90010000e0008000600010012000100040000000300020012000f0001000b000c0012000d
def QeE:ℕ:=0x2000e000300090009000c000c000800010008001100010005000b000400120010000f
def Qey:ℕ:=0x120001000c001200120000000200040003000e000d00000005000300020003000e000e00120003
def QeT:ℕ:=0x120001000c001200120000000200040003000e000d00000005000300020003000e000e00120007000f000700090001000a0002000a000e000c0004000b000100060006000f0010000200070005000f0012000c000b000e000200020011001100050008000700010004000e000c001100030004000d000d00120008000f000700050009001100090012000a000c0004000c000100050005001000110010000e0000000600050010000f00110000000100010007001200010000000000000000
def QdV:List (ℕ × ℕ):=[(0,1),(1,16),(2,6),(3,9),(4,15),(5,17),(6,9),(7,2),(8,7),(9,2),(10,9),(11,17),(12,15),(13,9),(14,6),(15,16),(16,1)]
def Qiv:List (ℕ × ℕ):=[(0,1)]
def Qd5:List (ℕ × ℕ):=[(0,1),(1,8),(2,5),(3,5),(4,2),(5,13),(6,7),(7,12),(8,8),(9,12),(10,7),(11,13),(12,2),(13,5),(14,5),(15,8),(16,1)]
def QjU:List (ℕ × ℕ):=[(0,1),(1,18)]
def QdX:List (ℕ × ℕ):=[(0,1),(2,11),(4,9),(6,1),(8,13),(10,1),(12,9),(14,11),(16,1)]
def QiD:List (ℕ × ℕ):=[(0,1),(1,17),(2,1)]
def Qd9:List (ℕ × ℕ):=[(0,1),(1,11),(2,5),(3,14),(4,2),(5,6),(6,7),(7,7),(8,8),(9,7),(10,7),(11,6),(12,2),(13,14),(14,5),(15,11),(16,1)]
def Qjm:List (ℕ × ℕ):=[(0,1),(1,16),(2,3),(3,18)]
def QdJ:List (ℕ × ℕ):=[(0,1),(1,3),(2,6),(3,10),(4,15),(5,2),(6,9),(7,17),(8,7),(9,17),(10,9),(11,2),(12,15),(13,10),(14,6),(15,3),(16,1)]
def QjO:List (ℕ × ℕ):=[(0,1),(1,15),(2,6),(3,15),(4,1)]
def Qh3:ℕ:=0x6000000060000
def QmB:ℕ:=0x1000f0001
def Qmb:ℕ:=0x100003000e0001
def QnQ:ℕ:=0x100150001
def Qky:ℕ:=0x16000300140001
def Qlo:ℕ:=0x10013000600130001
def Qnz:ℕ:=0x160005000d000a00120001
def Qdr:ℕ:=0x3000400020006000000000001000500000000
def QiQ:ℕ:=0x10008000500050002000d0007000c0008000c0007000d00020005000500080001
def Qje:ℕ:=0x10000000b00000009000000010000000d00000001000000090000000b00000001
def Qi5:ℕ:=0x1000b0005000e000200060007000700080007000700060002000e0005000b0001
lemma Qib {α:Type*} [AddCommMonoid α] (f:ℕ→ α) :
  ∀ n,((List.range n).map f).sum=∑ i∈ Finset.range n,f i
 | 0=>by simp
 | n+1=>by
   rw [List.range_succ,List.map_append,List.sum_append,List.map_singleton,
       List.sum_singleton,Finset.sum_range_succ,Qib f n]
lemma QfJ {S:Type*} [CommRing S] (φ:ℤ →+* S) (n:ℕ) [n.AtLeastTwo] :
  PowerSeries.C (φ (no_index (OfNat.ofNat n)))=(OfNat.ofNat n:PowerSeries S):=by
 rw [map_ofNat,map_ofNat]
lemma Ql1 {S:Type*} [CommRing S] (φ:ℤ →+* S) (n:ℕ) [n.AtLeastTwo] :
  PowerSeries.C (φ (-(no_index (OfNat.ofNat n)))) = -(OfNat.ofNat n:PowerSeries S):=by
 rw [map_neg,map_ofNat,map_neg,map_ofNat]
open Finset in
lemma QfU {p:ℕ} (u w:PowerSeries (ZMod p)) (a0 a1 a2 a3 a4:ℕ)
  (h0:a0 < Qb) (h1:a1 < Qb) (h2:a2 < Qb) (h3:a3 < Qb) (h4:a4 < Qb) :
  Qc u w 4 (a0+Qb*(a1+Qb*(a2+Qb*(a3+Qb*a4)))) =
   (a0:PowerSeries (ZMod p))*u^4+(a1:PowerSeries (ZMod p))*u^3*w +
   (a2:PowerSeries (ZMod p))*u^2*w^2+(a3:PowerSeries (ZMod p))*u*w^3 +
   (a4:PowerSeries (ZMod p))*w^4:=by
 let f:ℕ→ ℕ:=fun i=>match i with | 0=>a0 | 1=>a1 | 2=>a2 | 3=>a3 | _=>a4
 have hsum:a0+Qb*(a1+Qb*(a2+Qb*(a3+Qb*a4))) =
   ∑ i∈ range 5,f i*Qb^i:=by
  simp [sum_range_succ,f]; ring
 have ha:=(QdP 5 f (fun i hi=>by
  interval_cases i <;> simpa [f])).2
 rw [hsum,Qc,sum_range_succ,sum_range_succ,sum_range_succ,
     sum_range_succ,sum_range_one]
 rw [ha 0 (by decide),ha 1 (by decide),ha 2 (by decide),ha 3 (by decide),ha 4 (by decide)]
 simp only [f]; ring
lemma Qe9 (p:ℕ) (hp:4 < p) (hpK:p < Qb) :
  Qe.map (Int.castRingHom (ZMod p)) =
   Qc (Qy.map (Int.castRingHom (ZMod p))) (Qp.map (Int.castRingHom (ZMod p))) 4
    (1+Qb*(4+Qb*(6 % p+Qb*(4+Qb*1)))):=by
 set φ:=Int.castRingHom (ZMod p); set A:=Qy.map φ; set B:=Qp.map φ
 have ha:Qg.map φ=A+B:=by simpa only [map_add] using congrArg (PowerSeries.map φ) Qct
 have h6:((6 % p:ℕ):PowerSeries (ZMod p))=6:=by rw [QbK]; norm_num
 rw [QfU A B 1 4 (6 % p) 4 1 (by decide) (by decide)
     (lt_trans (Nat.mod_lt 6 (by omega)) hpK) (by decide) (by decide),Qe,map_pow,ha,h6]
 norm_num; ring
lemma QfM (p:ℕ) (hp:4 < p) (hpK:p < Qb) :
  Qd.map (Int.castRingHom (ZMod p)) =
   Qc (Qy.map (Int.castRingHom (ZMod p))) (Qp.map (Int.castRingHom (ZMod p))) 4
    (1+Qb*((p - 4)+Qb*(6 % p+Qb*((p - 4)+Qb*1)))):=by
 set φ:=Int.castRingHom (ZMod p); set A:=Qy.map φ; set B:=Qp.map φ
 have hb:Qf.map φ=A - B:=by simpa only [map_sub] using congrArg (PowerSeries.map φ) QeQ
 have h6:((6 % p:ℕ):PowerSeries (ZMod p))=6:=by rw [QbK]; norm_num
 have ha:(((p - 4:ℕ):PowerSeries (ZMod p))) = -4:=by
  rw [←map_natCast PowerSeries.C,Nat.cast_sub (by omega:4≤ p),ZMod.natCast_self,zero_sub,map_neg,
      Nat.cast_ofNat,map_ofNat]
 rw [QfU A B 1 (p - 4) (6 % p) (p - 4) 1 (by decide) (by omega)
     (lt_trans (Nat.mod_lt 6 (by omega)) hpK) (by omega) (by decide),Qd,map_pow,hb,h6,ha]
 norm_num; ring
open Finset in
lemma Qep (p:ℕ) :
  (Qg.map (Int.castRingHom (ZMod p)))^3 =
    Qc (Qy.map (Int.castRingHom (ZMod p))) (Qp.map (Int.castRingHom (ZMod p))) 3 Qcu:=by
 set φ:=Int.castRingHom (ZMod p); set A:=Qy.map φ; set B:=Qp.map φ
 have ha:Qg.map φ=A+B:=by simpa only [map_add] using congrArg (PowerSeries.map φ) Qct
 rw [ha,Qc,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_one]
 have d0:(Qcu / Qb^0) % Qb=1:=rfl
 have d1:(Qcu / Qb^1) % Qb=3:=rfl
 have d2:(Qcu / Qb^2) % Qb=3:=rfl
 have d3:(Qcu / Qb^3) % Qb=1:=rfl
 rw [d0,d1,d2,d3]; norm_num; ring
lemma QfA (p:ℕ) (hp:1 < p) (hpK:p < Qb) :
  QR.map (Int.castRingHom (ZMod p)) - Q0.map (Int.castRingHom (ZMod p)) =
   Qc (QR.map (Int.castRingHom (ZMod p))) (Q0.map (Int.castRingHom (ZMod p))) 1 (1+Qb*(p - 1)):=by
 set φ:=Int.castRingHom (ZMod p); set U:=QR.map φ; set W:=Q0.map φ
 rw [Qc,Finset.sum_range_succ,Finset.sum_range_one]
 have hK:0 < Qb:=by decide
 have d0:((1+Qb*(p - 1)) / Qb^0) % Qb=1:=by
  simp [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by decide:1 < Qb)]
 have d1:((1+Qb*(p - 1)) / Qb^1) % Qb=p - 1:=by
  rw [pow_one,Nat.add_mul_div_left _ _ hK,Nat.div_eq_of_lt (by decide:1 < Qb),zero_add,Nat.mod_eq_of_lt (by omega)]
 have ha:(((p - 1:ℕ):PowerSeries (ZMod p))) = -1:=by
  rw [←map_natCast PowerSeries.C,Nat.cast_sub (by omega:1≤ p),ZMod.natCast_self,zero_sub,map_neg]; norm_num
 rw [d0,d1,ha]; norm_num; ring
def Qba (s3 d:ℕ) (vTab:List ℕ):List (ℕ × ℕ × ℕ × ℕ) :=
 (List.range (d+1)).map fun j=>((s3 / Qb^j) % Qb,0,j,vTab.getD j 0)
lemma Qem {p d s3:ℕ} {U W:PowerSeries (ZMod p)} {vTab:List ℕ}
  (hv:∀ j≤ d,Qc U W j (vTab.getD j 0)=(U - W)^j) :
  QJ U W d (Qba s3 d vTab)=Qc U (U - W) d s3:=by
 simp only [QJ,Qba,List.map_map]
 rw [Qib,Qc]
 refine Finset.sum_congr rfl fun j hj=>?_
 have ha:j≤ d:=Nat.le_of_lt_succ (Finset.mem_range.mp hj)
 simp only [Function.comp_apply,Nat.sub_zero,pow_zero,mul_one,hv j ha]
lemma Qe4 {p:ℕ} (k:ℕ) (c:Fin (k / 2+1)→ ℤ) :
  (Qbh k c).map (Int.castRingHom (ZMod p)) =
    ∑ j:Fin (k / 2+1),PowerSeries.C (Int.castRingHom (ZMod p) (c j)) *
      (Qg.map (Int.castRingHom (ZMod p)))^(2*k+1 - 4*j.val) *
      (Qf.map (Int.castRingHom (ZMod p)))^(4*j.val):=by
 simp [Qbh]
def Qfq:ℕ:=1+Qb*(4+Qb*(6+Qb*(4+Qb*1)))
def QfK:ℕ:=1+Qb*(13+Qb*(6+Qb*(13+Qb*1)))
def QgU:ℕ:=1+Qb*16
def QeY:List ℕ:=[1,QgU,QmB,Qmb]
open PowerSeries in
theorem Qg4 :
  ∀ n:ℕ,n % 8=3→ ((coeff n QbR:ℤ):ZMod 17)=0:=by
 set φ:=Int.castRingHom (ZMod 17)
 set A:=Qy.map φ; set B:=Qp.map φ; set U:=QR.map φ; set W:=Q0.map φ
 have hX:Qe.map φ=Qc A B 4 Qfq:=Qe9 17 (by decide) (by decide)
 have hY:Qd.map φ=Qc A B 4 QfK:=QfM 17 (by decide) (by decide)
 have ha:(Qg.map φ)^3*Qe.map φ=Qc A B 7 QgJ:=by
  rw [Qep 17,hX]; exact QN A B 2 3 3 3 4 Qcu Qfq QgJ
 have hk:(Qg.map φ)^3*Qe.map φ*Qd.map φ=Qc A B 11 QhV:=by
  rw [ha,hY]; exact QN A B 3 3 4 7 4 QgJ QfK QhV
 have hf:5*Qe.map φ+12*Qd.map φ=Qc A B 4 Qh3:=by
  have h1:=QbV (p:=17) (k:=3) (d:=4) (res:=Qh3)
   (ts:=[(5,0,4,Qfq),(12,0,4,QfK)]) (by decide) (by decide)
   (by intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
       rcases ht with rfl | rfl
       · exact ⟨by decide,by decide,(Qbz (by decide) 3 Qfq rfl).2⟩
       · exact ⟨by decide,by decide,(Qbz (by decide) 3 QfK rfl).2⟩)
   (by decide) rfl A B
  simpa [QJ,hX,hY] using h1
 have hh:QbR.map φ=Qc A B 15 QfY:=by
  have hd:QbR.map φ=((Qg.map φ)^3*Qe.map φ*Qd.map φ)*(5*Qe.map φ+12*Qd.map φ):=by
   rw [QbR,Qe4]
   change (∑ j:Fin 4,C (φ (Qd0 j))*Qg.map φ^(15 - 4*j.val)*Qf.map φ^(4*j.val))=_
   simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Qd0,Fin.val_zero,Fin.val_succ,
    Matrix.cons_val_zero,Matrix.cons_val_succ,map_zero,QfJ,Ql1,zero_mul,zero_add,add_zero,Qe,Qd,map_pow]
   have hi:(17:PowerSeries (ZMod 17))=0:=QfC 17
   linear_combination -(Qg.map φ^7*Qf.map φ^8)*hi
  rw [hd,hk,hf]; exact QN A B 4 3 4 11 4 QhV Qh3 QfY
 have he:∀ j≤ 3,Qc U W j (QeY.getD j 0)=(U - W)^j:=by
  have hb:Qc U W 1 QgU=U - W:=(QfA 17 (by decide) (by decide)).symm
  have hl:=QbX (p:=17) (k:=2) (d1:=1) (b1:=QgU) (by decide) hb
   QeY 0 1 rfl (fun a rest heq=>by cases heq; simp [Qc])
  intro j hj; simpa using hl j (by simp [QeY]; omega)
 have hc:Qc U (U - W) 3 (Q1 3 2 QfY)=Qc U W 3 QgQ:=by
  rw [←Qem he]
  refine QbV (p:=17) (k:=2) (d:=3) (res:=QgQ) (by decide) (by decide) ?_ (by decide) rfl U W
  have hg:(List.range 4).all (fun j=>decide (QeY.getD j 0 < Qb^(j+1)) && QG 17 2 (QeY.getD j 0))=true:=rfl
  intro t ht; simp only [Qba,List.mem_map,List.mem_range] at ht
  rcases ht with ⟨j,hj,rfl⟩
  have h1:=List.all_eq_true.mp hg j (List.mem_range.mpr hj)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h1
  exact ⟨by dsimp only; omega,h1.1,(Qbz (by decide) 2 _ h1.2).2⟩
 intro n hn
 have h:=Qgp (p:=17) (d:=3) (k:=2) (ab:=QfY) (p3:=QgQ)
  (9:ZMod 17) (by decide) (by decide) rfl hc n hn
 rw [←hh,coeff_map] at h; exact h
def Qfv:ℕ:=1+Qb*(4+Qb*(6+Qb*(4+Qb*1)))
def Qdd:ℕ:=1+Qb*(19+Qb*(6+Qb*(19+Qb*1)))
def QfL:List ℕ:=[1,Qfv,Qgj,Qhw,Qho]
def QeF:List ℕ:=[1,Qdd,Qha,QgF,QhP,QgZ]
def QgP:ℕ:=1+Qb*22
def Qej:List ℕ:=[1,QgP,QnQ,Qky,Qlo,Qnz]
open PowerSeries in
theorem QhB :
  ∀ n:ℕ,n % 8=5→ ((coeff n QbM:ℤ):ZMod 23)=0:=by
 set φ:=Int.castRingHom (ZMod 23)
 set A:=Qy.map φ; set B:=Qp.map φ; set U:=QR.map φ; set W:=Q0.map φ
 have hX:Qe.map φ=Qc A B 4 Qfv:=Qe9 23 (by decide) (by decide)
 have hY:Qd.map φ=Qc A B 4 Qdd:=QfM 23 (by decide) (by decide)
 have hf:Qg.map φ=Qc A B 1 (1+Qb*1):=by
  have hb:Qg.map φ=A+B:=by simpa only [map_add] using congrArg (PowerSeries.map φ) Qct
  rw [hb,Qc,Finset.sum_range_succ,Finset.sum_range_one]
  have d0:((1+Qb*1) / Qb^0) % Qb=1:=rfl
  have d1:((1+Qb*1) / Qb^1) % Qb=1:=rfl
  rw [d0,d1]; norm_num
 have hc:=QbX (p:=23) (k:=5) (d1:=4) (b1:=Qfv) (by decide) hX.symm
  QfL 0 1 rfl (fun a rest heq=>by cases heq; simp [Qc])
 have ha:=QbX (p:=23) (k:=5) (d1:=4) (b1:=Qdd) (by decide) hY.symm
  QeF 0 1 rfl (fun a rest heq=>by cases heq; simp [Qc])
 have hh:(Qe.map φ)^2=Qc A B 8 Qgj:=by simpa [QfL] using (hc 2 (by decide)).symm
 have hr:(Qe.map φ)^3=Qc A B 12 Qhw:=by simpa [QfL] using (hc 3 (by decide)).symm
 have hi:(Qe.map φ)^4=Qc A B 16 Qho:=by simpa [QfL] using (hc 4 (by decide)).symm
 have hd:(Qd.map φ)^2=Qc A B 8 Qha:=by simpa [QeF] using (ha 2 (by decide)).symm
 have hg:(Qd.map φ)^3=Qc A B 12 QgF:=by simpa [QeF] using (ha 3 (by decide)).symm
 have hm:(Qd.map φ)^4=Qc A B 16 QhP:=by simpa [QeF] using (ha 4 (by decide)).symm
 have hz:(Qd.map φ)^5=Qc A B 20 QgZ:=by simpa [QeF] using (ha 5 (by decide)).symm
 have hu:(Qe.map φ)^4*Qd.map φ=Qc A B 20 QgA:=by rw [hi,hY]; exact QN A B 5 3 5 16 4 Qho Qdd QgA
 have hk:(Qe.map φ)^3*(Qd.map φ)^2=Qc A B 20 QhL:=by rw [hr,hd]; exact QN A B 4 4 5 12 8 Qhw Qha QhL
 have ho:(Qe.map φ)^2*(Qd.map φ)^3=Qc A B 20 QhA:=by rw [hh,hg]; exact QN A B 4 4 5 8 12 Qgj QgF QhA
 have he:Qe.map φ*(Qd.map φ)^4=Qc A B 20 Qg0:=by rw [hX,hm]; exact QN A B 3 5 5 4 16 Qfv QhP Qg0
 have hq:22*(Qe.map φ)^4*Qd.map φ+10*(Qe.map φ)^3*(Qd.map φ)^2 +
   16*(Qe.map φ)^2*(Qd.map φ)^3+12*Qe.map φ*(Qd.map φ)^4+9*(Qd.map φ)^5 =
   Qc A B 20 Qgy:=by
  have h1:=QbV (p:=23) (k:=5) (d:=20) (res:=Qgy)
   (ts:=[(22,0,20,QgA),(10,0,20,QhL),(16,0,20,QhA),(12,0,20,Qg0),(9,0,20,QgZ)])
   (by decide) (by decide)
   (by intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
       rcases ht with rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨by decide,by decide,(Qbz (by decide) 5 _ rfl).2⟩)
   (by decide) rfl A B
  simpa [QJ,hu,hk,ho,he,hz,mul_assoc,add_assoc] using h1
 have hl:QbM.map φ=Qc A B 21 QfF:=by
  have hp:QbM.map φ=Qg.map φ *
    (22*(Qe.map φ)^4*Qd.map φ+10*(Qe.map φ)^3*(Qd.map φ)^2 +
     16*(Qe.map φ)^2*(Qd.map φ)^3+12*Qe.map φ*(Qd.map φ)^4+9*(Qd.map φ)^5):=by
   rw [QbM,Qe4]
   change (∑ j:Fin 6,C (φ (QdT j))*Qg.map φ^(21 - 4*j.val)*Qf.map φ^(4*j.val))=_
   simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,QdT,Fin.val_zero,Fin.val_succ,
    Matrix.cons_val_zero,Matrix.cons_val_succ,map_zero,QfJ,zero_mul,zero_add,add_zero,Qe,Qd,map_pow]
   ring
  rw [hp,hf,hq]; exact QN A B 1 5 5 1 20 (1+Qb*1) Qgy QfF
 have hw:∀ j≤ 5,Qc U W j (Qej.getD j 0)=(U - W)^j:=by
  have hv:Qc U W 1 QgP=U - W:=(QfA 23 (by decide) (by decide)).symm
  have hA:=QbX (p:=23) (k:=3) (d1:=1) (b1:=QgP) (by decide) hv
   Qej 0 1 rfl (fun a rest heq=>by cases heq; simp [Qc])
  intro j hj; simpa using hA j (by simp [Qej]; omega)
 have hx:Qc U (U - W) 5 (Q1 1 3 QfF)=Qc U W 5 Qgz:=by
  rw [←Qem hw]
  refine QbV (p:=23) (k:=3) (d:=5) (res:=Qgz) (by decide) (by decide) ?_ (by decide) rfl U W
  have hy:(List.range 6).all (fun j=>decide (Qej.getD j 0 < Qb^(j+1)) && QG 23 3 (Qej.getD j 0))=true:=rfl
  intro t ht; simp only [Qba,List.mem_map,List.mem_range] at ht
  rcases ht with ⟨j,hj,rfl⟩
  have h1:=List.all_eq_true.mp hy j (List.mem_range.mpr hj)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h1
  exact ⟨by dsimp only; omega,h1.1,(Qbz (by decide) 3 _ h1.2).2⟩
 intro n hn
 have h1:=Qkl (p:=23) (d:=5) (k:=3) (r0:=1) (r:=1) (ab:=QfF)
  (by decide) (by decide) le_rfl (by decide) n (by omega)
 simp only [Nat.sub_self,pow_zero,one_mul,pow_one] at h1
 change φ (coeff n QbM)=0
 rw [←coeff_map,hl,h1,hx]
 have hs:QB 8 1 (B*Qc U W 5 Qgz) :=
  ((QcB.map φ).mul (Qna (k:=3) (12:ZMod 23) (by decide) (by decide) rfl)).of_mod rfl
 exact hs n (by omega)
def Qbd:List ℕ:=[1,Q4,QcQ,QcA,QcY,QdC,Qdo,QhW]
def QbG:List ℕ:=[1,Qbx,Qdz,QdI,Qdu,Qex,Qdl,QhI]
def Qbl:List ℕ :=
 [1,Qbq,QcL,Qn7,QlQ,Qnm,Qol,QmR,QnL,QlT,Qob,QmP,QnR,
  Qom,Qlw,QnE,Qm9,Qn1,Qno,Qny,QlD,QkQ,Qlh,QkF]
lemma Qjc :
  (∀ j < 8,Qc (Qy.map (Int.castRingHom (ZMod 19))) (Qp.map (Int.castRingHom (ZMod 19))) (4*j) (Qbd.getD j 0) =
      (Qe.map (Int.castRingHom (ZMod 19)))^j) ∧
  (∀ j < 8,Qc (Qy.map (Int.castRingHom (ZMod 19))) (Qp.map (Int.castRingHom (ZMod 19))) (4*j) (QbG.getD j 0) =
      (Qd.map (Int.castRingHom (ZMod 19)))^j):=by
 have ha:Qc (Qy.map (Int.castRingHom (ZMod 19))) (Qp.map (Int.castRingHom (ZMod 19))) 4 Q4 =
   Qe.map (Int.castRingHom (ZMod 19)):=(Qe9 19 (by decide) (by decide)).symm
 have hb:Qc (Qy.map (Int.castRingHom (ZMod 19))) (Qp.map (Int.castRingHom (ZMod 19))) 4 Qbx =
   Qd.map (Int.castRingHom (ZMod 19)):=(QfM 19 (by decide) (by decide)).symm
 have hd:=QbX (p:=19) (k:=5) (d1:=4) (b1:=Q4) (by decide) ha
  Qbd 0 1 rfl (fun a rest heq=>by cases heq; simp [Qc])
 have hc:=QbX (p:=19) (k:=5) (d1:=4) (b1:=Qbx) (by decide) hb
  QbG 0 1 rfl (fun a rest heq=>by cases heq; simp [Qc])
 exact ⟨fun j hj=>by simpa using hd j (by simpa [Qbd] using hj),
        fun j hj=>by simpa using hc j (by simpa [QbG] using hj)⟩
lemma QfV :
  ∀ j≤ 23,
    Qc (QR.map (Int.castRingHom (ZMod 19))) (Q0.map (Int.castRingHom (ZMod 19))) j (Qbl.getD j 0) =
     (QR.map (Int.castRingHom (ZMod 19)) - Q0.map (Int.castRingHom (ZMod 19)))^j ∧
    Qbl.getD j 0 < Qb^(j+1)∧ ∀ r,(Qbl.getD j 0 / Qb^r) % Qb < 19:=by
 have hb:Qc (QR.map (Int.castRingHom (ZMod 19))) (Q0.map (Int.castRingHom (ZMod 19))) 1 Qbq =
   QR.map (Int.castRingHom (ZMod 19)) - Q0.map (Int.castRingHom (ZMod 19)) :=
  (QfA 19 (by decide) (by decide)).symm
 have hd:=QbX (p:=19) (k:=5) (d1:=1) (b1:=Qbq) (by decide) hb
  Qbl 0 1 rfl (fun a rest heq=>by cases heq; simp [Qc])
 have hc:(List.range 24).all (fun j=>decide (Qbl.getD j 0 < Qb^(j+1)) && QG 19 5 (Qbl.getD j 0))=true:=rfl
 intro j hj
 have ha:=List.all_eq_true.mp hc j (List.mem_range.mpr (by omega))
 simp only [Bool.and_eq_true,decide_eq_true_eq] at ha
 exact ⟨by simpa using hd j (by simp [Qbl]; omega),ha.1,(Qbz (by decide) 5 _ ha.2).2⟩
open PowerSeries in
theorem Qgv :
  ∀ n:ℕ,n % 8=3→ ((coeff n QbT:ℤ):ZMod 19)=0:=by
 set φ:=Int.castRingHom (ZMod 19)
 set A:=Qy.map φ; set B:=Qp.map φ; set U:=QR.map φ; set W:=Q0.map φ
 rcases Qjc with ⟨ha,hb⟩
 have hc:Qe.map φ=Qc A B 4 Q4:=by simpa [Qbd] using (ha 1 (by decide)).symm
 have ho:(Qe.map φ)^2=Qc A B 8 QcQ:=by simpa [Qbd] using (ha 2 (by decide)).symm
 have hC:(Qe.map φ)^3=Qc A B 12 QcA:=by simpa [Qbd] using (ha 3 (by decide)).symm
 have hp:(Qe.map φ)^4=Qc A B 16 QcY:=by simpa [Qbd] using (ha 4 (by decide)).symm
 have hz:(Qe.map φ)^5=Qc A B 20 QdC:=by simpa [Qbd] using (ha 5 (by decide)).symm
 have hg:(Qe.map φ)^6=Qc A B 24 Qdo:=by simpa [Qbd] using (ha 6 (by decide)).symm
 have hy:(Qe.map φ)^7=Qc A B 28 QhW:=by simpa [Qbd] using (ha 7 (by decide)).symm
 have hd:Qd.map φ=Qc A B 4 Qbx:=by simpa [QbG] using (hb 1 (by decide)).symm
 have he:(Qd.map φ)^2=Qc A B 8 Qdz:=by simpa [QbG] using (hb 2 (by decide)).symm
 have hl:(Qd.map φ)^3=Qc A B 12 QdI:=by simpa [QbG] using (hb 3 (by decide)).symm
 have hx:(Qd.map φ)^4=Qc A B 16 Qdu:=by simpa [QbG] using (hb 4 (by decide)).symm
 have hF:(Qd.map φ)^5=Qc A B 20 Qex:=by simpa [QbG] using (hb 5 (by decide)).symm
 have hh:(Qd.map φ)^6=Qc A B 24 Qdl:=by simpa [QbG] using (hb 6 (by decide)).symm
 have hq:(Qd.map φ)^7=Qc A B 28 QhI:=by simpa [QbG] using (hb 7 (by decide)).symm
 have hk:(Qg.map φ)^3*Qe.map φ=Qc A B 7 QdS:=by rw [Qep 19,hc]; exact QN A B 2 3 3 3 4 Qcu Q4 QdS
 have hw:(Qg.map φ)^3*Qe.map φ*Qd.map φ=Qc A B 11 Qh1:=by rw [hk,hd]; exact QN A B 3 3 4 7 4 QdS Qbx Qh1
 have hD:(Qe.map φ)^6*Qd.map φ=Qc A B 28 Qf9:=by rw [hg,hd]; exact QN A B 5 3 5 24 4 Qdo Qbx Qf9
 have hr:(Qe.map φ)^5*(Qd.map φ)^2=Qc A B 28 Qh7:=by rw [hz,he]; exact QN A B 5 4 5 20 8 QdC Qdz Qh7
 have hA:(Qe.map φ)^4*(Qd.map φ)^3=Qc A B 28 QgH:=by rw [hp,hl]; exact QN A B 5 4 5 16 12 QcY QdI QgH
 have hf:(Qe.map φ)^3*(Qd.map φ)^4=Qc A B 28 Qh6:=by rw [hC,hx]; exact QN A B 4 5 5 12 16 QcA Qdu Qh6
 have hE:(Qe.map φ)^2*(Qd.map φ)^5=Qc A B 28 Qh8:=by rw [ho,hF]; exact QN A B 4 5 5 8 20 QcQ Qex Qh8
 have hi:Qe.map φ*(Qd.map φ)^6=Qc A B 28 Qik:=by rw [hc,hh]; exact QN A B 3 5 5 4 24 Q4 Qdl Qik
 have hu:13*(Qe.map φ)^7+6*(Qe.map φ)^6*Qd.map φ+16*(Qe.map φ)^5*(Qd.map φ)^2 +
   4*(Qe.map φ)^4*(Qd.map φ)^3+4*(Qe.map φ)^3*(Qd.map φ)^4 +
   15*(Qe.map φ)^2*(Qd.map φ)^5+3*Qe.map φ*(Qd.map φ)^6+15*(Qd.map φ)^7 =
   Qc A B 28 Qgg:=by
  have h1:=QbV (p:=19) (k:=5) (d:=28) (res:=Qgg)
   (ts:=[(13,0,28,QhW),(6,0,28,Qf9),(16,0,28,Qh7),(4,0,28,QgH),(4,0,28,Qh6),(15,0,28,Qh8),(3,0,28,Qik),(15,0,28,QhI)])
   (by decide) (by decide)
   (by intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
       rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨by decide,by decide,(Qbz (by decide) 5 _ rfl).2⟩)
   (by decide) rfl A B
  simpa [QJ,hy,hD,hr,hA,hf,hE,hi,hq,mul_assoc,add_assoc] using h1
 have hs:QbT.map φ=Qc A B 39 QfQ:=by
  have hB:QbT.map φ=((Qg.map φ)^3*Qe.map φ*Qd.map φ) *
    (13*(Qe.map φ)^7+6*(Qe.map φ)^6*Qd.map φ+16*(Qe.map φ)^5*(Qd.map φ)^2 +
     4*(Qe.map φ)^4*(Qd.map φ)^3+4*(Qe.map φ)^3*(Qd.map φ)^4 +
     15*(Qe.map φ)^2*(Qd.map φ)^5+3*Qe.map φ*(Qd.map φ)^6+15*(Qd.map φ)^7):=by
   rw [QbT,Qe4]
   change (∑ j:Fin 10,C (φ (Qd4 j))*Qg.map φ^(39 - 4*j.val)*Qf.map φ^(4*j.val))=_
   simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Qd4,Fin.val_zero,Fin.val_succ,
    Matrix.cons_val_zero,Matrix.cons_val_succ,map_zero,QfJ,zero_mul,zero_add,add_zero,Qe,Qd,map_pow]
   ring
  rw [hB,hw,hu]; exact QN A B 4 5 6 11 28 Qh1 Qgg QfQ
 have hm:Qc U (U - W) 9 (Q1 3 4 QfQ)=Qc U W 9 Qhb:=by
  rw [←Qem (vTab:=Qbl) (fun j hj=>(QfV j (by omega)).1)]
  refine QbV (p:=19) (k:=4) (d:=9) (res:=Qhb) (by decide) (by decide) ?_ (by decide) rfl U W
  intro t ht; simp only [Qba,List.mem_map,List.mem_range] at ht
  rcases ht with ⟨j,hj,rfl⟩
  have hv:=QfV j (by omega)
  exact ⟨by dsimp only; omega,hv.2.1,hv.2.2⟩
 intro n hn
 have h:=Qgp (p:=19) (d:=9) (k:=4) (ab:=QfQ) (p3:=Qhb)
  (10:ZMod 19) (by decide) (by decide) rfl hm n hn
 rw [←hs,coeff_map] at h; exact h
def Qb9:List (ℕ × ℕ × ℕ):=[(0,0,6),(2,1,5),(1,2,5),(0,3,6)]
def QcH:List (ℕ × ℕ × ℕ):=[(0,1,6),(0,4,1),(1,3,1),(2,2,6)]
def QcJ:List (ℕ × ℕ × ℕ):=[(0,1,1),(0,4,1),(1,0,5),(1,3,1),(2,2,6)]
def QgD:QC:=Qca 7 3 Qb9 [[],[(2,1)],[(1,6)],[(0,1)]]
def QD:QC:=Q5 7 Qfk Qev
def Qcf:List ℕ:=[1,Qdk,QkE,QlE]
def QeV:ℕ:=1+Qb*(4+Qb*(6+Qb*(4+Qb*1)))
def QeM:ℕ:=1+Qb*(3+Qb*(6+Qb*(3+Qb*1)))
def Qdn:List ℕ:=[1,QeV,Qe8,Qhf,QkR,QlP,Qg9,Qig]
def QcS:List ℕ:=[1,QeM,Qgr,Qlc,Qhp,QgY,Qf8,QhH]
def Qf3:ℕ:=1+Qb*6
def Qce:List ℕ:=[1,Qf3,Qk7,QlR,Ql9,Qlu,Ql8,QnF,Qm6,Qoa,Qmm,Qk4]
lemma Qon:QS 7 3 4 Qb9 QcH QcJ QgD=Qgu:=rfl
lemma Qln:QS 7 3 4 Qb9 QcH QcJ Qgu=QhN:=rfl
lemma Qld:QS 7 3 4 Qb9 QcH QcJ QhN=Qev:=rfl
lemma Qmg:QS 7 3 4 Qb9 QcH QcJ Qev=Qgi:=rfl
lemma QlS:QS 7 3 4 Qb9 QcH QcJ Qgi=QgR:=rfl
lemma Qlq:QS 7 3 4 Qb9 QcH QcJ QgR=Qfk:=rfl
lemma Qm7:Qfb 4 QD=true:=rfl
lemma Qmv:Qet 3 11 Qcf.length 0 (Qbo 4 QD)=true:=rfl
lemma QlV:((QbY 3 11 Qcf (Qbo 4 QD)).map fun t=>t.1).sum*7 < Qb:=by decide
lemma QkN:Q6 7 4 (Qbm (QbY 3 11 Qcf (Qbo 4 QD))) Qdr=true:=rfl
lemma Qmi:(QbY 3 11 Qcf (Qbo 4 QD)).all
  (fun t=>decide (t.2.1+t.2.2.1≤ 11∧ t.2.2.2 < Qb^(t.2.2.1+1)) && QG 7 4 t.2.2.2)=true:=rfl
lemma QkP:Qbi 7 4 3 Qdk 0 Qcf=true:=rfl
lemma QlM:Qbi 7 5 4 QeV 0 Qdn=true:=rfl
lemma QnD:Qbi 7 5 4 QeM 0 QcS=true:=rfl
lemma Qhk:Qbi 7 4 1 Qf3 0 Qce=true:=rfl
lemma Qnx:(List.range 12).all (fun j=>decide (Qce.getD j 0 < Qb^(j+1)) && QG 7 4 (Qce.getD j 0))=true:=rfl
lemma QnZ:Q6 7 4 (Qbm (Qba (Q1 3 4 Qd1) 11 Qce)) QeG=true:=rfl
lemma Qmz:((Qba (Q1 3 4 Qd1) 11 Qce).map fun t=>t.1).sum*7 < Qb:=by decide
lemma Qm1:Qcg 7 11 4 0 QeG=true:=rfl
section
open UpperHalfPlane hiding I
open Complex Filter Topology ModularForm
open scoped MatrixGroups Topology Pointwise Manifold Real
open PowerSeries in
lemma Qj9 {f:ℍ→ ℂ} {F:PowerSeries ℤ} (hf:Qu f F) :
  Qu (Derivative.normalizedDerivOfComplex f) (Qj F):=by
 intro z
 have ht:0 < z.im / 2:=half_pos z.im_pos
 let U:Set ℂ:={w | z.im / 2 < w.im}
 have hU:IsOpen U:=isOpen_lt continuous_const Complex.continuous_im
 have hg:(z:ℂ)∈ U:=show z.im / 2 < (z:ℂ).im by
  rw [UpperHalfPlane.coe_im]; linarith [z.im_pos]
 let Fn:ℕ→ ℂ→ ℂ:=fun n w=>((coeff n F:ℤ):ℂ)*cexp (2*π*I*n*w)
 let z':ℍ:=⟨((z.im / 2:ℝ):ℂ)*I,by simpa using ht⟩
 have hd:=hasSum_deriv_of_summable_norm (F:=Fn) (z:=(z:ℂ)) (hf.summable_norm z')
  (fun n=>by simp only [Fn]; fun_prop) hU
  (fun n w hw=>by
    simp only [Fn,norm_mul,Qif]
    have he:(z':ℂ).im=z.im / 2:=by simp [z']
    rw [he]
    have hb:z.im / 2 < w.im:=hw
    gcongr ‖_‖*Real.exp ?_
    nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le (Nat.cast_nonneg n:(0:ℝ)≤ n))
     (sub_nonneg.2 hb.le)]) hg
 have hc:(fun w=>∑' n,Fn n w) =ᶠ[𝓝 (z:ℂ)] (f ∘ ofComplex):=by
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.2] with w hw
  simp only [Function.comp_apply,ofComplex_apply_of_im_pos hw]
  exact (hf ⟨w,hw⟩).tsum_eq
 rw [hc.deriv_eq] at hd
 have h2:(2*π*I:ℂ)≠ 0:=by simp [Real.pi_ne_zero,I_ne_zero]
 refine (hd.mul_left (2*π*I)⁻¹).congr_fun fun n=>?_
 have ha:=((((hasDerivAt_id (z:ℂ)).const_mul (2*π*I*n)).cexp).const_mul
  ((coeff n F:ℤ):ℂ))
 simp only [id,mul_one] at ha
 rw [show deriv (Fn n) (z:ℂ)=_ from ha.deriv,Qb5]
 push_cast
 field_simp
lemma Qz.nd {f:ℍ→ ℂ} {w:ℝ} (hm:MDiff f) (hb:Qz f w) :
  Qz (Derivative.normalizedDerivOfComplex f) (w+2):=by
 obtain ⟨C,N,hC,hb⟩:=hb
 refine ⟨C*2^(N+1),N+1,by positivity,fun z=>?_⟩
 have hy:=z.im_pos
 have hc:∀ w∈ Metric.closedBall (z:ℂ) (z.im / 2),z.im / 2≤ w.im:=fun w hw=>by
  rw [Metric.mem_closedBall,dist_eq_norm] at hw
  have:=abs_le.1 ((Complex.abs_im_le_norm (w - z)).trans hw)
  simp only [Complex.sub_im,UpperHalfPlane.coe_im] at this
  linarith [this.1]
 have hf:Metric.closedBall (z:ℂ) (z.im / 2) ⊆ {w:ℂ | 0 < w.im}:=fun w hw =>
  show 0 < w.im by linarith [hc w hw]
 have hd:DiffContOnCl ℂ (f ∘ ofComplex) (Metric.ball (z:ℂ) (z.im / 2)) :=
  (UpperHalfPlane.mdifferentiable_iff.1 hm).diffContOnCl_ball hf
 have hS:∀ w∈ Metric.sphere (z:ℂ) (z.im / 2),
   ‖(f ∘ ofComplex) w‖ ≤ C*2^N*(1+z.im⁻¹)^N:=by
  intro w hw
  have he:=hc w (Metric.sphere_subset_closedBall hw)
  have ha:0 < w.im:=by linarith
  simp only [Function.comp_apply,ofComplex_apply_of_im_pos ha]
  refine (hb ⟨w,ha⟩).trans ?_
  rw [mul_assoc,←mul_pow]
  have hg:(w.im)⁻¹≤ 2*z.im⁻¹:=by
   have:=inv_anti₀ (by positivity) he
   rwa [inv_div,div_eq_mul_inv] at this
  have h0:0≤ 1+(w.im)⁻¹:=by positivity
  gcongr
  show 1+(w.im)⁻¹≤ 2*(1+z.im⁻¹)
  nlinarith [inv_pos.2 hy]
 have hD:=Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) hd hS
 have hn:‖Derivative.normalizedDerivOfComplex f z‖ ≤ ‖deriv (f ∘ ofComplex) (z:ℂ)‖:=by
  show ‖(2*π*I)⁻¹*deriv (f ∘ ofComplex) (z:ℂ)‖ ≤ _
  rw [norm_mul,norm_inv]
  have h2:‖(2*π*I:ℂ)‖=2*π:=by simp [abs_of_pos Real.pi_pos]
  rw [h2]
  calc (2*π)⁻¹*‖deriv (f ∘ ofComplex) (z:ℂ)‖ ≤ 1*‖deriv (f ∘ ofComplex) (z:ℂ)‖:=by
        gcongr; exact inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
   _=_:=one_mul _
 refine hn.trans (hD.trans ?_)
 rw [div_le_iff₀ (by positivity)]
 have h1:1≤ (1+z.im⁻¹)*z.im:=by rw [add_mul,inv_mul_cancel₀ hy.ne']; nlinarith
 calc C*2^N*(1+z.im⁻¹)^N=C*2^N*(1+z.im⁻¹)^N*1:=(mul_one _).symm
  _≤ C*2^N*(1+z.im⁻¹)^N*((1+z.im⁻¹)*z.im):=by gcongr
  _=_:=by ring
def QhM:ℍ→ ℂ:=Derivative.normalizedDerivOfComplex fun z=>Qm z^4
def Qhg:ℍ→ ℂ:=Derivative.normalizedDerivOfComplex fun z=>Qn z^4
def Qdw (z:ℍ):ℂ :=
 Qm z^4*Qhg z - Qn z^4*QhM z+Qm z^4*Qn z^4*(Qm z^4 - Qn z^4)
open PowerSeries CongruenceSubgroup in
theorem QkJ:Qe*Qj Qd - Qd*Qj Qe = -(Qe*Qd*(Qe - Qd)):=by
 have he:MDiff (fun z=>Qm z^4):=Qid
 have hd:MDiff (fun z=>Qn z^4):=Qg7
 have hs:∀ γ:SL(2,ℤ),γ∈ Gamma0 4→ Qdw ∣[(6:ℤ)] γ=Qdw:=by
  intro γ hγ
  have hp:(fun z=>Qm z^4) ∣[(2:ℤ)] γ=fun z=>Qm z^4:=Qhc _ ⟨γ,hγ,rfl⟩
  have hr:(fun z=>Qn z^4) ∣[(2:ℤ)] γ=fun z=>Qn z^4:=Qgb _ ⟨γ,hγ,rfl⟩
  ext z
  have h1:=congrFun hp z
  have h2:=congrFun hr z
  have h3:=congrFun (Derivative.normalizedDerivOfComplex_SL_slash (k:=2) he (γ:=γ)) z
  have h4:=congrFun (Derivative.normalizedDerivOfComplex_SL_slash (k:=2) hd (γ:=γ)) z
  rw [hp] at h3; rw [hr] at h4
  simp only [ModularForm.SL_slash_apply,Pi.sub_apply,Int.reduceAdd,zpow_neg,zpow_ofNat,←inv_pow]
   at h1 h2 h3 h4 ⊢
  simp only [Qdw,QhM,Qhg]
  set i:=(denom γ z)⁻¹
  set A:=Qm (γ • z)^4
  set B:=Qn (γ • z)^4
  set X:=Qm z^4
  set Y:=Qn z^4
  set DA:=Derivative.normalizedDerivOfComplex (fun z=>Qm z^4) (γ • z)
  set DB:=Derivative.normalizedDerivOfComplex (fun z=>Qn z^4) (γ • z)
  linear_combination (DB*i^4+(A*i^2+X)*(B*i^2) - (B*i^2)^2)*h1
   + (-(DA*i^4)+X^2 - X*(B*i^2+Y))*h2+Y*h3 - X*h4
 have hu:MDiff Qdw:=by
  have hl:=Derivative.normalizedDerivOfComplex_mdifferentiable he
  have ho:=Derivative.normalizedDerivOfComplex_mdifferentiable hd
  exact ((he.mul ho).sub (hd.mul hl)).add ((he.mul hd).mul (he.sub hd))
 have hA:Qz Qdw 6:=by
  have hX:Qz (fun z=>Qm z^4) 0:=QdA.pow 4
  have hY:Qz (fun z=>Qn z^4) 0:=Qdb.pow 4
  have hl:Qz QhM 0:=hX.nd he
  have ho:Qz Qhg 0:=hY.nd hd
  have h:=((hX.mul ho).add ((hY.mul hl).const_mul (-1))).add
   ((hX.mul hY).mul (hX.add (hY.const_mul (-1))))
  obtain ⟨C,N,hC,h⟩:=h
  exact ⟨C,N,hC,fun z=>by convert h z using 2; simp only [Qdw]; ring⟩
 let Wf:ModularForm (Gamma0 4) 6 :=
  { toFun:=Qdw
    slash_action_eq':=fun γ hγ=>by
     obtain ⟨g,hg,rfl⟩:=Subgroup.mem_map.mp hγ
     exact hs g hg
    holo':=hu
    bdd_at_cusps':=fun hc=>QfO (by norm_num) hs hu hA hc }
 set fPS:PowerSeries ℤ:=Qe*Qj Qd - Qd*Qj Qe+Qe*Qd*(Qe - Qd) with ht
 have hq:Qu Wf fPS:=by
  have hf:Qu (fun z=>Qm z^4) Qe:=Qci.pow 4
  have hh:Qu (fun z=>Qn z^4) Qd:=Qcv.pow 4
  exact ((hf.mul (Qj9 hh)).sub (hh.mul (Qj9 hf))).add
   ((hf.mul hh).mul (hf.sub hh))
 have h0:∀ n≤ 6 / 2,coeff n fPS=0:=by
  intro n hn
  have hX:=Qd7.1
  have hY:=Qd7.2
  let xc:ℕ→ ℤ:=fun k=>match k with | 0=>1 | 1=>8 | 2=>24 | _=>32
  let yc:ℕ→ ℤ:=fun k=>match k with | 0=>1 | 1 => -8 | 2=>24 | _ => -32
  have hx:∀ i≤ 3,coeff i Qe=xc i:=fun i hi=>by
   interval_cases i <;> simp [xc,hX]
  have hy:∀ i≤ 3,coeff i Qd=yc i:=fun i hi=>by
   interval_cases i <;> simp [yc,hY]
  have hv:∀ i≤ 3,coeff i (Qj Qe)=(i:ℤ)*xc i:=fun i hi=>by
   rw [Qb5,hx i hi]
  have hw:∀ i≤ 3,coeff i (Qj Qd)=(i:ℤ)*yc i:=fun i hi=>by
   rw [Qb5,hy i hi]
  have hB:∀ i≤ 3,coeff i (Qe - Qd)=xc i - yc i:=fun i hi=>by
   rw [map_sub,hx i hi,hy i hi]
  have hm:∀ (a b:PowerSeries ℤ) (fa fb:ℕ→ ℤ),
    (∀ i≤ 3,coeff i a=fa i)→ (∀ i≤ 3,coeff i b=fb i) →
    ∀ k≤ 3,coeff k (a*b)=Qbe fa fb k:=by
   intro a b fa fb ha hb k hk
   rw [Qee,Qbe,Qfs]
   refine Finset.sum_congr rfl fun i hi=>?_
   have hE:i≤ k:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
   rw [ha i (by omega),hb (k - i) (by omega)]
  have hj:n≤ 3:=by omega
  rw [ht,map_add,map_sub,hm _ _ _ _ hx hw n hj,hm _ _ _ _ hy hv n hj,
   hm _ _ _ _ (hm _ _ _ _ hx hy) hB n hj]
  interval_cases n <;> decide
 have hD:=QbZ 6 ⟨3,rfl⟩ Wf fPS hq h0
 have hz:fPS=0:=ext fun n=>by rw [hD n,map_zero]
 rw [ht] at hz
 linear_combination hz
lemma Qcs {R:Type*} [CommRing R] (f:PowerSeries R) (n:ℕ) :
  Qj (f^n)=n*f^(n - 1)*Qj f:=by
 induction n with
 | zero=>simp [QdM]
 | succ n ih =>
   rw [pow_succ,Qc6,ih]
   rcases n with _ | n
   · simp
   · simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]; ring
open PowerSeries in
lemma QiW {R:Type*} [CommRing R] (n:ℕ) [n.AtLeastTwo] :
  Qj (no_index (OfNat.ofNat n:PowerSeries R))=0:=by
 rw [←map_ofNat (C (R:=R)) n,←mul_one (C _),QjT,QdM,
  mul_zero]
lemma Qi0 {R:Type*} [CommRing R] [IsDomain R] {t3 t4 X Y PX PY:PowerSeries R}
  (d:PowerSeries R) (h3:t3≠ 0) (h4:t4≠ 0) (hX:X=t3^4) (hY:Y=t4^4)
  (hJ:X*Qj Y - Y*Qj X = -(X*Y*(X - Y)))
  (hP:PX*Qj X+PY*Qj Y=0) (hE:X*PX+Y*PY=d) :
  4*d*Qj t3=PY*Y*(X - Y)*t3∧ 4*d*Qj t4 = -(PX*X*(X - Y))*t4:=by
 have hp:∀ t:PowerSeries R,Qj (t^4)=4*t^3*Qj t:=fun t=>by
  rw [Qcs]; norm_num
 subst hX hY
 rw [hp,hp] at hJ hP
 constructor
 · refine mul_left_cancel₀ (pow_ne_zero 3 h3) ?_
   linear_combination (-(4*t3^3*Qj t3))*hE+t3^4*hP - PY*hJ
 · refine mul_left_cancel₀ (pow_ne_zero 3 h4) ?_
   linear_combination (-(4*t4^3*Qj t4))*hE+t4^4*hP+PX*hJ
lemma Qi9 (p:ℕ) :
  Qe.map (Int.castRingHom (ZMod p))*Qj (Qd.map (Int.castRingHom (ZMod p))) -
   Qd.map (Int.castRingHom (ZMod p))*Qj (Qe.map (Int.castRingHom (ZMod p))) =
   -(Qe.map (Int.castRingHom (ZMod p))*Qd.map (Int.castRingHom (ZMod p)) *
     (Qe.map (Int.castRingHom (ZMod p)) - Qd.map (Int.castRingHom (ZMod p)))):=by
 have:=congrArg (PowerSeries.map (Int.castRingHom (ZMod p))) QkJ
 simpa only [map_sub,map_mul,map_neg,QkA] using this
open PowerSeries in
lemma Qfg {p:ℕ} [Fact p.Prime] {f:PowerSeries ℤ} (h:coeff 0 f=1) :
  f.map (Int.castRingHom (ZMod p))≠ 0:=fun h0=>by
 have:=congrArg (coeff 0) h0
 rw [coeff_map,h,map_one,map_zero] at this
 exact one_ne_zero this
end
set_option maxHeartbeats 1600000 in
open PowerSeries Finset in
theorem Qgh
  (hoverp:QA*Qf=1)
  (hE4:QZ=16*Qe^2 - 16*Qe*Qd+Qd^2)
  (hE6:QK = -64*Qe^3+96*Qe^2*Qd - 30*Qe*Qd^2 - Qd^3)
  (hE6_7:∀ n:ℕ,((coeff n QK:ℤ):ZMod 7)=if n=0 then 1 else 0)
  :
  ∀ n:ℕ,n % 8=3→ jacobiSym (n:ℤ) 7=1→ 7∣ Qcd (2^4*n):=by
 have:Fact (Nat.Prime 7):=⟨by decide⟩
 set φ:=Int.castRingHom (ZMod 7)
 set t3:=Qg.map φ; set t4:=Qf.map φ; set X:=Qe.map φ; set Y:=Qd.map φ
 set A:=Qy.map φ; set B:=Qp.map φ; set U:=QR.map φ; set W:=Q0.map φ
 set E4:=QZ.map φ; set E6:=QK.map φ
 have ha:(7:PowerSeries (ZMod 7))=0:=QfC 7
 have hQ:E6=1:=by ext n; simpa [E6,φ,coeff_one] using hE6_7 n
 have h9:E4=2*X^2+5*X*Y+Y^2:=by
  have h:=congrArg (PowerSeries.map φ) hE4
  simp only [map_add,map_sub,map_mul,map_pow,map_ofNat] at h
  change E4=16*X^2 - 16*X*Y+Y^2 at h
  rw [h]; linear_combination (2*X^2 - 3*X*Y)*ha
 have hD:E6=6*X^3+5*X^2*Y+5*X*Y^2+6*Y^3:=by
  have h:=congrArg (PowerSeries.map φ) hE6
  simp only [map_add,map_sub,map_neg,map_mul,map_pow,map_ofNat] at h
  change E6 = -64*X^3+96*X^2*Y - 30*X*Y^2 - Y^3 at h
  rw [h]; linear_combination (-10*X^3+13*X^2*Y - 5*X*Y^2 - Y^3)*ha
 have hc:6*X^3+5*X^2*Y+5*X*Y^2+6*Y^3=1:=hD.symm.trans hQ
 have h3:Qc X Y 3 Qdk=1:=by
  rw [←hc,Qc,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_one]
  have d0:(Qdk / Qb^0) % Qb=6:=rfl
  have d1:(Qdk / Qb^1) % Qb=5:=rfl
  have d2:(Qdk / Qb^2) % Qb=5:=rfl
  have d3:(Qdk / Qb^3) % Qb=6:=rfl
  rw [d0,d1,d2,d3]; norm_num
 have h5:∀ k < Qcf.length,Qc X Y (3*k) (Qcf.getD k 0)=1:=by
  have hq:=QbX (p:=7) (k:=4) (d1:=3) (b1:=Qdk) (by decide) h3
   Qcf 0 1 QkP (fun a rest heq=>by cases heq; simp [Qc])
  intro k hk; simpa using hq k hk
 have hx:X^3=Qbs X Y Qb9:=by
  simp only [Qb9,Qbs,pow_zero,pow_one,mul_one,add_zero,Nat.cast_ofNat]
  linear_combination 6*hc - (5*X^3+5*X^2*Y+5*X*Y^2+6*Y^3)*ha
 have hP:=congrArg Qj hc
 simp only [Qfw,Qc6,Qcs,QiW,QdM,zero_mul,zero_add,
  Nat.cast_ofNat] at hP
 obtain ⟨h1,h2⟩:=Qi0 (t3:=t3) (t4:=t4) (X:=X) (Y:=Y)
  (PX:=(18)*X^2+(10)*X*Y+(5)*Y^2) (PY:=(5)*X^2+(10)*X*Y+(18)*Y^2) 3
  (Qfg (by simp [Qg])) (Qfg (by simp [Qf]))
  (by simp [X,Qe,t3]) (by simp [Y,Qd,t4]) (Qi9 7) (by linear_combination hP)
  (by linear_combination 3*hc)
 have hh:Qj t3=Qbs X Y QcH*t3:=by
  simp only [QcH,Qbs,pow_zero,pow_one,mul_one,add_zero,Nat.cast_ofNat,Nat.cast_one]
  linear_combination 3*h1 - 5*Qj t3*ha+((6)*Y)*t3*hc
   + ((-3)*X^3*Y+(-3)*X^2*Y^2+(-1)*X*Y^3+(-13)*Y^4)*t3*ha
 have ho:Qj t4=Qbs X Y QcJ*t4:=by
  simp only [QcJ,Qbs,pow_zero,pow_one,mul_one,add_zero,Nat.cast_ofNat,Nat.cast_one]
  linear_combination 3*h2 - 5*Qj t4*ha+((5)*X+(1)*Y)*t4*hc
   + ((-12)*X^4+(-1)*X^3*Y+(-3)*X^2*Y^2+(-3)*X*Y^3+(-1)*Y^4)*t4*ha
 rcases Qkd 7 with ⟨yi,hl⟩
 change yi*Y=1 at hl
 have hI:(Ql 16 QA).map φ=t3^3*yi^4*Qq X Y QgD:=by
  have hU:=congrArg (fun z=>z*yi^4) (Qot hoverp)
  simp only [map_mul,map_pow,map_add,map_sub] at hU
  change (Ql 16 QA).map φ*Y^4*yi^4=t3^7*(X^2 - X*Y+Y^2)*yi^4 at hU
  have hp:Y^4*yi^4=1:=by rw [←mul_pow,mul_comm,hl,one_pow]
  rw [mul_assoc,hp,mul_one] at hU
  rw [hU,QgD,(Qhn (by decide) hx (by decide) _).2]
  simp only [Qq,Qi,pow_zero,pow_one,mul_zero,add_zero,zero_add,
   Nat.cast_one,Nat.cast_ofNat,one_mul]
  rw [show X=t3^4 by simp [X,Qe,t3]]; linear_combination -(t3^11*Y*yi^4)*ha
 have hb:∀ P Q,QS 7 3 4 Qb9 QcH QcJ P=Q →
   Qj (t3^3*yi^4*Qq X Y P)=t3^3*yi^4*Qq X Y Q:=by
  intro P Q h8; rw [←h8]
  exact QjH (by decide) (by decide) (by simp [X,Qe,t3]) (by simp [Y,Qd,t4])
   hl hh ho hx (by decide) P
 have hW:Qj ((Ql 16 QA).map φ)=t3^3*yi^4*Qq X Y Qgu:=by rw [hI]; exact hb _ _ Qon
 have hC:Qj^[2] ((Ql 16 QA).map φ)=t3^3*yi^4*Qq X Y QhN:=by
  rw [show Qj^[2] ((Ql 16 QA).map φ)=Qj (Qj ((Ql 16 QA).map φ)) from rfl,hW]; exact hb _ _ Qln
 have hu:Qj^[3] ((Ql 16 QA).map φ)=t3^3*yi^4*Qq X Y Qev:=by
  rw [Function.iterate_succ_apply',hC]; exact hb _ _ Qld
 have hY:Qj^[4] ((Ql 16 QA).map φ)=t3^3*yi^4*Qq X Y Qgi:=by
  rw [Function.iterate_succ_apply',hu]; exact hb _ _ Qmg
 have hO:Qj^[5] ((Ql 16 QA).map φ)=t3^3*yi^4*Qq X Y QgR:=by
  rw [Function.iterate_succ_apply',hY]; exact hb _ _ QlS
 have hR:Qj^[6] ((Ql 16 QA).map φ)=t3^3*yi^4*Qq X Y Qfk:=by
  rw [Function.iterate_succ_apply',hO]; exact hb _ _ Qlq
 have hS:Qj^[6] ((Ql 16 QA).map φ)+Qj^[3] ((Ql 16 QA).map φ) =
   t3^3*Qc X Y 11 Qdr:=by
  rw [hR,hu,←mul_add,←Qc9,show Q5 7 Qfk Qev=QD from rfl,Qj6 X Y 4 QD Qm7]
  have hp:yi^4*Y^4=1:=by rw [←mul_pow,hl,one_pow]
  rw [show t3^3*yi^4*(Y^4*Qq X Y (Qbo 4 QD))=t3^3*Qq X Y (Qbo 4 QD) by
      calc t3^3*yi^4*(Y^4*Qq X Y (Qbo 4 QD))
        = t3^3*(yi^4*Y^4)*Qq X Y (Qbo 4 QD):=by ring
       _=t3^3*Qq X Y (Qbo 4 QD):=by rw [hp,mul_one]]
  refine congrArg (t3^3*·) ?_
  have he:=Qiz h5 0 (Qbo 4 QD) Qmv
  simp only [pow_zero,one_mul] at he
  rw [←he]
  refine QbV (p:=7) (k:=4) (d:=11) (res:=Qdr) (by decide) (by decide) ?_ QlV QkN X Y
  intro t ht
  have h1:=List.all_eq_true.mp Qmi t ht
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h1
  exact ⟨h1.1.1,h1.1.2,(Qbz (by decide) 4 _ h1.2).2⟩
 have hw:X=Qc A B 4 QeV:=Qe9 7 (by decide) (by decide)
 have hy:Y=Qc A B 4 QeM:=QfM 7 (by decide) (by decide)
 have hg:=QbX (p:=7) (k:=5) (d1:=4) (b1:=QeV) (by decide) hw.symm
  Qdn 0 1 QlM (fun a rest heq=>by cases heq; simp [Qc])
 have hf:=QbX (p:=7) (k:=5) (d1:=4) (b1:=QeM) (by decide) hy.symm
  QcS 0 1 QnD (fun a rest heq=>by cases heq; simp [Qc])
 have hs:X^2=Qc A B 8 Qe8:=by simpa [Qdn] using (hg 2 (by decide)).symm
 have hX:X^3=Qc A B 12 Qhf:=by simpa [Qdn] using (hg 3 (by decide)).symm
 have hE:X^6=Qc A B 24 Qg9:=by simpa [Qdn] using (hg 6 (by decide)).symm
 have hT:X^7=Qc A B 28 Qig:=by simpa [Qdn] using (hg 7 (by decide)).symm
 have hB:Y^2=Qc A B 8 Qgr:=by simpa [QcS] using (hf 2 (by decide)).symm
 have hV:Y^4=Qc A B 16 Qhp:=by simpa [QcS] using (hf 4 (by decide)).symm
 have h6:Y^5=Qc A B 20 QgY:=by simpa [QcS] using (hf 5 (by decide)).symm
 have hF:Y^6=Qc A B 24 Qf8:=by simpa [QcS] using (hf 6 (by decide)).symm
 have hH:Y^7=Qc A B 28 QhH:=by simpa [QcS] using (hf 7 (by decide)).symm
 have hm:t3^3*X^2=Qc A B 11 Qgk:=by rw [Qep 7,hs]; exact QN A B 2 4 4 3 8 Qcu Qe8 Qgk
 have hM:t3^3*X^2*Y^2=Qc A B 19 Qgs:=by rw [hm,hB]; exact QN A B 4 4 5 11 8 Qgk Qgr Qgs
 have hN:X^6*Y=Qc A B 28 Qgf:=by rw [hE,hy]; exact QN A B 5 3 5 24 4 Qg9 QeM Qgf
 have hA:X^3*Y^4=Qc A B 28 Qie:=by rw [hX,hV]; exact QN A B 4 5 5 12 16 Qhf Qhp Qie
 have hL:X^2*Y^5=Qc A B 28 Qg6:=by rw [hs,h6]; exact QN A B 4 5 5 8 20 Qe8 QgY Qg6
 have h4:X*Y^6=Qc A B 28 QhJ:=by rw [hw,hF]; exact QN A B 3 5 5 4 24 QeV Qf8 QhJ
 have hK:5*X^7+1*(X^6*Y)+6*(X^3*Y^4)+2*(X^2*Y^5)+4*(X*Y^6)+3*Y^7=Qc A B 28 Qge:=by
  have h1:=QbV (p:=7) (k:=5) (d:=28) (res:=Qge)
   (ts:=[(5,0,28,Qig),(1,0,28,Qgf),(6,0,28,Qie),(2,0,28,Qg6),(4,0,28,QhJ),(3,0,28,QhH)])
   (by decide) (by decide)
   (by intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
       rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide,by decide,(Qbz (by decide) 5 _ rfl).2⟩)
   (by decide) rfl A B
  simpa [QJ,hT,hN,hA,hL,h4,hH,add_assoc] using h1
 have hZ:t3^3*Qc X Y 11 Qdr=Qc A B 47 Qd1:=by
  have hG:t3^3*Qc X Y 11 Qdr=(t3^3*X^2*Y^2) *
    (5*X^7+1*(X^6*Y)+6*(X^3*Y^4)+2*(X^2*Y^5)+4*(X*Y^6)+3*Y^7):=by
   simp only [Qc,sum_range_succ,sum_range_one]
   have hd:∀ i < 12,(Qdr / Qb^i) % Qb=([0,0,5,1,0,0,6,2,4,3,0,0]:List ℕ).getD i 0:=by
    have:(List.range 12).all (fun i=>(Qdr / Qb^i) % Qb == ([0,0,5,1,0,0,6,2,4,3,0,0]:List ℕ).getD i 0)=true:=rfl
    intro i hi; exact beq_iff_eq.mp (List.all_eq_true.mp this i (List.mem_range.mpr hi))
   rw [hd 0 (by decide),hd 1 (by decide),hd 2 (by decide),hd 3 (by decide),hd 4 (by decide),
       hd 5 (by decide),hd 6 (by decide),hd 7 (by decide),hd 8 (by decide),hd 9 (by decide),
       hd 10 (by decide),hd 11 (by decide)]
   simp only [List.getD_cons_zero,List.getD_cons_succ]; norm_num; ring
  rw [hG,hM,hK]; exact QN A B 5 5 6 19 28 Qgs Qge Qd1
 have h0:∀ j≤ 11,Qc U W j (Qce.getD j 0)=(U - W)^j:=by
  have h1:Qc U W 1 Qf3=U - W:=(QfA 7 (by decide) (by decide)).symm
  have hq:=QbX (p:=7) (k:=4) (d1:=1) (b1:=Qf3) (by decide) h1
   Qce 0 1 Qhk (fun a rest heq=>by cases heq; simp [Qc])
  intro j hj; simpa using hq j (by simp [Qce]; omega)
 have hJ:Qc U (U - W) 11 (Q1 3 4 Qd1)=Qc U W 11 QeG:=by
  rw [←Qem h0]
  refine QbV (p:=7) (k:=4) (d:=11) (res:=QeG) (by decide) (by decide) ?_ Qmz QnZ U W
  intro t ht; simp only [Qba,List.mem_map,List.mem_range] at ht
  rcases ht with ⟨j,hj,rfl⟩
  have h1:=List.all_eq_true.mp Qnx j (List.mem_range.mpr hj)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h1
  exact ⟨by dsimp only; omega,h1.1,(Qbz (by decide) 4 _ h1.2).2⟩
 intro n hn hj
 have hv:=Qgp (p:=7) (d:=11) (k:=4) (ab:=Qd1) (p3:=QeG)
  (4:ZMod 7) (by rfl) (by decide) Qm1 hJ n hn
 rw [←hZ,←hS,map_add,Qff,Qff,coeff_map,QbU] at hv
 have hr:=QjC 7 n hj
 rw [show (6:ℕ)=2*(7 / 2) from rfl,show (3:ℕ)=7 / 2 from rfl,hr.2,hr.1] at hv
 have hz:((coeff (16*n) QA:ℤ):ZMod 7)=0:=by
  have h7:(2:ZMod 7)*((coeff (16*n) QA:ℤ):ZMod 7)=0:=by linear_combination hv
  have:=congrArg (fun z=>(4:ZMod 7)*z) h7
  simp only [mul_zero,←mul_assoc] at this; rwa [show (4:ZMod 7)*2=1 by rfl,one_mul] at this
 exact (ZMod.natCast_eq_zero_iff _ 7).mp (by simpa [QA] using hz)
def Q8:List (ℕ × ℕ × ℕ) :=
 [(0,0,18),(8,1,14),(7,2,15),(6,3,12),(5,4,8),
  (4,5,8),(3,6,12),(2,7,15),(1,8,14),(0,9,18)]
def Qbr:List (ℕ × ℕ × ℕ) :=
 [(0,1,7),(0,10,12),(1,9,10),(2,8,15),(3,7,4),
  (4,6,4),(5,5,16),(6,4,13),(7,3,6),(8,2,8)]
def Qbt:List (ℕ × ℕ × ℕ) :=
 [(0,1,12),(0,10,12),(1,0,14),(1,9,10),(2,8,15),
  (3,7,4),(4,6,4),(5,5,16),(6,4,13),(7,3,6),(8,2,8)]
def Qcr:List ℕ :=
 [1,QcT,Qk6,QmD,Qm3,Qk2,Qok,QkT,QlA,QnU,QkO]
def QcU:List ℕ:=[Qcu,QdS,Qgo,Qhu,Qhd,Qgm]
def QdG:List ℕ:=[Qgm,QhY,QgI,Qhz,Qgl,QgL]
def QiS:QC:=Q5 19 (QS 19 9 1 Q8 Qbr Qbt [[(0,1)]])
 (Qca 19 9 Q8 [[],[],[],[],[],[],[(4,13)],[(3,7)],[],[(1,17)]])
def Qbb:QC:=Q5 19 QfZ Qew
def QX (v q:ℕ):ℕ :=
 if q < 4 then (v / Qb^(19*q)) % Qb^19 else v / Qb^76
open Finset in
lemma Qj3 {p:ℕ} (u w:PowerSeries (ZMod p)) (v:ℕ) :
  Qc u w 99 v =
   ∑ q∈ range 5,u^(19*(4 - q))*w^(19*q)*Qc u w 23 (QX v q):=by
 have hK:0 < Qb:=by decide
 have hf:∀ q < 5,∀ j < 24,
   ((QX v q / Qb^j) % Qb) =
     if q < 4∧ 19≤ j then 0 else (v / Qb^(19*q+j)) % Qb:=by
  intro q hq j hj
  unfold QX
  split_ifs with he hn
  · have hl:(v / Qb^(19*q)) % Qb^19 < Qb^j :=
     lt_of_lt_of_le (Nat.mod_lt _ (pow_pos hK 19)) (Nat.pow_le_pow_right (by decide) hn.2)
    rw [Nat.div_eq_of_lt hl]; simp
  · have ho:j < 19:=by omega
    have hk:Qb^(j+1)∣ Qb^19:=pow_dvd_pow Qb ho
    rcases hk with ⟨t,ht⟩
    rw [pow_add,←Nat.div_div_eq_div_mul]
    set a:=v / Qb^(19*q)
    have ha:a=a % Qb^19+Qb^19*(a / Qb^19):=(Nat.mod_add_div a _).symm
    have hmul:Qb^19*(a / Qb^19)=Qb^j*(Qb*(t*(a / Qb^19))):=by
     rw [ht,pow_succ]; ring
    conv_rhs=>rw [ha,hmul]
    rw [Nat.add_mul_div_left _ _ (pow_pos hK j),Nat.add_mul_mod_self_left]
  · omega
  · have hg:q=4:=by omega
    subst hg; rw [pow_add,←Nat.div_div_eq_div_mul]
 rw [Qc]
 have hh:∀ q∈ range 5,
   u^(19*(4 - q))*w^(19*q)*Qc u w 23 (QX v q) =
   ∑ i∈ (range 100).filter (fun i=>(if q < 4 then 19*q≤ i∧ i < 19*q+19 else 76≤ i)),
     (((v / Qb^i) % Qb:ℕ):PowerSeries (ZMod p))*u^(99 - i)*w^i:=by
  intro q hq; have hd:=mem_range.mp hq
  rw [Qc,mul_sum]
  rw [←sum_filter_of_ne (p:=fun j=>¬ (q < 4∧ 19≤ j))]
  · refine sum_nbij (fun j=>19*q+j) ?_ ?_ ?_ ?_
    · intro j hj; simp only [mem_filter,mem_range] at hj ⊢; split_ifs <;> omega
    · intro j1 _ j2 _ h; dsimp only at h; omega
    · intro i hi; simp only [mem_coe,mem_filter,mem_range] at hi
      refine ⟨i - 19*q,?_,by dsimp only; split_ifs at hi <;> omega⟩
      simp only [mem_coe,mem_filter,mem_range]; split_ifs at hi <;> omega
    · intro j hj; simp only [mem_filter,mem_range] at hj
      rw [hf q hd j hj.1,if_neg hj.2]
      have h1:99 - (19*q+j)=19*(4 - q)+(23 - j):=by omega
      rw [h1,pow_add,pow_add]; ring
  · intro j hj hc; by_contra h
    rw [hf q hd j (mem_range.mp hj),if_pos h] at hc; simp at hc
 have hm:range 100=(range 5).biUnion
   (fun q=>(range 100).filter (fun i=>if q < 4 then 19*q≤ i∧ i < 19*q+19 else 76≤ i)):=by
  ext i; simp only [mem_biUnion,mem_range,mem_filter]
  constructor
  · intro hi
    by_cases hp:i < 76
    · exact ⟨i / 19,by omega,hi,by rw [if_pos (by omega)]; omega⟩
    · exact ⟨4,by decide,hi,by rw [if_neg (by decide)]; omega⟩
  · rintro ⟨_,_,hi,_⟩; exact hi
 rw [sum_congr rfl hh,←sum_biUnion,←hm]
 intro q1 h1 q2 h2 hc; dsimp only [Function.onFun]; rw [disjoint_left]; intro i ha hb
 simp only [mem_filter] at ha hb
 have hs:=mem_range.mp h1; have hr:=mem_range.mp h2
 split_ifs at ha hb <;> omega
def Qb2 (ch r:ℕ):List (ℕ × ℕ × ℕ × ℕ) :=
 (List.range 6).map fun j=>((ch / Qb^(6*r+j)) % Qb,0,23,QdG.getD j 0)
def QdF:List (ℕ × ℕ × ℕ × ℕ) :=
 let mk:List (ℕ × ℕ)→ ℕ→ List (ℕ × ℕ × ℕ × ℕ):=fun sp ch =>
  sp.map fun (k,c)=>let rk:=(3+k) % 4; (c,(19*k+rk - 3) / 4,23,Q1 rk 5 ch)
 mk QdV QeP ++ mk Qd5 QeC ++ mk QdX QeO ++ mk Qd9 QeI ++ mk QdJ Qes
def QeW:List (ℕ × ℕ × ℕ × ℕ) :=
 let mk:List (ℕ × ℕ)→ ℕ→ List (ℕ × ℕ × ℕ × ℕ):=fun sp ch=>sp.map fun (k,c)=>(c,19*k,23,ch)
 mk Qiv Qgt ++ mk QjU Qfj ++ mk QiD QfE ++ mk Qjm QeE ++ mk QjO Qey
lemma QbH:QS 19 9 1 Q8 Qbr Qbt QiS=Qgx:=rfl
lemma QoI:QS 19 9 1 Q8 Qbr Qbt Qgx=Qhs:=rfl
lemma Qoq:QS 19 9 1 Q8 Qbr Qbt Qhs=QgV:=rfl
lemma Ql6:QS 19 9 1 Q8 Qbr Qbt QgV=QgK:=rfl
lemma QmC:QS 19 9 1 Q8 Qbr Qbt QgK=Qg2:=rfl
lemma QmH:QS 19 9 1 Q8 Qbr Qbt Qg2=QgE:=rfl
lemma Qlt:QS 19 9 1 Q8 Qbr Qbt QgE=Qgc:=rfl
lemma Qmk:QS 19 9 1 Q8 Qbr Qbt Qgc=Qh9:=rfl
lemma Qnh:QS 19 9 1 Q8 Qbr Qbt Qh9=Qew:=rfl
lemma QoC:QS 19 9 1 Q8 Qbr Qbt Qew=Qhl:=rfl
lemma QkY:QS 19 9 1 Q8 Qbr Qbt Qhl=Qgw:=rfl
lemma Qlr:QS 19 9 1 Q8 Qbr Qbt Qgw=QhS:=rfl
lemma QnT:QS 19 9 1 Q8 Qbr Qbt QhS=QhQ:=rfl
lemma Ql2:QS 19 9 1 Q8 Qbr Qbt QhQ=QhC:=rfl
lemma Qou:QS 19 9 1 Q8 Qbr Qbt QhC=Qh5:=rfl
lemma QlN:QS 19 9 1 Q8 Qbr Qbt Qh5=Qg1:=rfl
lemma Qnr:QS 19 9 1 Q8 Qbr Qbt Qg1=QhT:=rfl
lemma Qlf:QS 19 9 1 Q8 Qbr Qbt QhT=QfZ:=rfl
lemma QlW:Qbi 19 7 9 QcT 0 Qcr=true:=rfl
lemma Qkz:Qfb 1 Qbb=true:=rfl
lemma QlH:Qet 9 99 Qcr.length 0 (Qbo 1 Qbb)=true:=rfl
lemma QnY:((QbY 9 99 Qcr (Qbo 1 Qbb)).map fun t=>t.1).sum*19 < Qb:=by decide
lemma QlC:Q6 19 7 (Qbm (QbY 9 99 Qcr (Qbo 1 Qbb))) QbN=true:=rfl
lemma QkZ:(QbY 9 99 Qcr (Qbo 1 Qbb)).all
  (fun t=>decide (t.2.1+t.2.2.1≤ 99∧ t.2.2.2 < Qb^(t.2.2.1+1)) && QG 19 7 t.2.2.2)=true:=rfl
lemma Qm5:Qbi 19 5 4 Q4 3 QcU=true:=rfl
lemma QmT:(List.range 6).all (fun j=>decide (QdG.getD j 0 < Qb^24) && QG 19 5 (QdG.getD j 0))=true:=rfl
def QdH (ch s0 s1 s2 s3 res:ℕ):Bool :=
 Q6 19 5 (Qbm (Qb2 ch 0)) s0 && Q6 19 5 (Qbm (Qb2 ch 1)) s1 &&
 Q6 19 5 (Qbm (Qb2 ch 2)) s2 && Q6 19 5 (Qbm (Qb2 ch 3)) s3 &&
 decide (((Qb2 ch 0).map fun t=>t.1).sum*19 < Qb∧ ((Qb2 ch 1).map fun t=>t.1).sum*19 < Qb ∧
  ((Qb2 ch 2).map fun t=>t.1).sum*19 < Qb∧ ((Qb2 ch 3).map fun t=>t.1).sum*19 < Qb ∧
  s0 < Qb^24∧ s1 < Qb^24∧ s2 < Qb^24∧ s3 < Qb^24) &&
 QG 19 5 s0 && QG 19 5 s1 && QG 19 5 s2 && QG 19 5 s3 &&
 Q6 19 7 (Qfx*s0+Qe3*s1+QfX*s2+Qfc*s3) res
lemma Qod:QdH (QX QbN 0) QjA QiC QjE QiO QeP=true:=rfl
lemma QkV:QdH (QX QbN 1) Qio Qi8 Qin Qki QeC=true:=rfl
lemma Qmj:QdH (QX QbN 2) QiK Qjw Qjs QiA QeO=true:=rfl
lemma QnG:QdH (QX QbN 3) Qka QjR Qit Qjo QeI=true:=rfl
lemma Qm4:QdH (QX QbN 4) Qke Qi3 QiF Qjb Qes=true:=rfl
lemma QmI:Q6 19 5 (Qbm (Qba (QX Qby 0) 23 Qbl)) Qgt=true:=rfl
lemma QlX:Q6 19 5 (Qbm (Qba (QX Qby 1) 23 Qbl)) Qfj=true:=rfl
lemma Qoy:Q6 19 5 (Qbm (Qba (QX Qby 2) 23 Qbl)) QfE=true:=rfl
lemma QmM:Q6 19 5 (Qbm (Qba (QX Qby 3) 23 Qbl)) QeE=true:=rfl
lemma QmN:Q6 19 5 (Qbm (Qba (QX Qby 4) 23 Qbl)) Qey=true:=rfl
lemma QnH:((Qba (QX Qby 0) 23 Qbl).map fun t=>t.1).sum*19 < Qb:=by decide
lemma QlY:((Qba (QX Qby 1) 23 Qbl).map fun t=>t.1).sum*19 < Qb:=by decide
lemma Qla:((Qba (QX Qby 2) 23 Qbl).map fun t=>t.1).sum*19 < Qb:=by decide
lemma Qnk:((Qba (QX Qby 3) 23 Qbl).map fun t=>t.1).sum*19 < Qb:=by decide
lemma Qmo:((Qba (QX Qby 4) 23 Qbl).map fun t=>t.1).sum*19 < Qb:=by decide
lemma QkK:Q6 19 7 (Qbm QdF) Qby=true:=rfl
lemma QmX:(QdF.map fun t=>t.1).sum*19 < Qb:=by decide
lemma Qmw:QdF.all (fun t=>decide (t.2.1+t.2.2.1≤ 99∧ t.2.2.2 < Qb^(t.2.2.1+1)) && QG 19 5 t.2.2.2)=true:=rfl
lemma Qmp:Q6 19 7 (Qbm QeW) QeT=true:=rfl
lemma Qmc:(QeW.map fun t=>t.1).sum*19 < Qb:=by decide
lemma QlG:QeW.all (fun t=>decide (t.2.1+t.2.2.1≤ 99∧ t.2.2.2 < Qb^(t.2.2.1+1)) && QG 19 5 t.2.2.2)=true:=rfl
lemma QnV:Qcg 19 99 7 0 QeT=true:=rfl
lemma QmV {p:ℕ} (u w:PowerSeries (ZMod p)) (d c sh di v:ℕ) (ts:List (ℕ × ℕ × ℕ × ℕ)) :
  QJ u w d ((c,sh,di,v) :: ts) =
   (c:PowerSeries (ZMod p))*u^(d - di - sh)*w^sh*Qc u w di v+QJ u w d ts:=by
 simp only [QJ,List.map_cons,List.sum_cons]
lemma Qku {p:ℕ} (u w:PowerSeries (ZMod p)) (d:ℕ) (a b:List (ℕ × ℕ × ℕ × ℕ)) :
  QJ u w d (a ++ b)=QJ u w d a+QJ u w d b:=by
 simp only [QJ,List.map_append,List.sum_append]
set_option maxHeartbeats 40000000 in
open PowerSeries Finset in
theorem QhZ
    (hoverp:QA*Qf=1)
    (hE4:QZ=16*Qe^2 - 16*Qe*Qd+Qd^2)
    (hE6:QK = -64*Qe^3+96*Qe^2*Qd - 30*Qe*Qd^2 - Qd^3)
    (hE18_19:∀ n:ℕ,((coeff n (8*QZ^3*QK+12*QK^3):ℤ):ZMod 19)=if n=0 then 1 else 0)
    :
    ∀ n:ℕ,n % 8=3→ jacobiSym (n:ℤ) 19=1 →
      ((n:ZMod 19)*(Qcd (4*n):ZMod 19))=((coeff n Q7:ℤ):ZMod 19):=by
  have:Fact (Nat.Prime 19):=⟨by decide⟩
  have hbt:CharP (PowerSeries (ZMod 19)) 19:=Qkc 19
  set φ:=Int.castRingHom (ZMod 19)
  set t3:=Qg.map φ; set t4:=Qf.map φ; set X:=Qe.map φ; set Y:=Qd.map φ
  set A:=Qy.map φ; set B:=Qp.map φ; set U:=QR.map φ; set W:=Q0.map φ; set V:=U - W
  set E4:=QZ.map φ; set E6:=QK.map φ
  have hf:(19:PowerSeries (ZMod 19))=0:=QfC 19
  have haN:E4=16*X^2+3*X*Y+Y^2:=by
    have h:=congrArg (PowerSeries.map φ) hE4
    simp only [map_add,map_sub,map_mul,map_pow,map_ofNat] at h
    change E4=16*X^2 - 16*X*Y+Y^2 at h
    rw [h]; linear_combination -(X*Y)*hf
  have haI:E6=12*X^3+X^2*Y+8*X*Y^2+18*Y^3:=by
    have h:=congrArg (PowerSeries.map φ) hE6
    simp only [map_add,map_sub,map_neg,map_mul,map_pow,map_ofNat] at h
    change E6 = -64*X^3+96*X^2*Y - 30*X*Y^2 - Y^3 at h
    rw [h]; linear_combination (-4*X^3+5*X^2*Y - 2*X*Y^2 - Y^3)*hf
  have hO:8*E4^3*E6+12*E6^3=1:=by
    have h:8*E4^3*E6+12*E6^3=(8*QZ^3*QK+12*QK^3).map φ:=by
      simp only [map_add,map_mul,map_pow,map_ofNat] <;> rfl
    rw [h]; ext n; rw [coeff_map,coeff_one]; exact hE18_19 n
  have han:Qc X Y 9 QcT =
      18*X^9+14*X^8*Y+15*X^7*Y^2+12*X^6*Y^3 +
      8*X^5*Y^4+8*X^4*Y^5+12*X^3*Y^6+15*X^2*Y^7 +
      14*X*Y^8+18*Y^9:=by
    have hd:∀ i < 10,(QcT / Qb^i) % Qb=([18,14,15,12,8,8,12,15,14,18]:List ℕ).getD i 0:=by
      have:(List.range 10).all (fun i=>(QcT / Qb^i) % Qb == ([18,14,15,12,8,8,12,15,14,18]:List ℕ).getD i 0)=true:=rfl
      intro i hi; exact beq_iff_eq.mp (List.all_eq_true.mp this i (List.mem_range.mpr hi))
    rw [Qc,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,
        sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,
        sum_range_succ,sum_range_one]
    rw [hd 0 (by decide),hd 1 (by decide),hd 2 (by decide),hd 3 (by decide),hd 4 (by decide),
        hd 5 (by decide),hd 6 (by decide),hd 7 (by decide),hd 8 (by decide),hd 9 (by decide)]
    simp only [List.getD_cons_zero,List.getD_cons_succ]; norm_num
  have ho:18*X^9+14*X^8*Y+15*X^7*Y^2+12*X^6*Y^3 +
      8*X^5*Y^4+8*X^4*Y^5+12*X^3*Y^6+15*X^2*Y^7 +
      14*X*Y^8+18*Y^9=1:=by
    rw [←hO,haN,haI]
    linear_combination ((-21786)*X^9+(-13638)*X^8*Y+(-23035)*X^7*Y^2+(-46176)*X^6*Y^3 +
      (-24304)*X^5*Y^4+(-16936)*X^4*Y^5+(-10884)*X^3*Y^6+(-3395)*X^2*Y^7 +
      (-4982)*X*Y^8+(-3690)*Y^9)*hf
  have haC:Qc X Y 9 QcT=1:=han.trans ho
  have hT:X^9=Qbs X Y Q8:=by
    simp only [Q8,Qbs,pow_zero,pow_one,mul_one,add_zero,Nat.cast_ofNat]
    linear_combination 18*ho -
      (17*X^9+14*X^8*Y+15*X^7*Y^2+12*X^6*Y^3 +
       8*X^5*Y^4+8*X^4*Y^5+12*X^3*Y^6+15*X^2*Y^7 +
       14*X*Y^8+18*Y^9)*hf
  have hP:=congrArg Qj ho
  simp only [Qfw,Qc6,Qcs,QiW,QdM,zero_mul,zero_add,
    Nat.cast_ofNat] at hP
  obtain ⟨h1,h2⟩:=Qi0 (t3:=t3) (t4:=t4) (X:=X) (Y:=Y)
    (PX:=(162)*X^8+(112)*X^7*Y+(105)*X^6*Y^2+(72)*X^5*Y^3+(40)*X^4*Y^4+(32)*X^3*Y^5+(36)*X^2*Y^6+(30)*X*Y^7+(14)*Y^8) (PY:=(14)*X^8+(30)*X^7*Y+(36)*X^6*Y^2+(32)*X^5*Y^3+(40)*X^4*Y^4+(72)*X^3*Y^5+(105)*X^2*Y^6+(112)*X*Y^7+(162)*Y^8) 9
    (Qfg (by simp [Qg])) (Qfg (by simp [Qf]))
    (by simp [X,Qe,t3]) (by simp [Y,Qd,t4]) (Qi9 19) (by linear_combination hP)
    (by linear_combination 9*ho)
  have hac:Qj t3=Qbs X Y Qbr*t3:=by
    simp only [Qbr,Qbs,pow_zero,pow_one,mul_one,add_zero,Nat.cast_ofNat,Nat.cast_one]
    linear_combination 9*h1 - 17*Qj t3*hf+((7)*Y)*t3*ho
      + ((2)*X^8*Y^2+(-3)*X^7*Y^3+(-7)*X^6*Y^4+(12)*X^4*Y^6+(11)*X^3*Y^7+(-3)*X^2*Y^8+(18)*X*Y^9+(-84)*Y^10)*t3*hf
  have hau:Qj t4=Qbs X Y Qbt*t4:=by
    simp only [Qbt,Qbs,pow_zero,pow_one,mul_one,add_zero,Nat.cast_ofNat,Nat.cast_one]
    linear_combination 9*h2 - 17*Qj t4*hf+((14)*X+(12)*Y)*t4*ho
      + ((-90)*X^10+(2)*X^9*Y+(-17)*X^8*Y^2+(-3)*X^7*Y^3+(1)*X^6*Y^4+(-8)*X^5*Y^5+(-16)*X^4*Y^6+(-16)*X^3*Y^7+(-13)*X^2*Y^8+(-16)*X*Y^9+(-12)*Y^10)*t4*hf
  rcases Qkd 19 with ⟨yi,hC⟩
  change yi*Y=1 at hC
  have hb:∀ P Q,QS 19 9 1 Q8 Qbr Qbt P=Q →
      Qj (t3^3*yi^1*Qq X Y P)=t3^3*yi^1*Qq X Y Q:=by
    intro P Q hbs; rw [←hbs]
    exact QjH (by decide) (by decide) (by simp [X,Qe,t3]) (by simp [Y,Qd,t4])
      hC hac hau hT (by decide) P
  have haZ:(Ql 4 QA).map φ=t3^3*yi^1*Qq X Y [[(0,1)]]:=by
    have hU:=congrArg (fun z=>z*yi) (congrArg (PowerSeries.map φ) (QjF hoverp))
    simp only [map_mul,map_pow] at hU
    change (Ql 4 QA).map φ*Y*yi=t3^3*yi at hU
    rw [mul_assoc,show Y*yi=1 by rw [mul_comm,hC],mul_one] at hU
    rw [hU]; simp [Qq,Qi]
  set D:PowerSeries (ZMod 19):=Qj ((Ql 4 QA).map φ) - Q7.map φ
  have haj:D=t3^3*yi^1*Qq X Y QiS:=by
    have hav:Qj ((Ql 4 QA).map φ) =
        t3^3*yi^1*Qq X Y (QS 19 9 1 Q8 Qbr Qbt [[(0,1)]]):=by
      rw [haZ]; exact hb _ _ rfl
    have hbm : -(Q7.map φ)=t3^3*yi^1*Qq X Y
        (Qca 19 9 Q8 [[],[],[],[],[],[],[(4,13)],[(3,7)],[],[(1,17)]]):=by
      rw [(Qhn (by decide) hT (by decide) _).2]
      simp only [Qq,Qi,pow_one,mul_zero,add_zero,zero_add,Nat.cast_ofNat]
      rw [Q7,Qe4]
      change -(∑ j:Fin 10,C (φ (Qdx j))*t3^(39 - 4*j.val)*t4^(4*j.val))=_
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Qdx,Fin.val_zero,Fin.val_succ,
        Matrix.cons_val_zero,Matrix.cons_val_succ,map_zero,QfJ,zero_mul,add_zero,pow_zero,mul_one]
      simp only [Nat.reduceMul,Nat.reduceSub,Nat.reduceAdd,pow_zero,mul_one,zero_add]
      have e2:(yi*Y)*(-(2*t3^39+12*t3^31*t4^8+6*t3^27*t4^12)) =
          t3^3*yi*(X^6*(13*Y^4+X*(7*Y^3+X*(X*(17*Y))))):=by
        rw [show X=t3^4 by simp [X,Qe,t3],show Y=t4^4 by simp [Y,Qd,t4]]
        linear_combination -(yi*t3^3*(t3^36*t4^4+t3^28*t4^12+t3^24*t4^16))*hf
      rw [hC,one_mul] at e2
      linear_combination e2
    rw [show D=Qj ((Ql 4 QA).map φ)+(-(Q7.map φ)) by ring,hav,hbm,←mul_add,←Qc9]
    rfl
  have h1:Qj^[1] D=t3^3*yi^1*Qq X Y Qgx:=by rw [Function.iterate_one,haj]; exact hb _ _ QbH
  have h2:Qj^[2] D=t3^3*yi^1*Qq X Y Qhs:=by rw [Function.iterate_succ_apply',h1]; exact hb _ _ QoI
  have h3:Qj^[3] D=t3^3*yi^1*Qq X Y QgV:=by rw [Function.iterate_succ_apply',h2]; exact hb _ _ Qoq
  have h4:Qj^[4] D=t3^3*yi^1*Qq X Y QgK:=by rw [Function.iterate_succ_apply',h3]; exact hb _ _ Ql6
  have h5:Qj^[5] D=t3^3*yi^1*Qq X Y Qg2:=by rw [Function.iterate_succ_apply',h4]; exact hb _ _ QmC
  have h6:Qj^[6] D=t3^3*yi^1*Qq X Y QgE:=by rw [Function.iterate_succ_apply',h5]; exact hb _ _ QmH
  have h7:Qj^[7] D=t3^3*yi^1*Qq X Y Qgc:=by rw [Function.iterate_succ_apply',h6]; exact hb _ _ Qlt
  have h8:Qj^[8] D=t3^3*yi^1*Qq X Y Qh9:=by rw [Function.iterate_succ_apply',h7]; exact hb _ _ Qmk
  have h9:Qj^[9] D=t3^3*yi^1*Qq X Y Qew:=by rw [Function.iterate_succ_apply',h8]; exact hb _ _ Qnh
  have ha1:Qj^[10] D=t3^3*yi^1*Qq X Y Qhl:=by rw [Function.iterate_succ_apply',h9]; exact hb _ _ QoC
  have haM:Qj^[11] D=t3^3*yi^1*Qq X Y Qgw:=by rw [Function.iterate_succ_apply',ha1]; exact hb _ _ QkY
  have had:Qj^[12] D=t3^3*yi^1*Qq X Y QhS:=by rw [Function.iterate_succ_apply',haM]; exact hb _ _ Qlr
  have hbi:Qj^[13] D=t3^3*yi^1*Qq X Y QhQ:=by rw [Function.iterate_succ_apply',had]; exact hb _ _ QnT
  have hay:Qj^[14] D=t3^3*yi^1*Qq X Y QhC:=by rw [Function.iterate_succ_apply',hbi]; exact hb _ _ Ql2
  have hag:Qj^[15] D=t3^3*yi^1*Qq X Y Qh5:=by rw [Function.iterate_succ_apply',hay]; exact hb _ _ Qou
  have hap:Qj^[16] D=t3^3*yi^1*Qq X Y Qg1:=by rw [Function.iterate_succ_apply',hag]; exact hb _ _ QlN
  have hba:Qj^[17] D=t3^3*yi^1*Qq X Y QhT:=by rw [Function.iterate_succ_apply',hap]; exact hb _ _ Qnr
  have haJ:Qj^[18] D=t3^3*yi^1*Qq X Y QfZ:=by rw [Function.iterate_succ_apply',hba]; exact hb _ _ Qlf
  have har:∀ k < Qcr.length,Qc X Y (9*k) (Qcr.getD k 0)=1:=by
    have hao:=QbX (p:=19) (k:=7) (d1:=9) (b1:=QcT) (by decide) haC
      Qcr 0 1 QlW (fun a rest heq=>by cases heq; simp [Qc])
    intro k hk; simpa using hao k hk
  have hN:Qj^[18] D+Qj^[9] D=t3^3*Qc X Y 99 QbN:=by
    rw [haJ,h9,←mul_add,←Qc9,show Q5 19 QfZ Qew=Qbb from rfl,Qj6 X Y 1 Qbb Qkz]
    rw [show t3^3*yi^1*(Y^1*Qq X Y (Qbo 1 Qbb))=t3^3*Qq X Y (Qbo 1 Qbb) by
        calc t3^3*yi^1*(Y^1*Qq X Y (Qbo 1 Qbb))
            = t3^3*(yi*Y)*Qq X Y (Qbo 1 Qbb):=by ring
          _=t3^3*Qq X Y (Qbo 1 Qbb):=by rw [hC,mul_one]]
    refine congrArg (t3^3*·) ?_
    have hc:=Qiz har 0 (Qbo 1 Qbb) QlH
    simp only [pow_zero,one_mul] at hc; rw [←hc]
    refine QbV (p:=19) (k:=7) (d:=99) (res:=QbN) (by decide) (by decide) ?_ QnY QlC X Y
    intro t ht; have h:=List.all_eq_true.mp QkZ t ht; simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨h.1.1,h.1.2,(Qbz (by decide) 7 _ h.2).2⟩
  rcases Qjc with ⟨hq,hh⟩
  have he:X=Qc A B 4 Q4:=by simpa [Qbd] using (hq 1 (by decide)).symm
  have hw:X^6=Qc A B 24 Qdo:=by simpa [Qbd] using (hq 6 (by decide)).symm
  have hg:Y=Qc A B 4 Qbx:=by simpa [QbG] using (hh 1 (by decide)).symm
  have hL:Y^2=Qc A B 8 Qdz:=by simpa [QbG] using (hh 2 (by decide)).symm
  have hI:Y^3=Qc A B 12 QdI:=by simpa [QbG] using (hh 3 (by decide)).symm
  have hR:Y^4=Qc A B 16 Qdu:=by simpa [QbG] using (hh 4 (by decide)).symm
  have hbo:Y^5=Qc A B 20 Qex:=by simpa [QbG] using (hh 5 (by decide)).symm
  have hQ:Y^6=Qc A B 24 Qdl:=by simpa [QbG] using (hh 6 (by decide)).symm
  have hF:X^12=Qc A B 48 QfN:=by rw [show (12:ℕ)=6+6 by rfl,pow_add,hw]; exact QN A B 5 5 6 24 24 Qdo Qdo QfN
  have hY:Y^12=Qc A B 48 Qfl:=by rw [show (12:ℕ)=6+6 by rfl,pow_add,hQ]; exact QN A B 5 5 6 24 24 Qdl Qdl Qfl
  have ham:X^18=Qc A B 72 Qfx:=by rw [show (18:ℕ)=12+6 by rfl,pow_add,hF,hw]; exact QN A B 6 5 7 48 24 QfN Qdo Qfx
  have haE:Y^18=Qc A B 72 Qfc:=by rw [show (18:ℕ)=12+6 by rfl,pow_add,hY,hQ]; exact QN A B 6 5 7 48 24 Qfl Qdl Qfc
  have haR:X^12*Y^6=Qc A B 72 Qe3:=by rw [hF,hQ]; exact QN A B 6 5 7 48 24 QfN Qdl Qe3
  have haP:X^6*Y^12=Qc A B 72 QfX:=by rw [hw,hY]; exact QN A B 5 6 7 24 48 Qdo Qfl QfX
  have hy:=QbX (p:=19) (k:=5) (d1:=4) (b1:=Q4) (by decide) he.symm
    QcU 3 (t3^3) Qm5 (fun a rest heq=>by cases heq; exact (Qep 19).symm)
  have ha5:t3^3*X=Qc A B 7 QdS:=by simpa [QcU] using (hy 1 (by decide)).symm
  have haz:t3^3*X^2=Qc A B 11 Qgo:=by simpa [QcU] using (hy 2 (by decide)).symm
  have hak:t3^3*X^3=Qc A B 15 Qhu:=by simpa [QcU] using (hy 3 (by decide)).symm
  have haU:t3^3*X^4=Qc A B 19 Qhd:=by simpa [QcU] using (hy 4 (by decide)).symm
  have haV:t3^3*X^5=Qc A B 23 Qgm:=by simpa [QcU] using (hy 5 (by decide)).symm
  have haL:t3^3*X^4*Y=Qc A B 23 QhY:=by rw [haU,hg]; exact QN A B 5 3 5 19 4 Qhd Qbx QhY
  have hbc:t3^3*X^3*Y^2=Qc A B 23 QgI:=by rw [hak,hL]; exact QN A B 4 4 5 15 8 Qhu Qdz QgI
  have hbb:t3^3*X^2*Y^3=Qc A B 23 Qhz:=by rw [haz,hI]; exact QN A B 4 4 5 11 12 Qgo QdI Qhz
  have ha7:t3^3*X*Y^4=Qc A B 23 Qgl:=by rw [ha5,hR]; exact QN A B 3 5 5 7 16 QdS Qdu Qgl
  have hbe:t3^3*Y^5=Qc A B 23 QgL:=by rw [Qep 19,hbo]; exact QN A B 2 5 5 3 20 Qcu Qex QgL
  have hS:∀ j < 6,Qc A B 23 (QdG.getD j 0)=t3^3*X^(5 - j)*Y^j ∧
      QdG.getD j 0 < Qb^24∧ ∀ r,(QdG.getD j 0 / Qb^r) % Qb < 19:=by
    intro j hj; have h:=List.all_eq_true.mp QmT j (List.mem_range.mpr hj)
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    refine ⟨?_,h.1,(Qbz (by decide) 5 _ h.2).2⟩
    interval_cases j <;> simp only [QdG,List.getD_cons_zero,List.getD_cons_succ]
    · simpa using haV.symm
    · simpa using haL.symm
    · simpa using hbc.symm
    · simpa using hbb.symm
    · simpa using ha7.symm
    · simpa using hbe.symm
  have evalChunk:∀ (ch s0 s1 s2 s3 res:ℕ),QdH ch s0 s1 s2 s3 res=true →
      t3^3*Qc X Y 23 ch=Qc A B 95 res:=by
    intro ch s0 s1 s2 s3 res hV
    simp only [QdH,Bool.and_eq_true,decide_eq_true_eq] at hV
    rcases hV with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,⟨b0,b1,b2,b3,l0,l1,l2,l3⟩⟩,d0⟩,d1⟩,d2⟩,d3⟩,hbh⟩
    have hl:∀ r < 4,∀ sr,Q6 19 5 (Qbm (Qb2 ch r)) sr=true →
        ((Qb2 ch r).map fun t=>t.1).sum*19 < Qb →
        ∑ j∈ range 6,(((ch / Qb^(6*r+j)) % Qb:ℕ):PowerSeries (ZMod 19)) *
          (t3^3*X^(5 - j)*Y^j)=Qc A B 23 sr:=by
      intro r _ sr haw hbl
      have hB:=QbV (p:=19) (k:=5) (d:=23) (res:=sr) (ts:=Qb2 ch r)
        (by decide) (by decide)
        (by intro t ht; simp only [Qb2,List.mem_map,List.mem_range] at ht
            rcases ht with ⟨j,hj,rfl⟩; have hv:=hS j hj; exact ⟨by simp,hv.2.1,hv.2.2⟩)
        hbl haw A B
      rw [←hB]; simp only [QJ,Qb2,List.map_map]; rw [Qib]
      refine sum_congr rfl fun j hj=>?_
      simp only [Function.comp_apply,Nat.sub_self,Nat.sub_zero,pow_zero,mul_one,
        (hS j (mem_range.mp hj)).1]
    have ha0:t3^3*Qc X Y 23 ch =
        X^18*Qc A B 23 s0+(X^12*Y^6)*Qc A B 23 s1 +
        (X^6*Y^12)*Qc A B 23 s2+Y^18*Qc A B 23 s3:=by
      rw [←hl 0 (by decide) s0 h0 b0,←hl 1 (by decide) s1 h1 b1,
          ←hl 2 (by decide) s2 h2 b2,←hl 3 (by decide) s3 h3 b3]
      simp only [Qc,mul_sum]
      have haT:range 24 =
          (range 6).image (fun j=>6*0+j) ∪ (range 6).image (fun j=>6*1+j) ∪
          (range 6).image (fun j=>6*2+j) ∪ (range 6).image (fun j=>6*3+j):=by decide
      rw [haT,sum_union (by decide),sum_union (by decide),sum_union (by decide),
          sum_image (by intro a _ b _ h; exact Nat.add_left_cancel h),sum_image (by intro a _ b _ h; exact Nat.add_left_cancel h),
          sum_image (by intro a _ b _ h; exact Nat.add_left_cancel h),sum_image (by intro a _ b _ h; exact Nat.add_left_cancel h)]
      refine congrArg₂ (· + ·) ?_ ?_
      · refine congrArg₂ (· + ·) ?_ ?_
        · refine congrArg₂ (· + ·) ?_ ?_
          · refine sum_congr rfl fun j hj=>?_; have:=mem_range.mp hj
            rw [show 23 - (6*0+j)=18+(5 - j) by omega,pow_add]; ring
          · refine sum_congr rfl fun j hj=>?_; have:=mem_range.mp hj
            rw [show 23 - (6*1+j)=12+(5 - j) by omega,show 6*1+j=6+j by omega,pow_add,pow_add]; ring
        · refine sum_congr rfl fun j hj=>?_; have:=mem_range.mp hj
          rw [show 23 - (6*2+j)=6+(5 - j) by omega,show 6*2+j=12+j by omega,pow_add,pow_add]; ring
      · refine sum_congr rfl fun j hj=>?_; have:=mem_range.mp hj
        rw [show 23 - (6*3+j)=5 - j by omega,show 6*3+j=18+j by omega,pow_add]; ring
    rw [ha0,ham,haR,haP,haE]
    exact Qn6 A B 7 5 7 72 23 Qfx Qe3 QfX Qfc s0 s1 s2 s3 res
      (by decide) (by decide) (by decide) (by decide) (by decide)
      rfl rfl rfl rfl d0 d1 d2 d3 (by decide) (by decide) (by decide) (by decide) l0 l1 l2 l3 hbh
  have ha9:=evalChunk (QX QbN 0) QjA QiC QjE QiO QeP Qod
  have haY:=evalChunk (QX QbN 1) Qio Qi8 Qin Qki QeC QkV
  have ha8:=evalChunk (QX QbN 2) QiK Qjw Qjs QiA QeO Qmj
  have haG:=evalChunk (QX QbN 3) Qka QjR Qit Qjo QeI QnG
  have hbn:=evalChunk (QX QbN 4) Qke Qi3 QiF Qjb Qes Qm4
  have hD:X^19=(A^19+B^19)^4:=by
    have haQ:t3=A+B:=by simpa only [map_add] using congrArg (PowerSeries.map φ) Qct
    rw [show X=t3^4 by simp [X,Qe,t3],←pow_mul,mul_comm 4 19,pow_mul,haQ,add_pow_char]
  have hE:Y^19=(A^19 - B^19)^4:=by
    have haA:t4=A - B:=by simpa only [map_sub] using congrArg (PowerSeries.map φ) QeQ
    rw [show Y=t4^4 by simp [Y,Qd,t4],←pow_mul,mul_comm 4 19,pow_mul,haA,sub_eq_add_neg,
        add_pow_char,show (-B)^19 = -(B^19) by exact Odd.neg_pow (by decide) B,←sub_eq_add_neg]
  have hG:V^19=U^19 - W^19:=by
    rw [show V=U+(-W) by ring,add_pow_char,show (-W)^19 = -(W^19) by exact Odd.neg_pow (by decide) W]; ring
  have hr:∀ (q:ℕ) (sp:List (ℕ × ℕ)),
      ((q=0∧ sp=QdV)∨ (q=1∧ sp=Qd5)∨ (q=2∧ sp=QdX)∨ (q=3∧ sp=Qd9)∨ (q=4∧ sp=QdJ)) →
      X^(19*(4 - q))*Y^(19*q) =
        (sp.map fun (k,c)=>(c:PowerSeries (ZMod 19))*(A^19)^(16 - k)*(B^19)^k).sum:=by
    have hX:Qc (A^19) (B^19) 4 Q4=X^19:=by
      rw [hD,show Q4=1+Qb*(4+Qb*(6+Qb*(4+Qb*1))) from rfl,
          QfU _ _ 1 4 6 4 1 (by decide) (by decide) (by decide) (by decide) (by decide)]
      norm_num; ring
    have hW:Qc (A^19) (B^19) 4 Qbx=Y^19:=by
      rw [hE,show Qbx=1+Qb*(15+Qb*(6+Qb*(15+Qb*1))) from rfl,
          QfU _ _ 1 15 6 15 1 (by decide) (by decide) (by decide) (by decide) (by decide)]
      norm_num; linear_combination ((A^19)^3*B^19+A^19*(B^19)^3)*hf
    have hH:=QbX (p:=19) (k:=5) (d1:=4) (b1:=Q4) (by decide) hX
      Qbd 0 1 rfl (fun a rest heq=>by cases heq; simp [Qc])
    have hM:=QbX (p:=19) (k:=5) (d1:=4) (b1:=Qbx) (by decide) hW
      QbG 0 1 rfl (fun a rest heq=>by cases heq; simp [Qc])
    have haH:(X^19)^2=Qc (A^19) (B^19) 8 QcQ:=by simpa [Qbd] using (hH 2 (by decide)).symm
    have hal:(X^19)^3=Qc (A^19) (B^19) 12 QcA:=by simpa [Qbd] using (hH 3 (by decide)).symm
    have ha6:(X^19)^4=Qc (A^19) (B^19) 16 QcY:=by simpa [Qbd] using (hH 4 (by decide)).symm
    have ha3:(Y^19)^2=Qc (A^19) (B^19) 8 Qdz:=by simpa [QbG] using (hM 2 (by decide)).symm
    have ha2:(Y^19)^3=Qc (A^19) (B^19) 12 QdI:=by simpa [QbG] using (hM 3 (by decide)).symm
    have haK:(Y^19)^4=Qc (A^19) (B^19) 16 Qdu:=by simpa [QbG] using (hM 4 (by decide)).symm
    have hu:∀ (sp:List (ℕ × ℕ)) (v:ℕ),
        (sp.map fun (k,c)=>c*Qb^k).sum=v →
        QG 19 5 v=true →
        (∀ p0∈ sp,p0.1 < 17) →
        (sp.map Prod.snd).sum*19 < Qb →
        Qc (A^19) (B^19) 16 v =
          (sp.map fun (k,c)=>(c:PowerSeries (ZMod 19))*(A^19)^(16 - k)*(B^19)^k).sum:=by
      intro sp v hv hab hJ haq
      have hB:=QbV (p:=19) (k:=5) (d:=16) (res:=v)
        (ts:=sp.map fun (k,c)=>(c,k,0,1)) (by decide) (by decide)
        (by intro t ht; simp only [List.mem_map] at ht; rcases ht with ⟨⟨k,c⟩,hbg,rfl⟩
            have:=hJ _ hbg; dsimp only at this ⊢; exact ⟨by omega,by decide,(Qbz (by decide) 1 1 rfl).2⟩)
        (by simpa only [List.map_map,Function.comp_def] using haq)
        (by
          have hp:Qbm (sp.map fun (k,c)=>(c,k,0,1))=v:=by
            rw [Qjl,←hv,List.map_map]; exact congrArg List.sum (List.map_congr_left fun x _=>by simp)
          rw [hp]; simp [Q6,hab,show QG 2800 5 0=true from rfl]) (A^19) (B^19)
      rw [←hB]; simp only [QJ,List.map_map,Function.comp_apply,Qc,sum_range_one]
      refine congrArg List.sum (List.map_congr_left fun ⟨k,c⟩ _=>?_)
      simp
    rintro q sp (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · rw [show 19*(4 - 0)=19*4 by rfl,pow_mul,pow_zero,mul_one,ha6]
      exact hu QdV QcY rfl rfl (by decide) (by decide)
    · rw [show 19*(4 - 1)=19*3 by rfl,show 19*1=19 by rfl,pow_mul,hal,←hW]
      rw [QN (A^19) (B^19) 4 3 5 12 4 QcA Qbx QiQ]
      exact hu Qd5 QiQ rfl rfl (by decide) (by decide)
    · rw [show 19*(4 - 2)=19*2 by rfl,show 19*2=19*2 by rfl,pow_mul,pow_mul,haH,ha3]
      rw [QN (A^19) (B^19) 4 4 5 8 8 QcQ Qdz Qje]
      exact hu QdX Qje rfl rfl (by decide) (by decide)
    · rw [show 19*(4 - 3)=19 by rfl,show 19*3=19*3 by rfl,pow_mul,←hX,ha2]
      rw [QN (A^19) (B^19) 3 4 5 4 12 Q4 QdI Qi5]
      exact hu Qd9 Qi5 rfl rfl (by decide) (by decide)
    · rw [show 19*(4 - 4)=0 by rfl,pow_zero,one_mul,pow_mul,haK]
      exact hu QdJ Qdu rfl rfl (by decide) (by decide)
  have hat:∀ (k:ℕ) (hk:k≤ 16) (ch:ℕ) (n:ℕ) (hn:n % 4=3),
      coeff n ((A^19)^(16 - k)*(B^19)^k*Qc A B 95 ch) =
        let rk:=(3+k) % 4
        let off:=(19*k+rk - 3) / 4
        coeff n (B^3*(U^(76 - off)*V^off*Qc U V 23 (Q1 rk 5 ch))):=by
    intro k hk ch n hn
    set rk:=(3+k) % 4; set off:=(19*k+rk - 3) / 4
    have hbp:A^4=U:=by simp [A,U,QR]
    have hbq:B^4=V:=by have:=congrArg (PowerSeries.map φ) Qi1; simpa [B,U,V] using this
    have haO:QB 4 0 A:=QfS.map φ
    have hai:QB 4 1 B:=(QcB.of_dvd (by decide)).map φ
    rw [Qc,mul_sum,map_sum,←sum_filter_of_ne (p:=fun m=>m % 4=rk)]
    · dsimp only; rw [Qc,mul_sum,mul_sum,map_sum]
      refine sum_nbij (fun m=>m / 4) ?_ ?_ ?_ ?_
      · intro m hm; simp only [mem_filter,mem_range] at hm ⊢; omega
      · intro m1 haS m2 hae h; dsimp only at h; simp only [mem_coe,mem_filter] at haS hae; omega
      · intro t ht; simp only [mem_coe,mem_range] at ht
        refine ⟨4*t+rk,?_,by dsimp only; omega⟩
        simp only [mem_coe,mem_filter,mem_range]; omega
      · intro m hm; simp only [mem_filter,mem_range] at hm
        rw [(QiU rk (by omega) 5 ch).2 (m / 4) (by omega),show 4*(m / 4)+rk=m by omega]
        refine congrArg (fun z=>coeff n z) ?_
        have haB:19*(16 - k)+(95 - m)=4*((76 - off)+(23 - m / 4)):=by omega
        have haW:19*k+m=3+4*(off+m / 4):=by omega
        calc (A^19)^(16 - k)*(B^19)^k*((((ch / Qb^m) % Qb:ℕ):PowerSeries (ZMod 19))*A^(95 - m)*B^m)
            = (((ch / Qb^m) % Qb:ℕ):PowerSeries (ZMod 19))*A^(19*(16 - k)+(95 - m))*B^(19*k+m):=by
              rw [←pow_mul,←pow_mul,pow_add,pow_add]; ring
          _=(((ch / Qb^m) % Qb:ℕ):PowerSeries (ZMod 19))*(A^4)^((76 - off)+(23 - m / 4))*(B^3*(B^4)^(off+m / 4)):=by
              rw [haB,haW,pow_add,pow_mul,pow_mul]
          _=B^3*(U^(76 - off)*V^off*((((ch / Qb^m) % Qb:ℕ):PowerSeries (ZMod 19))*U^(23 - m / 4)*V^(m / 4))):=by
              rw [hbp,hbq,pow_add,pow_add]; ring
    · intro m _ haD; by_contra h
      have hs:QB 4 (19*k+m)
          ((A^19)^(16 - k)*(B^19)^k*((((ch / Qb^m) % Qb:ℕ):PowerSeries (ZMod 19))*A^(95 - m)*B^m)):=by
        rw [show (A^19)^(16 - k)*(B^19)^k*((((ch / Qb^m) % Qb:ℕ):PowerSeries (ZMod 19))*A^(95 - m)*B^m) =
            (((ch / Qb^m) % Qb:ℕ):PowerSeries (ZMod 19))*(A^(19*(16 - k)+(95 - m))*B^(19*k+m)) by
              rw [←pow_mul,←pow_mul,pow_add,pow_add]; ring]
        exact ((((haO.pow _).mul (hai.pow _)).of_mod (by simp)).nat_mul _)
      exact haD (hs n (by omega))
  have hx:∀ (q ch res:ℕ),ch=QX Qby q →
      Q6 19 5 (Qbm (Qba ch 23 Qbl)) res=true →
      ((Qba ch 23 Qbl).map fun t=>t.1).sum*19 < Qb →
      Qc U V 23 ch=Qc U W 23 res:=by
    intro q ch res _ has hJ
    rw [←Qem (fun j hj=>(QfV j hj).1)]
    refine QbV (p:=19) (k:=5) (d:=23) (res:=res) (by decide) (by decide) ?_ hJ has U W
    intro t ht; simp only [Qba,List.mem_map,List.mem_range] at ht
    rcases ht with ⟨j,hj,rfl⟩; have hv:=QfV j (by omega); exact ⟨by dsimp only; omega,hv.2.1,hv.2.2⟩
  have haF:=hx 0 (QX Qby 0) Qgt rfl QmI QnH
  have haf:=hx 1 (QX Qby 1) Qfj rfl QlX QlY
  have ha4:=hx 2 (QX Qby 2) QfE rfl Qoy Qla
  have hbk:=hx 3 (QX Qby 3) QeE rfl QmM Qnk
  have hbf:=hx 4 (QX Qby 4) Qey rfl QmN Qmo
  have hah:Qc U V 99 Qby=Qc U W 99 QeT:=by
    rw [Qj3 U V Qby,sum_range_succ,sum_range_succ,
        sum_range_succ,sum_range_succ,sum_range_one]
    rw [haF,haf,ha4,hbk,hbf]
    have hB:=QbV (p:=19) (k:=7) (d:=99) (res:=QeT) (ts:=QeW)
      (by decide) (by decide)
      (by intro t ht; have h:=List.all_eq_true.mp QlG t ht; simp only [Bool.and_eq_true,decide_eq_true_eq] at h
          exact ⟨h.1.1,h.1.2,(Qbz (by decide) 5 _ h.2).2⟩)
      Qmc Qmp U W
    rw [←hB]
    simp only [QeW,QJ,Qiv,QjU,QiD,Qjm,QjO,List.map_append,List.sum_append,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,Nat.cast_one,Nat.cast_ofNat]
    rw [show V^(19*0)=1 by simp,show V^(19*1)=U^19 - W^19 by simpa using hG,
        show V^(19*2)=(U^19 - W^19)^2 by rw [pow_mul,hG],
        show V^(19*3)=(U^19 - W^19)^3 by rw [pow_mul,hG],
        show V^(19*4)=(U^19 - W^19)^4 by rw [pow_mul,hG]]
    linear_combination
      -(U^57*W^19*(Qc U W 23 Qfj+Qc U W 23 QfE+Qc U W 23 QeE+Qc U W 23 Qey) +
        U^19*W^57*(Qc U W 23 QeE+Qc U W 23 Qey))*hf
  intro n hn hj
  have hK:coeff n (t3^3*Qc X Y 99 QbN)=0:=by
    rw [Qj3 X Y QbN,mul_sum,map_sum,
        sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_one]
    have hc:∀ q,t3^3*(X^(19*(4 - q))*Y^(19*q)*Qc X Y 23 (QX QbN q)) =
        X^(19*(4 - q))*Y^(19*q)*(t3^3*Qc X Y 23 (QX QbN q)):=fun _=>by ring
    rw [hc 0,hc 1,hc 2,hc 3,hc 4,ha9,haY,ha8,haG,hbn,
        hr 0 QdV (Or.inl ⟨rfl,rfl⟩),
        hr 1 Qd5 (Or.inr (Or.inl ⟨rfl,rfl⟩)),
        hr 2 QdX (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))),
        hr 3 Qd9 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))),
        hr 4 QdJ (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩))))]
    have hA:∀ (sp:List (ℕ × ℕ)) (ch:ℕ),(∀ p0∈ sp,p0.1≤ 16) →
        coeff n ((sp.map fun (k,c)=>(c:PowerSeries (ZMod 19))*(A^19)^(16 - k)*(B^19)^k).sum*Qc A B 95 ch) =
        coeff n (B^3*QJ U V 99 (sp.map fun (k,c)=>(c,(19*k+(3+k) % 4 - 3) / 4,23,Q1 ((3+k) % 4) 5 ch))):=by
      intro sp ch ha
      induction sp with
      | nil=>simp [QJ]
      | cons p0 rest ih =>
        rcases p0 with ⟨k,c⟩
        have hk:k≤ 16:=ha (k,c) (List.mem_cons_self ..)
        simp only [List.map_cons,List.sum_cons,add_mul,map_add,mul_add,QmV]
        rw [ih (fun z hz=>ha z (List.mem_cons_of_mem _ hz))]
        refine congrArg (· + _) ?_
        have h1:(c:PowerSeries (ZMod 19))*(A^19)^(16 - k)*(B^19)^k*Qc A B 95 ch =
            C (c:ZMod 19)*((A^19)^(16 - k)*(B^19)^k*Qc A B 95 ch):=by
          rw [map_natCast]; ring
        rw [h1,coeff_C_mul,hat k hk ch n (by omega)]
        dsimp only
        rw [←coeff_C_mul]
        refine congrArg (fun z=>coeff n z) ?_
        rw [map_natCast]
        have hl:99 - 23 - (19*k+(3+k) % 4 - 3) / 4=76 - (19*k+(3+k) % 4 - 3) / 4:=by omega
        rw [hl]; ring
    rw [hA QdV QeP (by decide),hA Qd5 QeC (by decide),hA QdX QeO (by decide),
        hA Qd9 QeI (by decide),hA QdJ Qes (by decide)]
    have hbj:coeff n (B^3*QJ U V 99 QdF) =
        coeff n (B^3*Qc U V 99 Qby):=by
      refine congrArg (fun z=>coeff n (B^3*z)) ?_
      refine QbV (p:=19) (k:=7) (d:=99) (res:=Qby) (ts:=QdF) (by decide) (by decide) ?_ QmX QkK U V
      intro t ht; have h:=List.all_eq_true.mp Qmw t ht; simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      exact ⟨h.1.1,h.1.2,(Qbz (by decide) 5 _ h.2).2⟩
    have hax :
        coeff n (B^3*QJ U V 99 (QdV.map fun (k,c)=>(c,(19*k+(3+k) % 4 - 3) / 4,23,Q1 ((3+k) % 4) 5 QeP))) +
        coeff n (B^3*QJ U V 99 (Qd5.map fun (k,c)=>(c,(19*k+(3+k) % 4 - 3) / 4,23,Q1 ((3+k) % 4) 5 QeC))) +
        coeff n (B^3*QJ U V 99 (QdX.map fun (k,c)=>(c,(19*k+(3+k) % 4 - 3) / 4,23,Q1 ((3+k) % 4) 5 QeO))) +
        coeff n (B^3*QJ U V 99 (Qd9.map fun (k,c)=>(c,(19*k+(3+k) % 4 - 3) / 4,23,Q1 ((3+k) % 4) 5 QeI))) +
        coeff n (B^3*QJ U V 99 (QdJ.map fun (k,c)=>(c,(19*k+(3+k) % 4 - 3) / 4,23,Q1 ((3+k) % 4) 5 Qes))) =
        coeff n (B^3*QJ U V 99 QdF):=by
      simp only [QdF,Qku,mul_add,map_add]
    rw [hax,hbj,hah]
    have hs:QB 8 7 (B^3*Qc U W 99 QeT) :=
      (((QcB.map φ).pow 3).mul (Qj5 (10:ZMod 19) (by rfl) (by decide) QnV)).of_mod rfl
    exact hs n (by omega)
  rw [←hN,map_add,Qff,Qff] at hK
  have haa:=QjC 19 n hj
  rw [show (18:ℕ)=2*(19 / 2) from rfl,show (9:ℕ)=19 / 2 from rfl,haa.2,haa.1] at hK
  have hZ:coeff n D=0:=by
    have haX:(2:ZMod 19)*coeff n D=0:=by linear_combination hK
    have:=congrArg (fun z=>(10:ZMod 19)*z) haX
    simp only [mul_zero,←mul_assoc] at this; rwa [show (10:ZMod 19)*2=1 by rfl,one_mul] at this
  simp only [D,map_sub,Qb5,coeff_map,QbU,QA,
    coeff_mk,φ,Int.coe_castRingHom,Int.cast_natCast] at hZ
  exact sub_eq_zero.mp hZ
end
section
open Finset.HasAntidiagonal (antidiagonal mem_antidiagonal)
def Qec:Fin 4→ ℤ:=![1,4,13,0]
noncomputable def QbF:PowerSeries ℤ:=Qbh 7 Qec
def Qef:Fin 6→ ℤ:=![22,21,6,16,16,12]
noncomputable def Qbg:PowerSeries ℤ:=Qbh 10 Qef
open PowerSeries in
theorem QeR {R:Type*} [CommRing R]
  {f u:PowerSeries R} (hu:coeff 0 u=1) (hfu:f*u=0):f=0:=by
 have ha:IsUnit u:=by
  rw [isUnit_iff_constantCoeff,←coeff_zero_eq_constantCoeff,hu]
  exact isUnit_one
 exact ha.mul_left_eq_zero.mp hfu
open PowerSeries in
theorem Qht {p:ℕ} {f g:PowerSeries ℤ} {N:ℕ}
  (h:∀ n≤ N,(p:ℤ)∣ coeff n f) :
  ∀ n≤ N,(p:ℤ)∣ coeff n (f*g):=fun n hn=>by
 rw [coeff_mul]
 exact Finset.dvd_sum fun x hx =>
  dvd_mul_of_dvd_left (h x.1 (by have:=mem_antidiagonal.mp hx; omega)) _
theorem Qgn:PowerSeries.coeff 0 Qg=1:=by simp [Qg]
theorem QjM:PowerSeries.coeff 0 Qf=1:=by simp [Qf]
open PowerSeries in
theorem QiZ:rescale (-1:ℤ) Qg=Qf:=by
 ext n
 rw [coeff_rescale]
 simp only [Qg,Qf,coeff_mk]
 split_ifs with h0 hb ha
 · simp [h0]
 · rw [(by rw [←hb]; exact ha.pow_of_ne_zero (by decide):Even n).neg_one_pow,one_mul]
 · rw [(by rw [←hb]; exact (Nat.not_even_iff_odd.mp ha).pow:Odd n).neg_one_pow]; ring
 · ring
open PowerSeries in
theorem Qh2:rescale (-1:ℤ) Qf=Qg:=by
 rw [←QiZ]
 ext n; rw [coeff_rescale,coeff_rescale,←mul_assoc,←mul_pow]; simp
theorem QcV:PowerSeries.rescale (-1:ℤ) Qe=Qd:=by
 simp [Qe,Qd,map_pow,QiZ]
theorem Qih:PowerSeries.rescale (-1:ℤ) Qd=Qe:=by
 simp [Qe,Qd,map_pow,Qh2]
open PowerSeries in
theorem Qb1 {R:Type*} [CommSemiring R] (m n:ℕ) (f:PowerSeries R) :
  coeff n (Qh m f)=if m∣ n then coeff (n / m) f else 0 :=
 coeff_mk n _
open PowerSeries in
theorem Qda {R:Type*} [CommSemiring R] (m n:ℕ) (f:PowerSeries R) :
  coeff n (Ql m f)=coeff (m*n) f :=
 coeff_mk n _
theorem QnB {R:Type*} [CommSemiring R] {m:ℕ} (hm:0 < m) (f g:PowerSeries R) :
    Qh m (f*g)=Qh m f*Qh m g:=by
  ext n
  rw [Qb1]
  rw [PowerSeries.coeff_mul n (Qh m f) (Qh m g)]
  by_cases hc:m∣ n
  · rcases hc with ⟨q,rfl⟩
    rw [if_pos (dvd_mul_right m q),Nat.mul_div_cancel_left q hm,PowerSeries.coeff_mul]
    symm
    have hd:(antidiagonal q).image (fun y:ℕ × ℕ=>(m*y.1,m*y.2)) ⊆
        antidiagonal (m*q):=by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨y,hy,rfl⟩
      rw [mem_antidiagonal] at hy ⊢; dsimp only; rw [←mul_add,hy]
    rw [←Finset.sum_subset hd,Finset.sum_image]
    · refine Finset.sum_congr rfl fun y _=>by simp [Qb1,Nat.mul_div_cancel_left _ hm]
    · intro y₁ _ y₂ _ h; simp only [Prod.mk.injEq] at h
      exact Prod.ext (Nat.eq_of_mul_eq_mul_left hm h.1) (Nat.eq_of_mul_eq_mul_left hm h.2)
    · intro x hx hnot
      rw [Qb1,Qb1]
      by_cases h1:m∣ x.1
      · by_cases h2:m∣ x.2
        · exfalso; apply hnot
          rcases h1 with ⟨a,ha⟩; rcases h2 with ⟨b,hb⟩
          have he:=mem_antidiagonal.mp hx
          exact Finset.mem_image.mpr ⟨(a,b),
            mem_antidiagonal.mpr (Nat.eq_of_mul_eq_mul_left hm (by linarith)),
            Prod.ext ha.symm hb.symm⟩
        · simp [h2]
      · simp [h1]
  · rw [if_neg hc]; symm
    refine Finset.sum_eq_zero fun x hx=>?_
    rw [Qb1,Qb1]
    by_cases h1:m∣ x.1
    · have h2:¬ m∣ x.2:=fun h2=>hc (by rw [←mem_antidiagonal.mp hx]; exact dvd_add h1 h2)
      simp [h2]
    · simp [h1]
theorem Qi6 {R:Type*} [CommSemiring R] {m:ℕ} (hm:0 < m)
    (f g:PowerSeries R):Ql m (f*Qh m g)=Ql m f*g:=by
  ext n
  rw [Qda,PowerSeries.coeff_mul,PowerSeries.coeff_mul]
  have hd:(antidiagonal n).image (fun y:ℕ × ℕ=>(m*y.1,m*y.2)) ⊆
      antidiagonal (m*n):=by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨y,hy,rfl⟩
    rw [mem_antidiagonal] at hy ⊢; dsimp only; rw [←mul_add,hy]
  rw [←Finset.sum_subset hd,Finset.sum_image]
  · refine Finset.sum_congr rfl fun y _=>by simp [Qb1,Qda,Nat.mul_div_cancel_left _ hm]
  · intro y₁ _ y₂ _ h; simp only [Prod.mk.injEq] at h
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hm h.1) (Nat.eq_of_mul_eq_mul_left hm h.2)
  · intro x hx hnot
    rw [Qb1]
    by_cases h2:m∣ x.2
    · exfalso; apply hnot
      rcases h2 with ⟨b,hb⟩
      have hc:=mem_antidiagonal.mp hx
      have h1:m∣ x.1:=(Nat.dvd_add_left ⟨b,hb⟩).mp (by rw [hc]; exact dvd_mul_right m n)
      rcases h1 with ⟨a,ha⟩
      exact Finset.mem_image.mpr ⟨(a,b),
        mem_antidiagonal.mpr (Nat.eq_of_mul_eq_mul_left hm (by linarith)),
        Prod.ext ha.symm hb.symm⟩
    · simp [h2]
open PowerSeries in
theorem Qk1 {f:PowerSeries ℤ} (h:rescale (-1:ℤ) f=f) :
  f=Qh 2 (Ql 2 f):=by
 ext n
 rw [Qb1]
 by_cases h2:2∣ n
 · rcases h2 with ⟨k,rfl⟩
   rw [if_pos (dvd_mul_right 2 k),Nat.mul_div_cancel_left k (by decide),Qda]
 · rw [if_neg h2]
   have hn:=congr_arg (coeff n) h
   rw [coeff_rescale] at hn
   have ha:Odd n:=Nat.not_even_iff_odd.mp (fun ⟨k,hk⟩=>h2 ⟨k,by omega⟩)
   rw [ha.neg_one_pow] at hn
   linarith
open PowerSeries in
theorem QmU {R:Type*} [CommSemiring R] (f:PowerSeries R) (k N:ℕ) :
  ∀ n < N,coeff n (f^k)=Polynomial.coeff ((trunc N f)^k) n:=by
 induction k with
 | zero=>intro n _; cases n <;> simp [Polynomial.coeff_one]
 | succ k ih =>
   intro n hn
   rw [pow_succ,pow_succ,coeff_mul,Polynomial.coeff_mul]
   refine Finset.sum_congr rfl fun x hx=>?_
   have ha:=mem_antidiagonal.mp hx
   rw [ih x.1 (by omega),coeff_trunc,if_pos (by omega)]
theorem Qhq (p:ℕ) [Fact p.Prime] (f:PowerSeries (ZMod p)) :
  f^p=Qh p f:=by
 ext n
 have hp:0 < p:=(Fact.out:p.Prime).pos
 rw [QmU f p (n+1) n (Nat.lt_succ_self n)]
 have ha:frobenius (ZMod p) p=RingHom.id (ZMod p):=by ext x; simp
 rw [←Polynomial.map_frobenius_expand p,ha,Polynomial.map_id,Polynomial.coeff_expand hp,Qb1]
 split_ifs with hd
 · rw [PowerSeries.coeff_trunc,if_pos (Nat.lt_succ_of_le (Nat.div_le_self n p))]
 · rfl
def Qa:ℕ:=33554432
def Qcj:ℕ→ ℕ
 | 0=>Qa
 | d+1=>Qcj d*Qcj d
def Q9:ℕ→ ℕ
 | 0=>32
 | d+1=>Q9 d*Q9 d
def Qbk:ℕ→ ℕ→ ℕ→ ℕ
 | 0,_,_=>1
 | fuel+1,i,e =>
    (if e % 2 == 1 then Q9 i else 1)*Qbk fuel (i+1) (e / 2)
def Qo (a n:ℕ):ℕ:=(a / 32^n) % 32
def QY (a n:ℕ):ℕ:=(a / Qbk 12 0 n) % 32
def Qdp (u n:ℕ):ℕ:=(u / Qa^n) % Qa
def QbQ:ℕ→ ℕ→ ℕ
 | 0,a=>a % 32
 | d+1,a=>QbQ d (a % Q9 d)+QbQ d (a / Q9 d)*Qcj d
def QcE (p:ℕ):ℕ→ ℕ→ ℕ
 | 0,u=>(u % Qa) % p
 | d+1,u=>QcE p d (u % Qcj d)+QcE p d (u / Qcj d)*Q9 d
def QbA (p:ℕ):ℕ→ ℕ→ ℕ
 | 0,a=>(a % 32) % p
 | 1,a=>(a % 32) % p+((p - ((a / 32) % 32) % p) % p)*32
 | d+2,a =>
    QbA p (d+1) (a % Q9 (d+1)) +
    QbA p (d+1) (a / Q9 (d+1))*Q9 (d+1)
def QbE (p c1 c2 c3:ℕ):ℕ→ ℕ→ ℕ→ ℕ→ ℕ
 | 0,a1,a2,a3=>(c1*(a1 % 32)+c2*(a2 % 32)+c3*(a3 % 32)) % p
 | d+1,a1,a2,a3 =>
    let s:=Q9 d
    QbE p c1 c2 c3 d (a1 % s) (a2 % s) (a3 % s) +
    QbE p c1 c2 c3 d (a1 / s) (a2 / s) (a3 / s)*s
def QcN:ℕ→ ℕ→ ℕ
 | 0,a=>a % 32
 | d+1,a =>
    let s:=Q9 (d+1)
    QcN d (a % s)+QcN d (a / s)*Q9 d
def Qcz:ℕ→ ℕ→ ℕ
 | 0,a=>a % 32
 | d+1,a =>
    let s:=Q9 d
    Qcz d (a % s)+Qcz d (a / s)*Q9 (d+1)
def QdK (p d s a1 b1 t a2 b2:ℕ):ℕ :=
 QcE p d (s*(QbQ d a1*QbQ d b1)+t*(QbQ d a2*QbQ d b2))
def QQ (p d a b:ℕ):ℕ :=
 QcE p d (QbQ d a*QbQ d b)
def QbS (f step:ℕ→ ℕ) (L:ℕ):ℕ→ ℕ→ ℕ
 | 0,lo=>if step lo < L then f lo*Qbk 12 0 (step lo) else 0
 | d+1,lo=>QbS f step L d lo+QbS f step L d (lo+2^d)
def Qbf (p L d:ℕ):ℕ :=
 QbS (fun k=>if k=0 then 1 else 2 % p) (fun k=>k*k) L d 0
def QbI (p L d:ℕ):ℕ :=
 QbS (fun k=>if k=0 then 1 else if k % 2=0 then 2 % p else (p - 2) % p) (fun k=>k*k) L d 0
theorem QjJ (d:ℕ):Qcj d=Qa^(2^d):=by
 induction d with
 | zero=>simp [Qcj]
 | succ d ih=>rw [Qcj,ih,←pow_add,pow_succ,mul_two]
theorem QcZ (d:ℕ):Q9 d=32^(2^d):=by
 induction d with
 | zero=>simp [Q9]
 | succ d ih=>rw [Q9,ih,←pow_add,pow_succ,mul_two]
theorem QfI (fuel i e:ℕ) (he:e < 2^fuel) :
  Qbk fuel i e=32^(e*2^i):=by
 induction fuel generalizing i e with
 | zero =>
   have h0:e=0:=by omega
   simp [Qbk,h0]
 | succ fuel ih =>
   rw [Qbk,ih (i+1) (e / 2) (by omega),QcZ]
   by_cases h1:e % 2=1
   · simp only [h1,beq_self_eq_true,↓reduceIte,←pow_add]
     congr 1; have:e=2*(e / 2)+1:=by omega
     calc 2^i+e / 2*2^(i+1)=(2*(e / 2)+1)*2^i:=by ring
      _=e*2^i:=by rw [←this]
   · have h0:e % 2=0:=by omega
     simp only [h0,Nat.reduceBEq,Bool.false_eq_true,↓reduceIte,one_mul]
     congr 1; have:e=2*(e / 2):=by omega
     calc e / 2*2^(i+1)=(2*(e / 2))*2^i:=by ring
      _=e*2^i:=by rw [←this]
theorem Qb4 (a n:ℕ) (hn:n < 4096):QY a n=Qo a n:=by
 rw [QY,Qo,QfI 12 0 n hn]; simp
open Finset in
theorem Qkb (B N:ℕ) (c:ℕ→ ℕ) (hc:∀ i < N,c i < B) :
  ∑ i∈ range N,c i*B^i < B^N:=by
 induction N with
 | zero=>simp
 | succ N ih =>
   rw [sum_range_succ,pow_succ]
   calc ∑ i∈ range N,c i*B^i+c N*B^N
     < B^N+c N*B^N:=Nat.add_lt_add_right (ih fun i hi=>hc i (Nat.lt_succ_of_lt hi)) _
    _=(c N+1)*B^N:=by ring
    _≤ B*B^N:=Nat.mul_le_mul_right _ (hc N (Nat.lt_succ_self N))
    _=B^N*B:=mul_comm _ _
open Finset in
theorem Qdy (B N:ℕ) (hB:0 < B) (c:ℕ→ ℕ) (hc:∀ i < N,c i < B) (n:ℕ) :
  ((∑ i∈ range N,c i*B^i) / B^n) % B=if n < N then c n else 0:=by
 by_cases hn:n < N
 · rw [if_pos hn]
   have ha:∑ i∈ range N,c i*B^i =
     (∑ i∈ range n,c i*B^i) +
     (c n+B*∑ j∈ range (N - n - 1),c (n+1+j)*B^j)*B^n:=by
    have h1:N=n+(1+(N - n - 1)):=by omega
    conv_lhs=>rw [h1,sum_range_add,sum_range_add,sum_range_one]
    have h3:∑ j∈ range (N - n - 1),c (n+(1+j))*B^(n+(1+j)) =
      (B*∑ j∈ range (N - n - 1),c (n+1+j)*B^j)*B^n:=by
     rw [mul_sum,sum_mul]
     refine sum_congr rfl fun j _=>?_
     have hb:n+(1+j)=n+1+j:=by omega
     rw [hb,pow_add,pow_add,pow_one]; ring
    rw [add_zero,h3,←add_mul]
   rw [ha,Nat.add_mul_div_right _ _ (pow_pos hB n),
    Nat.div_eq_of_lt (Qkb B n c (fun i hi=>hc i (lt_trans hi hn))),zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hc n hn)]
 · rw [if_neg hn,Nat.div_eq_of_lt (lt_of_lt_of_le (Qkb B N c hc)
    (Nat.pow_le_pow_right hB (by omega))),Nat.zero_mod]
theorem Qdh (B u m n:ℕ) (hB:0 < B) (hn:n < m) :
  ((u % B^m) / B^n) % B=(u / B^n) % B:=by
 have ha:B^m=B^n*(B*B^(m - n - 1)):=by
  rw [←pow_succ',←pow_add]; congr 1; omega
 have h1:u=(u % B^m)+B^n*((B*B^(m - n - 1))*(u / B^m)):=by
  rw [←mul_assoc,←ha,Nat.mod_add_div]
 have h2:u / B^n=(u % B^m) / B^n+(B*B^(m - n - 1))*(u / B^m):=by
  conv_lhs=>rw [h1]
  rw [Nat.add_mul_div_left _ _ (pow_pos hB n)]
 rw [h2,mul_assoc,Nat.add_mul_mod_self_left]
theorem Qc8 (B u m n:ℕ):((u / B^m) / B^n) % B=(u / B^(m+n)) % B:=by
 rw [Nat.div_div_eq_div_mul,←pow_add]
open Finset in
theorem Qkf (d a:ℕ) :
  QbQ d a=∑ i∈ range (2^d),Qo a i*Qa^i:=by
 induction d generalizing a with
 | zero=>simp [QbQ,Qo]
 | succ d ih =>
   rw [QbQ,ih,ih,QjJ,QcZ]
   conv_rhs=>rw [pow_succ,mul_two,sum_range_add]
   congr 1
   · exact sum_congr rfl fun i hi=>by
      rw [Qo,Qo,Qdh 32 a (2^d) i (by decide) (mem_range.mp hi)]
   · rw [sum_mul]
     exact sum_congr rfl fun i _=>by
      rw [Qo,Qo,Qc8 32 a (2^d) i,mul_assoc,←pow_add,add_comm i]
open Finset in
theorem Qne (p d u:ℕ) :
  QcE p d u=∑ i∈ range (2^d),(Qdp u i % p)*32^i:=by
 induction d generalizing u with
 | zero=>simp [QcE,Qdp]
 | succ d ih =>
   rw [QcE,ih,ih,QjJ,QcZ]
   conv_rhs=>rw [pow_succ,mul_two,sum_range_add]
   congr 1
   · exact sum_congr rfl fun i hi=>by
      rw [Qdp,Qdp,Qdh Qa u (2^d) i (by decide) (mem_range.mp hi)]
   · rw [sum_mul]
     exact sum_congr rfl fun i _=>by
      rw [Qdp,Qdp,Qc8 Qa u (2^d) i,mul_assoc,←pow_add,add_comm i]
theorem Qis (p d s a1 b1 t a2 b2 n:ℕ)
    (hp:0 < p) (hp32:p≤ 32) (hd:d≤ 12) (hst:s+t≤ 8) (hn:n < 2^d) :
    Qo (QdK p d s a1 b1 t a2 b2) n =
      (s*(∑ x∈ antidiagonal n,Qo a1 x.1*Qo b1 x.2) +
       t*(∑ x∈ antidiagonal n,Qo a2 x.1*Qo b2 x.2)) % p:=by
  rw [QdK,Qne,Qo,
    Qdy 32 (2^d) (by decide) _ (fun i _=>lt_of_lt_of_le (Nat.mod_lt _ hp) hp32),
    if_pos hn]
  set M:=2^d
  have hM:M≤ 4096:=le_trans (Nat.pow_le_pow_right (by decide) hd) (by decide)
  have hb:∀ a b:ℕ,QbQ d a*QbQ d b =
      ∑ k∈ Finset.range (2*M),
        (∑ x∈ (antidiagonal k).filter (fun x=>x.1 < M∧ x.2 < M),
          Qo a x.1*Qo b x.2)*Qa^k:=fun a b=>by
    rw [Qkf,Qkf,Finset.sum_mul_sum,←Finset.sum_product']
    rw [←Finset.sum_fiberwise_of_maps_to (g:=fun p:ℕ × ℕ=>p.1+p.2)
      (t:=Finset.range (2*M)) (fun p hp=>by simp only [Finset.mem_product,Finset.mem_range] at hp ⊢; omega)]
    refine Finset.sum_congr rfl fun k _=>?_
    rw [Finset.sum_mul]
    have ha:(Finset.range M ×ˢ Finset.range M).filter (fun p=>p.1+p.2=k) =
        (antidiagonal k).filter (fun x=>x.1 < M∧ x.2 < M):=by
      ext x; simp [mem_antidiagonal,and_comm]
    rw [←ha]
    refine Finset.sum_congr rfl fun p hp=>by rw [←(Finset.mem_filter.mp hp).2,pow_add]; ring
  rw [hb a1 b1,hb a2 b2,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  set c:ℕ→ ℕ:=fun k =>
    s*(∑ x∈ (antidiagonal k).filter (fun x=>x.1 < M∧ x.2 < M),Qo a1 x.1*Qo b1 x.2) +
    t*(∑ x∈ (antidiagonal k).filter (fun x=>x.1 < M∧ x.2 < M),Qo a2 x.1*Qo b2 x.2)
  have hf :
      ∑ k∈ Finset.range (2*M),
        (s*((∑ x∈ (antidiagonal k).filter (fun x=>x.1 < M∧ x.2 < M),Qo a1 x.1*Qo b1 x.2)*Qa^k) +
         t*((∑ x∈ (antidiagonal k).filter (fun x=>x.1 < M∧ x.2 < M),Qo a2 x.1*Qo b2 x.2)*Qa^k)) =
      ∑ k∈ Finset.range (2*M),c k*Qa^k :=
    Finset.sum_congr rfl fun k _=>by dsimp [c]; ring
  rw [hf]
  have he:∀ k < 2*M,c k < Qa:=fun k _=>by
    have hc:∀ a b:ℕ,
        ∑ x∈ (antidiagonal k).filter (fun x=>x.1 < M∧ x.2 < M),Qo a x.1*Qo b x.2≤ M*961:=by
      intro a b
      have hg:(antidiagonal k).filter (fun x=>x.1 < M∧ x.2 < M) ⊆
          (Finset.range M).image (fun i=>(i,k - i)):=fun x hx=>by
        simp only [Finset.mem_filter,mem_antidiagonal] at hx
        exact Finset.mem_image.mpr ⟨x.1,Finset.mem_range.mpr hx.2.1,Prod.ext rfl (by omega)⟩
      calc ∑ x∈ (antidiagonal k).filter (fun x=>x.1 < M∧ x.2 < M),Qo a x.1*Qo b x.2
          ≤ ∑ _∈ (antidiagonal k).filter (fun x=>x.1 < M∧ x.2 < M),961 :=
            Finset.sum_le_sum fun x _=>Nat.mul_le_mul
              (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))) (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide)))
        _=((antidiagonal k).filter (fun x=>x.1 < M∧ x.2 < M)).card*961:=by simp
        _≤ M*961:=Nat.mul_le_mul_right _
            (le_trans (Finset.card_le_card hg) (le_trans Finset.card_image_le (by simp)))
    have hh:(s+t)*(M*961) < Qa :=
      lt_of_le_of_lt (Nat.mul_le_mul hst (Nat.mul_le_mul_right 961 hM)) (by decide)
    dsimp [c]
    calc s*_+t*_≤ s*(M*961)+t*(M*961) :=
          Nat.add_le_add (Nat.mul_le_mul_left s (hc a1 b1)) (Nat.mul_le_mul_left t (hc a2 b2))
      _=(s+t)*(M*961):=by ring
      _ < Qa:=hh
  rw [Qdp,Qdy Qa (2*M) (by decide) c he n,if_pos (by omega)]
  have hi:(antidiagonal n).filter (fun x=>x.1 < M∧ x.2 < M)=antidiagonal n:=by
    ext x; simp only [Finset.mem_filter,mem_antidiagonal,and_iff_left_iff_imp]; intro hj; omega
  dsimp [c]; rw [hi]
theorem QmY (p d a b n:ℕ) (hp:0 < p) (hp32:p≤ 32) (hd:d≤ 12) (hn:n < 2^d) :
  Qo (QQ p d a b) n=(∑ x∈ antidiagonal n,Qo a x.1*Qo b x.2) % p:=by
 simpa [QQ,QdK] using Qis p d 1 a b 0 0 0 n hp hp32 hd (by decide) hn
def Qr (p L:ℕ) (f:PowerSeries ℤ) (a:ℕ):Prop :=
 ∀ n < L,((PowerSeries.coeff n f:ℤ):ZMod p)=(Qo a n:ZMod p)
theorem Qr.mul {p L:ℕ} (d:ℕ) {f g:PowerSeries ℤ} {a b:ℕ}
  (hp:0 < p) (hp32:p≤ 32) (hd:d≤ 12) (hL:L≤ 2^d)
  (hf:Qr p L f a) (hg:Qr p L g b):Qr p L (f*g) (QQ p d a b):=by
 intro n hn
 rw [PowerSeries.coeff_mul,Int.cast_sum,QmY p d a b n hp hp32 hd (lt_of_lt_of_le hn hL),
  ZMod.natCast_mod,Nat.cast_sum]
 exact Finset.sum_congr rfl fun x hx=>by
  have:=mem_antidiagonal.mp hx
  rw [Int.cast_mul,Nat.cast_mul,hf x.1 (by omega),hg x.2 (by omega)]
theorem Qr.mod_eq {p L:ℕ} {f:PowerSeries ℤ} {a c:ℕ} (hL4:L < 4096)
  (hf:Qr p L f a) (hc:a % Qbk 12 0 L=c):Qr p L f c:=fun n hn=>by
 rw [hf n hn,←hc,QfI 12 0 L hL4,pow_zero,mul_one,Qo,Qo,
  Qdh 32 a L n (by decide) hn]
theorem Qr.mul_mod {p L:ℕ} (d:ℕ) {f g:PowerSeries ℤ} {a b c:ℕ}
  (hp:0 < p) (hp32:p≤ 32) (hd:d≤ 12) (hL:L≤ 2^d) (hL4:L < 4096)
  (hf:Qr p L f a) (hg:Qr p L g b) (hc:QQ p d a b % Qbk 12 0 L=c) :
  Qr p L (f*g) c :=
 (hf.mul d hp hp32 hd hL hg).mod_eq hL4 hc
open PowerSeries in
theorem Qr.linMulAdd_mod {p L s t:ℕ} (d:ℕ) {f1 g1 f2 g2:PowerSeries ℤ} {a1 b1 a2 b2 c:ℕ}
  (hp:0 < p) (hp32:p≤ 32) (hd:d≤ 12) (hL:L≤ 2^d) (hL4:L < 4096) (hst:s+t≤ 8)
  (hf1:Qr p L f1 a1) (hg1:Qr p L g1 b1)
  (hf2:Qr p L f2 a2) (hg2:Qr p L g2 b2)
  (hc:QdK p d s a1 b1 t a2 b2 % Qbk 12 0 L=c) :
  Qr p L (C (s:ℤ)*(f1*g1)+C (t:ℤ)*(f2*g2)) c:=by
 intro n hn
 rw [map_add,coeff_C_mul,coeff_C_mul,coeff_mul,
  coeff_mul,←hc,QfI 12 0 L hL4,pow_zero,mul_one,Qo,
  Qdh 32 _ L n (by decide) hn]
 change _=(Qo (QdK p d s a1 b1 t a2 b2) n:ZMod p)
 rw [Qis p d s a1 b1 t a2 b2 n hp hp32 hd hst (lt_of_lt_of_le hn hL),ZMod.natCast_mod]
 push_cast
 congr 1
 · congr 1; exact Finset.sum_congr rfl fun x hx=>by
    have:=mem_antidiagonal.mp hx; rw [hf1 x.1 (by omega),hg1 x.2 (by omega)]
 · congr 1; exact Finset.sum_congr rfl fun x hx=>by
    have:=mem_antidiagonal.mp hx; rw [hf2 x.1 (by omega),hg2 x.2 (by omega)]
open Finset in
theorem Qme (p d a:ℕ) (hd:1≤ d) :
  QbA p d a =
   ∑ i∈ range (2^d),
     (if Even i then Qo a i % p else (p - Qo a i % p) % p)*32^i:=by
 induction d generalizing a with
 | zero=>omega
 | succ d ih =>
   cases d with
   | zero=>simp [QbA,sum_range_succ,Qo]
   | succ d' =>
     rw [QbA,ih _ (by omega),ih _ (by omega),QcZ]
     conv_rhs=>rw [pow_succ,mul_two,sum_range_add]
     congr 1
     · refine sum_congr rfl fun i hi=>?_
       have hb:=mem_range.mp hi
       simp only [Qo,Qdh 32 a (2^(d'+1)) i (by decide) hb]
     · rw [sum_mul]
       refine sum_congr rfl fun i _=>?_
       have h2:Even (2^(d'+1)):=⟨2^d',by rw [pow_succ,mul_two]⟩
       have ha:Even (2^(d'+1)+i)↔ Even i:=⟨fun h=>(Nat.even_add.mp h).mp h2,h2.add⟩
       have hc:Qo (a / 32^2^(d'+1)) i=Qo a (2^(d'+1)+i):=by
        rw [Qo,Qo,Qc8]
       simp only [ha,hc]; rw [mul_assoc,←pow_add,add_comm i]
open PowerSeries in
theorem Qr.negAlt {p d L:ℕ} {f:PowerSeries ℤ} {a:ℕ}
  (hp:0 < p) (hp32:p≤ 32) (hd:1≤ d) (hL:L≤ 2^d) (hf:Qr p L f a) :
  Qr p L (rescale (-1:ℤ) f) (QbA p d a):=fun n hn=>by
 rw [coeff_rescale,Qme p d a hd,Qo,
  Qdy 32 (2^d) (by decide) _
   (fun i _=>by split_ifs <;> exact lt_of_lt_of_le (Nat.mod_lt _ hp) hp32),
  if_pos (lt_of_lt_of_le hn hL),Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,hf n hn]
 by_cases he:Even n
 · rw [if_pos he,he.neg_one_pow,one_mul,ZMod.natCast_mod]
 · rw [if_neg he,(Nat.not_even_iff_odd.mp he).neg_one_pow,neg_one_mul,ZMod.natCast_mod,
    Nat.cast_sub (le_of_lt (Nat.mod_lt _ hp)),ZMod.natCast_self,zero_sub,ZMod.natCast_mod]
open Finset in
theorem Qkx (p c1 c2 c3 d a1 a2 a3:ℕ) :
  QbE p c1 c2 c3 d a1 a2 a3 =
   ∑ i∈ range (2^d),((c1*Qo a1 i+c2*Qo a2 i+c3*Qo a3 i) % p)*32^i:=by
 induction d generalizing a1 a2 a3 with
 | zero=>simp [QbE,Qo]
 | succ d ih =>
   rw [QbE,ih,ih,QcZ]
   conv_rhs=>rw [pow_succ,mul_two,sum_range_add]
   congr 1
   · refine sum_congr rfl fun i hi=>?_
     have hc:=mem_range.mp hi
     simp only [Qo,Qdh 32 _ (2^d) i (by decide) hc]
   · rw [sum_mul]
     refine sum_congr rfl fun i _=>?_
     have hd:Qo (a1 / 32^2^d) i=Qo a1 (2^d+i):=by rw [Qo,Qo,Qc8]
     have ha:Qo (a2 / 32^2^d) i=Qo a2 (2^d+i):=by rw [Qo,Qo,Qc8]
     have hb:Qo (a3 / 32^2^d) i=Qo a3 (2^d+i):=by rw [Qo,Qo,Qc8]
     rw [hd,ha,hb,mul_assoc,←pow_add,add_comm i]
open PowerSeries in
theorem Qr.linComb3 {p d L c1 c2 c3:ℕ} {f1 f2 f3:PowerSeries ℤ} {a1 a2 a3:ℕ}
  (hp:0 < p) (hp32:p≤ 32) (hL:L≤ 2^d)
  (h1:Qr p L f1 a1) (h2:Qr p L f2 a2) (h3:Qr p L f3 a3) :
  Qr p L (C (c1:ℤ)*f1+C (c2:ℤ)*f2+C (c3:ℤ)*f3)
   (QbE p c1 c2 c3 d a1 a2 a3):=fun n hn=>by
 rw [Qkx,Qo,
  Qdy 32 (2^d) (by decide) _ (fun i _=>lt_of_lt_of_le (Nat.mod_lt _ hp) hp32),
  if_pos (lt_of_lt_of_le hn hL)]
 simp only [map_add,coeff_C_mul,ZMod.natCast_mod]
 push_cast; rw [h1 n hn,h2 n hn,h3 n hn]
open Finset in
theorem Qov (d a:ℕ) :
  QcN d a=∑ i∈ range (2^d),Qo a (2*i)*32^i:=by
 induction d generalizing a with
 | zero=>simp [QcN,Qo]
 | succ d ih =>
   rw [QcN,ih,ih,QcZ,QcZ]
   conv_rhs=>rw [pow_succ,mul_two,sum_range_add]
   congr 1
   · refine sum_congr rfl fun i hi=>?_
     have hb:=mem_range.mp hi
     rw [Qo,Qo,Qdh 32 a (2^(d+1)) (2*i) (by decide) (by rw [pow_succ]; omega)]
   · rw [sum_mul]
     refine sum_congr rfl fun i _=>?_
     have ha:Qo (a / 32^2^(d+1)) (2*i)=Qo a (2*(2^d+i)):=by
      rw [Qo,Qo,Qc8]; congr 2; rw [pow_succ]; ring
     rw [ha,mul_assoc,←pow_add,add_comm i]
open Finset in
theorem Ql7 (d a:ℕ) :
  Qcz d a =
   ∑ i∈ range (2^(d+1)),(if Even i then Qo a (i / 2) else 0)*32^i:=by
 induction d generalizing a with
 | zero=>simp [Qcz,sum_range_succ,Qo]
 | succ d ih =>
   rw [Qcz,ih,ih,QcZ,QcZ]
   conv_rhs=>rw [pow_succ (2:ℕ) (d+1),mul_two,sum_range_add]
   congr 1
   · refine sum_congr rfl fun i hi=>?_
     have hc:=mem_range.mp hi
     split_ifs with he
     · rw [Qo,Qo,Qdh 32 a (2^d) (i / 2) (by decide) (by rw [pow_succ] at hc; omega)]
     · rfl
   · rw [sum_mul]
     refine sum_congr rfl fun i _=>?_
     have h2:Even (2^(d+1)):=⟨2^d,by rw [pow_succ,mul_two]⟩
     have hb:Even (2^(d+1)+i)↔ Even i:=⟨fun h=>(Nat.even_add.mp h).mp h2,h2.add⟩
     have hd:(2^(d+1)+i) / 2=2^d+i / 2:=by
      rw [pow_succ,mul_comm,Nat.mul_add_div (by decide)]
     have ha:Qo (a / 32^2^d) (i / 2)=Qo a (2^d+i / 2):=by
      rw [Qo,Qo,Qc8]
     simp only [hb,hd,ha]; rw [mul_assoc,←pow_add,add_comm i]
theorem Qr.spread {p d L:ℕ} {f:PowerSeries ℤ} {a:ℕ}
  (hL:L≤ 2^(d+1)) (hf:Qr p (L / 2+1) f a) :
  Qr p L (Qh 2 f) (Qcz d a):=fun n hn=>by
 rw [Qb1,Ql7,Qo,
  Qdy 32 (2^(d+1)) (by decide) (fun i=>if Even i then Qo a (i / 2) else 0)
   (fun i _=>by split_ifs <;> [exact Nat.mod_lt _ (by decide); decide]),
  if_pos (lt_of_lt_of_le hn hL)]
 by_cases h2:2∣ n
 · have he:Even n:=even_iff_two_dvd.mpr h2
   rw [if_pos h2,if_pos he,hf (n / 2) (by omega)]
 · have ha:¬ Even n:=fun he=>h2 (even_iff_two_dvd.mp he)
   rw [if_neg h2,if_neg ha]; simp
open Finset in
theorem Qli (f step:ℕ→ ℕ) (L d lo:ℕ) (hL4:L < 4096) :
  QbS f step L d lo =
   ∑ k∈ (range (2^d)).filter (fun k=>step (lo+k) < L),
     f (lo+k)*32^step (lo+k):=by
 induction d generalizing lo with
 | zero =>
   simp only [QbS,pow_zero,range_one,add_zero,filter_singleton]
   split_ifs with h
   · rw [sum_singleton,QfI 12 0 (step lo) (lt_trans h hL4)]; simp
   · simp
 | succ d ih =>
   rw [QbS,ih lo,ih (lo+2^d),pow_succ,mul_two,
    sum_filter,sum_filter,sum_filter,sum_range_add]
   congr 1
   exact sum_congr rfl fun k _=>by rw [add_assoc]
open Finset in
theorem Qij (f step:ℕ→ ℕ) (L d:ℕ) (hL4:L < 4096)
  (hmono:StrictMono step) (hf:∀ k < 2^d,f k < 32) (n:ℕ) (hn:n < L) :
  Qo (QbS f step L d 0) n =
   ∑ k∈ range (2^d),if step k=n then f k else 0:=by
 rw [Qli f step L d 0 hL4]
 simp only [zero_add]
 set c:ℕ→ ℕ:=fun m=>∑ k∈ range (2^d),if step k=m then f k else 0
 have hc:∀ m < L,c m < 32:=fun m _=>by
  by_cases hd:∃ k < 2^d,step k=m
  · rcases hd with ⟨k,hk,ha⟩
    have heq:c m=f k:=by
     dsimp [c]; rw [sum_eq_single k]
     · simp [ha]
     · intro j _ hg; rw [if_neg]; intro he; exact hg (hmono.injective (he.trans ha.symm))
     · intro hnot; exact absurd (mem_range.mpr hk) hnot
    rw [heq]; exact hf k hk
  · have h0:c m=0:=sum_eq_zero fun k hk=>by
     rw [if_neg]; intro ha; exact hd ⟨k,mem_range.mp hk,ha⟩
    rw [h0]; decide
 have hsum :
   ∑ k∈ (range (2^d)).filter (fun k=>step k < L),f k*32^step k =
   ∑ m∈ range L,c m*32^m:=by
  have h1:∑ m∈ range L,c m*32^m =
    ∑ k∈ range (2^d),∑ m∈ range L,if step k=m then f k*32^m else 0:=by
   rw [Finset.sum_comm]
   exact sum_congr rfl fun m _=>by
    dsimp [c]; rw [sum_mul]; exact sum_congr rfl fun k _=>by split_ifs <;> simp
  rw [h1,sum_filter]
  refine sum_congr rfl fun k _=>?_
  by_cases hb:step k < L
  · rw [if_pos hb,sum_eq_single (step k)]
    · simp
    · intro m _ hm; rw [if_neg (Ne.symm hm)]
    · intro hnot; exact absurd (mem_range.mpr hb) hnot
  · rw [if_neg hb]; symm
    exact sum_eq_zero fun m hm=>if_neg (fun heq=>hb (by rw [heq]; exact mem_range.mp hm))
 rw [hsum,Qo,Qdy 32 L (by decide) c hc n,if_pos hn]
open Finset in
theorem Qdf (p L d:ℕ) (hp:3≤ p) (hp32:p≤ 32)
  (hL4:L < 4096) (hd:L≤ (2^d)*(2^d)) :
  Qr p L Qg (Qbf p L d):=fun n hn=>by
 have hi:2 % p < 32:=lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hp32
 rw [Qbf,Qij _ _ L d hL4 (fun a b h=>Nat.mul_lt_mul'' h h)
  (fun k _=>by split_ifs <;> omega) n hn]
 simp only [Qg,PowerSeries.coeff_mk]
 by_cases h0:n=0
 · subst h0; rw [if_pos rfl,sum_eq_single 0]
   · simp
   · intro k _ hk; rw [if_neg (Nat.mul_ne_zero hk hk)]
   · intro hnot; exact absurd (mem_range.mpr (pow_pos (by decide) d)) hnot
 · rw [if_neg h0]
   by_cases ha:(Nat.sqrt n)^2=n
   · rw [if_pos ha]; set s:=Nat.sqrt n
     have hh:s≠ 0:=fun hs=>h0 (by rw [hs] at ha; simpa using ha.symm)
     have hf:s*s=n:=by simpa [sq] using ha
     have hc:s < 2^d:=by
      by_contra hb; push Not at hb
      have:=Nat.mul_le_mul hb hb; omega
     rw [sum_eq_single s]
     · simp [hf,hh,ZMod.natCast_mod]
     · intro k _ hg; rw [if_neg]; intro hk; exact hg (by nlinarith)
     · intro hnot; exact absurd (mem_range.mpr hc) hnot
   · rw [if_neg ha]
     have he:∑ k∈ range (2^d),(if k*k=n then if k=0 then 1 else 2 % p else 0)=0:=by
      apply sum_eq_zero; intro k _; rw [if_neg]; intro hk; apply ha
      rw [←hk,Nat.sqrt_eq,sq]
     rw [he]; simp
open Finset in
theorem QdE (p L d:ℕ) (hp:3≤ p) (hp32:p≤ 32)
  (hL4:L < 4096) (hd:L≤ (2^d)*(2^d)) :
  Qr p L Qf (QbI p L d):=fun n hn=>by
 have hj:2 % p < 32:=lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hp32
 have hl:(p - 2) % p < 32:=lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hp32
 rw [QbI,Qij _ _ L d hL4 (fun a b h=>Nat.mul_lt_mul'' h h)
  (fun k _=>by split_ifs <;> omega) n hn]
 simp only [Qf,PowerSeries.coeff_mk]
 by_cases h0:n=0
 · subst h0; rw [if_pos rfl,sum_eq_single 0]
   · simp
   · intro k _ hk; rw [if_neg (Nat.mul_ne_zero hk hk)]
   · intro hnot; exact absurd (mem_range.mpr (pow_pos (by decide) d)) hnot
 · rw [if_neg h0]
   by_cases ha:(Nat.sqrt n)^2=n
   · rw [if_pos ha]; set s:=Nat.sqrt n
     have hi:s≠ 0:=fun hs=>h0 (by rw [hs] at ha; simpa using ha.symm)
     have hg:s*s=n:=by simpa [sq] using ha
     have hc:s < 2^d:=by
      by_contra hb; push Not at hb
      have:=Nat.mul_le_mul hb hb; omega
     rw [sum_eq_single s]
     · rw [if_pos hg,if_neg hi]
       by_cases he:Even s
       · rw [if_pos he,if_pos (Nat.even_iff.mp he),ZMod.natCast_mod]; simp
       · rw [if_neg he,if_neg (fun h=>he (Nat.even_iff.mpr h)),ZMod.natCast_mod,
          Nat.cast_sub (by omega:2≤ p),ZMod.natCast_self,zero_sub]; simp
     · intro k _ hh; rw [if_neg]; intro hk; exact hh (by nlinarith)
     · intro hnot; exact absurd (mem_range.mpr hc) hnot
   · rw [if_neg ha]
     have hf:∑ k∈ range (2^d),
       (if k*k=n then if k=0 then 1 else if k % 2=0 then 2 % p else (p - 2) % p else 0)=0:=by
      apply sum_eq_zero; intro k _; rw [if_neg]; intro hk; apply ha
      rw [←hk,Nat.sqrt_eq,sq]
     rw [hf]; simp
def QW (p d:ℕ):ℕ→ ℕ→ ℕ
 | _,0=>1
 | a,k+1=>QQ p d (QW p d a k) a
open PowerSeries in
theorem Qb6 {p L:ℕ} (d:ℕ) {f:PowerSeries ℤ} {a:ℕ} (k:ℕ)
  (hp:0 < p) (hp32:p≤ 32) (hd:d≤ 12) (hL:L≤ 2^d) (hf:Qr p L f a) :
  Qr p L (f^k) (QW p d a k):=by
 induction k with
 | zero =>
   intro n _
   cases n with
   | zero=>simp [QW,Qo,coeff_one]
   | succ n' =>
     have ha:1 < 32^(n'+1):=one_lt_pow₀ (by decide) (Nat.succ_ne_zero n')
     simp [QW,Qo,coeff_one,Nat.div_eq_of_lt ha]
 | succ k ih=>rw [pow_succ,QW]; exact ih.mul d hp hp32 hd hL hf
theorem QhD (p L:ℕ):Qr p L 0 0:=fun n _=>by simp [Qo]
def QbW (p d a b:ℕ):List ℕ→ ℕ
 | []=>0
 | c :: cs=>QbE p c 1 0 d (QW p d a cs.length) (QQ p d (QbW p d a b cs) b) 0
open PowerSeries in
theorem Qeq {p L:ℕ} (d:ℕ) {f g:PowerSeries ℤ} {a b:ℕ}
  (hp:0 < p) (hp32:p≤ 32) (hd:d≤ 12) (hL:L≤ 2^d)
  (hf:Qr p L f a) (hg:Qr p L g b) (cs:List ℕ) :
  Qr p L
   (∑ j:Fin cs.length,C ((cs.get j:ℕ):ℤ)*f^(cs.length - 1 - j.val)*g^j.val)
   (QbW p d a b cs):=by
 induction cs with
 | nil=>simp [QbW]; exact QhD p L
 | cons c cs ih =>
   rw [QbW]
   have ha:=Qr.linComb3 (p:=p) (d:=d) (c1:=c) (c2:=1) (c3:=0) hp hp32 hL
    (Qb6 d cs.length hp hp32 hd hL hf) (ih.mul d hp hp32 hd hL hg) (QhD p L)
   have heq :
     (∑ j:Fin (c :: cs).length,
       C (((c :: cs).get j:ℕ):ℤ)*f^((c :: cs).length - 1 - j.val)*g^j.val) =
     C (c:ℤ)*f^cs.length +
       C ((1:ℕ):ℤ) *
         ((∑ j:Fin cs.length,
           C ((cs.get j:ℕ):ℤ)*f^(cs.length - 1 - j.val)*g^j.val)*g) +
       C ((0:ℕ):ℤ)*0:=by
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ,Finset.sum_mul]
    simp only [List.get_eq_getElem,List.getElem_cons_zero,List.getElem_cons_succ,
     Fin.val_zero,Fin.val_succ,Nat.sub_zero,pow_zero,mul_one,
     Nat.succ_sub_succ_eq_sub,Nat.cast_one,map_one,one_mul,Nat.cast_zero,map_zero,zero_mul,add_zero]
    congr 1
    refine Finset.sum_congr rfl fun j _=>?_
    rw [show cs.length - (j.val+1)=cs.length - 1 - j.val by omega,pow_succ]; ring
   rw [heq]; exact ha
def Qck:ℕ→ ℕ→ ℕ→ ℕ
 | 0,lo,_=>lo
 | d+1,lo,n =>
    let mid:=lo+2^d
    if mid*mid≤ n then Qck d mid n else Qck d lo n
def Qbv (n:ℕ):ℕ:=Qck 6 0 n
theorem Qkv (d lo n:ℕ) (hlo:lo*lo≤ n) (hhi:n < (lo+2^d)*(lo+2^d)) :
  Qck d lo n*Qck d lo n≤ n∧ n < (Qck d lo n+1)*(Qck d lo n+1):=by
 induction d generalizing lo with
 | zero=>simpa [Qck] using ⟨hlo,hhi⟩
 | succ d ih =>
   simp only [Qck]
   have hb:lo+2^(d+1)=(lo+2^d)+2^d:=by rw [pow_succ,mul_two,add_assoc]
   split_ifs with ha
   · exact ih (lo+2^d) ha (by rwa [←hb])
   · exact ih lo hlo (by omega)
theorem Qmf (n:ℕ) (hn:n < 4096):Qbv n=Nat.sqrt n:=by
 have ⟨h1,h2⟩:=Qkv 6 0 n (by omega) (by omega)
 unfold Qbv
 exact Nat.eq_sqrt.mpr ⟨h1,by simpa [Nat.succ_eq_add_one] using h2⟩
theorem QkH:((17:ℤ):ZMod 17)=0:=by decide
theorem QiE:((23:ℤ):ZMod 23)=0:=by decide
theorem QkG:(17:ZMod 19)^(19 - 1)=1:=by decide
theorem QnO:(11:ZMod 17)^(7 - 1)=8:=by decide
theorem QlZ:(13:ZMod 23)^(10 - 1)=3:=by decide
theorem Qox:(-1:ZMod 17)≠ 0:=by decide
theorem Qnl:(-1:ZMod 23)≠ 0:=by decide
def Qez:ℕ:=0xf2816408428409800a4e329d486b0a410148198cf818305a8ed3156813a0a180c550dcb22c2f698ee41041
def QgS:ℕ:=0x200b6d482aa14b2c4713bc6251c5540a81251a658cc84948a2b90a145e90d0542a4a15124c7b1c8ada548a994a1d837096cb406a3d6029b2b2750e513cc591545786c21cc2ea1e5339967999b688ed64b52d82109650e1
def Qea:ℕ:=0x196b0d6ca90e099d5143824ab4a16104ae32ed58dad209ca683e7490ca4105e5846a1306cf42cab4a2c4b2dc11d0a2330e5a81265805159d6212e212291331ac6455c13850ea1912845d693d8f015f5b0a089442e41041
def Qdq:ℕ:=0xd3accf7b8c56b50c3a810218e6308e57313023c501c1a53104a8358b0bde571c882b0883a944595415b92d1a1ee6b60b539607006d198a47a508299261bc2b606077356d5c00c2be0f18a02340a2388212b950489876ac22205885182300d0a229850a48e384a83c170585a1705a98182402961135eb3bcc84090610deb5858d6adc90b9c7038203bd0d2192a0a0e72b12e5104368e092b5ef8154c4c046614902c1653a94b29508221246860d7394b8000d11068118ab31d4d5b0af609626061061de2320430a9251b8c85c0c1324444854b2a1860accd7a607800ad129c7238e30a54f6b1666c1654ada8710cd82c0d3a04b4348f608d0409c3496085846432dc67b4670352780c6f219657a0ed7b5cb53d9060da8311e651d470bc457354b2c028399072954b5a0476adc779d01
def Qb3:ℕ:=0x5640a4295a53ac4700c073212b0315043d056a5ea0b9e970c257a6103b56e30daa01d878256e309c54ade648d296899031c26034002bde059a040200e6150e7b4ec789700bce86a9086c0437bccb39041780e84a42b740cd341a2091845308d1b144030472246e50d6e781a5708ea42c822b0052952613c050a00c0bc2678c074212a03a10634f05ad4d13a01219a3325e42a5e73280f41125811cc0b8246c08652c8a7bd875b40f7a92a78c63385423046a62169180471b9267a8ee588c2724a0499626807060183219ec33dc939905328c96ac81009103948e71d288207002e0980c623980e0a96658188531ad4c18c0152f108637350c330832204a5a02563d4c70d660c2016214d2952a4102479086682007b604331eb09009420a44b5071286662d0c1304f0012211de911521
def Qcm:ℕ:=0x4e0c338ec7d5f6795728446e486a90c0e432ca7325347b090995b3136928268c40d210528a83266559158da6e72deca3cd59204462567312307098601ce06d5cb294b59aa768d44cab56878ab10ac8ea1e965964308d341507219ea31d0716496b195507342c2986810ea5422c8218aa7228e9560d051ac702b654c4334d4a5362a7ae13a2ec864db091eb22d0ee15a2b4c98e25ac60d0aab06642410811825831f5299c268d899982d949b54c661980f259c9428d758352953eb3704758caca9a60c42092696c520c4d806d502407ac0b084e763c149945e752eaf728cc6c1d358d63251464bce8048e66bda91cecb98eb4abdea536a878ac4725a4892b45c5ae59d29838cc651cf5bdd564a6548633aa02d93867b50c3822a82198230842289c48110072db22cd8aac5564bd963890242c31359af1150f094c1ac92d7328c3da32ab909692671d0908cd921b021b28867d5ee9b0b5910674c206500eb8d5763b1888466e55a230d2d250ed132e30630480964812a4e3b6cc059c37298a9ce6874152b39eb339e6b29046a045254420a44d356a1049540d5892cd153286c94a250b51519db0759a9a9e6f5b1b308ec62a0c62a5cb0d0aa6220419134ab949a32cf2d4c544e4da1ec39204280a044827272ab62da029c5ef8be213348c7ca8949ed074881598ee255276980b3d888ab9e3b48319c0888a16e631e35a9c86ca8ba1964914e21b4e1350e97556c31595541e953c9309a461aeca91134a248f395cd50e42810125d9e2abca1630c9540c1138e712de8a0cd16a24e20d6832c4488981b24ec8d5a92cc469a9341be2d08932788a1225a1a1e680c64e0a2648046c3a5c65d0ad84a0118548aba4443066b34c142284219819104148501
def QeZ:ℕ:=0x392573ab59a4867ac560ba8f8906e31aac0a96d5087520dc51b1c3794364bc45b2aa40154f4450c80e6b295aa8886e9894750eb664a74922354c505042a0826906bd134302153da382cac19d0469cae0c1279c8f624d641960b818e6a95c9904e2a5ac4220ce6cd811b12a30cf5736a7640f0b3125042748804611171a0a02b44ae50d076a88fa55818c246a4a22786b43857255485615af10d076bd4e6a4c709871585f562966a36123d0ea5be22902a5846cf6a8930d936b586b0ca873888a209914d1cd4b0463ccad4cec303c0714da64350a5becdb0555b084c34956619a9b166c7cab1598ae01aa65b8617105240d683592412c6319c8378986110ac9d5a28b97049dc52922f2a0b4904314cd411acd12cd932594290d55735eba4df2145f38dac08ae47692549ba018d9cfaaa0a0aaa453993a84a38324c9256d11843ad65114a3074d09a40e42d891619122492339088a0e933a26d5c127b02b6624a665a540b82fb366d338947548751da158cca2b0eb7b6c329ac505629a1d2f3b5041becd99d5054467248e960eb370943455f08319601935425ad69273a329382cad32cc7634cd7b185542839a1d524e6a70dca13e30395b195832a563119c4409a2c5854a33e53325ac3c1f23453668248884466c90843856558a6aadd218a76352c1689ce9da223a56fb3411ad5b5149e9104610bcee291ea718680c9f162c244b66f3a6921a8ad742a98a4a292e537aca4b596b330f66288a6c4690b9c353182aced04a00b55662121ab9469183e8269eb5788619d14660e287166a939eaac509b52b492641690ac43128158b43297419d634898c0c28a854e2230524d205abe25295a540422a4ece19cb3819872195630c36735cd3a1e95d201
def Qds:ℕ:=0x12d22c80d14d7561c2a788cb3c98b22c8674153615f61548e892c640e4a20d8892a09b55728da735904690e94029e329523712b6348b19042a715cbb404844062ac6a078868ac556b3d0d759ce2bc0819143abe2752e3211de06461555048789aa70dc73d4f059275a0dcd22914b0d9169c4eb520739ad6aa40f2bc8c83eca48ec371ac802cf65c13235a3361264acd969a9504d00c7be6f8b6345d9b0a49e3ac5f63a4969b414ab50870822610ec2326173c401b8543b56f91562b19d02996aa9c2ca84558066a6d2807d24212a8d5d1a57b042931209000f1214e192478c8d14ce632acd1a9d2ea219160e038a4299b2889d861916b16cda870cb2941a203c737d2cf22dc0a81b211e27a268e23867829e6145049a2abb3262b16d3911284a8298da8f339239197414aa72c0637a1c8899d35c8343a85649da133991aaa5611d15752a58350a2d9cd04c6b9c86e5d66d0426bb3a7674a2e2da538b2451ac0a6342328d49ad669a85310d82c3a6a522dad10ca8b2dd408c52ad569500489488a85221554f594489a15041be2958dcc4a4f3912722c9f53494aa02482044d9ce149b449a19b038240880507a9a460a149b0b091a8f434d4812a243623a26b301ac37c9165961581e5114e627a2c51ac906cdb47a6a1059715b0e02914b636a60922e88ab50952248dcf040a670a0c0c6864d4c69b0d369e27829c391aaa30506b044d4ba857144569deab01a8a9489ac2c520c82000551bc1331e441820b514d44827411249545643aab2300adaba721ca8471512731b2920e352d8d3284933c01646695b495001b4a8d4f11d451b993a16c832df10ca543150d0ca021ac4a5aad353229606669c812600f61568869a892c8ad2ac03841558c861
def QbP:ℕ:=0x3a4500092441ea648e94164e5280c09c870a025718eb0bd828300d8380d4818d2be50494a31a1ae5a80354423385c3832207952712dce631e57a046210025c1d2305ab04561621ab02588949af49a028b4ab6413278d6b5322252c8568951694684000031d218c9e06a0a8281c61c9c08a5c8228a30a00684a12034c7199887ca4f10d2780d6f690640a129629206956c01c625240572a07900244c64f71cad18c217418303e2161408538cf790e27be4380dc9131040400932c903806a9386e182113250a4b9e909d6d044323086b340265980e51da0545101b4024956d28e0313961390e69062412dc02898b3456c5c9ac3490a0480e19da93a9628806c7a94a014e323da9409ec18885410e57b4c192deb1022b708b0900918054c829652b8802246761a200ac402062c5896c08c08798ec51c7161c08048ca491297ca478aca66b00671640096280846e52e086060032d0e638c71a0472b5c9329ca02623099d070c67598c422c8f499828346800dcf011689022250c443c42a396064090088132601ee9200e0898039c0a28148235a41be0783dcc1b4c27918933430439d060960188c368888344c56a81101c51230425ca2669d440c59101c4d8824e31a4b3118b4050c28cc3125803ca416c929001b17322a4ac8e0a4ee6ba02780c5224c5731ca4004c2b80b03c493404121a0e0a1f12c80c1bdc74998283483435203316b289860ae444841153a0a33005491ef048ed921040012d8c9cc8c0ef13ca11bda77902c1a406111707b581100ab831685bceb0a528905866c56d21062331248ca2901800491ec39ca68c028638af93cee448800b8c24998d82420298069298614a2300e0e385311ba034308402512395ef014264c5af5a9c33c031205835220b70002638913bda280021114eb290b110a096c5ea3ad0a6962100010549000480091ca02a94c8bdc10b1484b582711b18307218922425807b5f0148668b0c0108d20a60f70551220e6014927a9290322718c444b86a31c2d8b4299183053ce88a80a0384f100507ca44000a48ca2f1c2213112a7852a5c103794673000d6300c8a0427454652dc72404559a4688db15ad7224880499638364110c104917128e2b0b4ef7454331e084814c0040e3a0e1900462c4e249c128a54023cad19d488050c200cf1058a8364112c6b93041104210a4ea92cae6a9ab00c00724446020a294ac5c5a459c5081c28140ed53d8d838004b84d1b9867801068dc542230731c932c803ba516b96504a4a3250e831e74944b2888d5b40d2c1034ba0360da32010753885499c2949ab6052b1a0cf10a2b9482b209453c508001e130128018c01a203498d289c4833c270bdc44a600431e2196070118f7b42190ca14216f708a30a484925500296e0446a5a5ed648eb9184e781908890d08d61719a4500eb630cc328ce7a6020320a40ca93b0e57162152c0b3c0116b20558067101406b0ec0a04c7c5e8329c931d4621900421ae521a05396749e2982863140271114f10a280bdc80082462906380120392e381ea0222429cac889c98c170380e33a185845f1208c6791917b40e12dcb6b023180c1324112294e1b962014652280c5aca99044e4c4cc29c4288e2022ce6511b15a88573ccd4900d3324f284a7730667422102c882ac686998d7088432440731e69216f2b8c05884d18046818c30b9b158c841c90f4198f80e5168d2b009712880142dd13a58a52901040c0301e0830a12222274492388608c0c6200f21bdb149912824870916a7b629140a88296f040c4010cf905ca6aa4341c0d2312261947914460c55230043884307442b8bd837a00c6b921019827c8602b5e86b00f6aa2152c816846a53a0b080640290c611f07a24d2b5605b566040254c08950171594ca1b88742ced8b64358c2301d65108cb6ad2f3accb395880040810123149e829ca41808241dcf884214bce3190708398a1b4cb138103b4211100b2320e1888a0a4854054b9448501c002312c62209798404b92059de980e4773ce82a0e4818125b80a491ec3a65000d25644e67462e52c8300471839624160c525ae631e208146746052b5cd23da721a4152148134e4180864bd603b40610d71090cf13c310acf1385511aa019000020522648e0918122c45219dca8a64883e4473daa80ded208474199200db062ca34b161108c08a08f805416a96b0120c7412d88226916490450a59d4d88c23794eb53d4b421a800cc8790027bda128dd05aa2b5c22172c8e3a8656ad857808c4a440581e909ca8490525a9cc1c0256198e50db15890c1b882019858b4a71052889006282260c5cf2c5516c601001a230052649ea1a0a42a82d39c520c143204e04bda182dcc934064258a7b42342cab4a028708a10c20b9054e8154503060025e874a0c9144e0c4ec5884589da87180663d9160402048ca4920d7ca43680a1532261aa2352d283864b6b905200683310e630e57a0462c5a2329cd30c0121a03521ab5940823885499828342110d2b4216510a210ad253854569501
def Qeb:ℕ:=0xf001ec438e91080078caa4000e8c06510d2e718cb7850f9019213a000304b0314c04609895ea0bc22610af30a2384463000e040006008e07016e8010200030098c30258668400624e8890001302c031ec73d103c1720bc51300a048a2903d2902e236b980085c92c0aa0443002e45124d178d238820718806239126144b01dc05bd0060c900b4224b8113040f41cc3002308100008992780a0830227a0270b52d28d20589053000b039000144a395d22ad0f2a5a023c26301e4009ec83d85600110280918004781454150b02c2008e4b500cb30963330e07a90b6302e031712b40940c4a11c220000e6022783531042238000d080e9280a7831e4780300a460518c6881a54a0040250303006294ac7c50e08da60b492038a41880042c6572dee439c81080d00140430308c0250006150e4b7890e481928a6113b02f394a14be094822203c084b9f2305eb43d9100c804018010980001ef030a222c4008d232c8c10050530dca692000302e0316d29d0031a320002e92922485ec43c0b621a182401088002a0a56b22e7802a08ccb780c778600188066b9060302b031cc7c60840c0a03c224c8a2485eb834c77022d010ed08412081c0415208c04a18cd07406c88c054c4088ba0029406730b253d06026200bc301b842305aa82c6c00008800120040d52de5401f16802a098d1724cb0020c3398c8810e71467631ea2ac0980e2c13e40300af4862b44646021a082400084e94c0a0830068804712583780ca00a0a3300a2381003041600a603e040808609c2f4b8a2904060352b72c0f038090880f78145030f27ac251186628d2f88a00631928920b00027730022be12025ea0c4443380e3122f43cca2800080006085802ad6e430a2680230c240524062050a33ce27aa003b026014a60350080e250bc30190a23056143d29041ab42400101cd2a1ca2b071880450a4cc780c7885076180d0250f6300b0154a7bc0a8981113422638b03000343c64381e0439c008c097ac01814228a02e00cd000e4a885054bd818ba030302f631452c6000a5a60342e325e218a266c4c20000c4019208404701e5414ce2002510d202b0c768508339c67800b3942b031e803509541e10bc423154f4862702cd2002202b987104f22a0a7430c48ac310b06078d2678605184080251003046030a00b51088c0613c314b9c43044a4358f00223424e908983080a5431117a0250813128ccb889074c40c7ba060302b3b00a2be0919a240bc22339523062f44461
def QeJ:ℕ:=0x210f44562580ac5840f5a58468c27480b27bcd042508324411444f94a4c3c5600ac210a42241908911518c8232908463a2740c2362161235b041caf484e61be521240708c4e80846948ab4b803410aa3242c08442789526c8c17a52d325d01a4627b5a40a9a45b5ce8a0ca43a2b091836c0a41380b908e670067144281bd67818703b92d13c835980d5282e7a50f58de0098487c8c3191ae4ada4141ea7256d48162424800416b4b50a590a83bd81504f18c48c512105c4b051865598604a6033c5cd200cb8aa458410981464081a1929806ba127180490c465218f5392d8adef344ea60508440695903131d2820e4e23a48844018b5258b0b27a4ca19412092435a80c28cc71b54e591877b5c109641484cc79cee4a96c126482b1b048ded3004e5150a8be1143892781412a5c12c20b908aa59da52b42a9322d2c8ea60da40460f5364a5b5a33062469c6c2154803c8c4c6451c845048b1520ea045aa70d2a604f11a964611076098f930e90c1ee5bdc6430315420c1b94281da12bce142a090a020621245c87241872594111446660c518160f3b42189d6e691a92c88d12c232b20211d6092e0c1c9eb229d188c100a088039883121121d66831ca810e918caa7bc454a60d21010445c6200a9688cb63da48015010a0651184300862a8f1730713262d6b926739ce82170281cc2016c1406d8c14c449e27418b702459208f6bc00221e4780a4009c20382b5a1041b568314104b8612422940632240818480081d901040172541248a92292f90c8c34a2d0a8806c49144a262c0e43a5e65b46c398ec62d482a92f3ae048ba0e688c02c86322dc40b571711ad5a8a84404e0a00a92cee411cd69563525a10c0e46480a0116b795208360f5b421024ae3ae2d828215a1c54290a3b2406400b601cb120a642a457a4a05004a7c50c20531334412c82b60c27185c11c12f625484919212610828271981121e0501e2370407814a0829a6689408952a5ac2d7a5c61444d1b46973c0812ca20a44208ced38dd06a8a248cf0905404a8000c54e8a8ca2c59010d0f51e4d30d32945855403151932898722a60c841f1335aa03dc032def1b5ef0ac0250ce23218c51dc02bc4683d81110cd4b1ac234ca425c33c22968ccf100820c125505a78242d620ef929612008c809b0299f1309c42450a1c20351d10610697acad12c0f501c4604263088a0a4ae4b84c6260b0a90532a0a026232b12d1b62b64827125028196f01c607992003a2e320ac72571525a6832095a0887100d6850a21a0e63e003808c3464a848d2111d2081420b9616b42473c61642523408f030e76990822149515e552189124d2694461c404829a44a0c26c8c27a08e59d2d0c8c8394a3208120b4a95296a681610be41804434b48280890794b089409000cd495d1638423b943590a391c245a04d0a94b934868b4727a5c45094a51a265a58203c90904ed021436a04d0188c2a4e30adc3789107020e1c1527942f129af8950b41d8680d637b9e551069928a534a472be4c080467c180649104b6278c5678b94d0a0d043cec3b0a33bd0901dca0904431c3190e0090dae23dc184810225a5804f13140b79c67230511218463c892884f2b0a902d2e11ca56146c1259054621118b05b52c41c2458089441e27258260207415a52464f4a4e07b8e812000448ef19cc27a9684c0eb18a26240a50a8c9881415190863de91ad03934a900d8542c23040af59c66425c4598a9228c72040469c2b0b164128041822363c91809506a8ec231c8905ec920807860884021738e271e0e29d4d4849229d438816e5396c1b18f0b62b698027bd4d0c8a0720062ad67208297b40f1b9271ca032b4a1340853b8925c4e322052225f140c3290949610864a1a031d0883c8723a40810c258d286818f2c11033582101455004d4ba474c5288ad8423629815e54b10c6222f42a32185d060c896996f718671062a00a27130525182863d4952d4d814ea4c50f6a172649a248c923c8642a22d8b9ee1242b7494b31c03491af644a0639448104860632931b00914809dcd70a264848b59e2c09227649a01ba503a22b8bc916992150d32628b24300472e0e80444601090b1ea88c647ad900352a8a8f2742513b12e0c48549de759429194cc048c7185ef9456f4818a4984c6882201c320204f939cc4b1b0436013c467938c4649e62945084987239cd1c0c12822a6910d531ca03a2e5348b2085169ceb5362b93d917b501729266ad661924d310d058a29821254316d449821208c4256f33a00314d159c61390257c5690a4c463441625b249870006453a18801e43930e138c0d2b86882d718c2224116e6b8034bcec6b58e1264b701321151113907908a000cc590c4b5a46a3c20968546439eb30a41192089098c624861022d29945841057188a4b90b61172799c2528ea280c8149af522042122734463715c3240502450c198621bd0e0252e2ad2e3254d4b1f08290e63e040b042486094a5a0088e520a447a08559960540e31c98b6b56f625c623903
def Qfh:ℕ:=0xf298c1
def Qfe:ℕ:=0x58d35d181
def Qfr:ℕ:=0xe01180
def QfP:ℕ:=0x2c13aa200
def Qfi:ℕ:=0x1a506c9c600da0
def QhX:ℕ:=QbI 17 69 4
def QhF:ℕ:=QQ 17 7 QhX QhX
def Qhe:ℕ:=QQ 17 7 QhF QhF
def Qii:ℕ:=QQ 17 7 Qhe Qhe
set_option maxRecDepth 2048 in
theorem Qk0:QQ 17 7 Qii Qii % Qbk 12 0 69=Qez:=rfl
theorem QoH:Qr 17 69 (Qf^16) Qez:=by
 have h1:Qr 17 69 Qf QhX :=
  QdE 17 69 4 (by decide) (by decide) (by decide) (by decide)
 have h2:Qr 17 69 (Qf^2) QhF:=by
  rw [pow_two]; exact h1.mul 7 (by decide) (by decide) (by decide) (by decide) h1
 have h4:Qr 17 69 (Qf^4) Qhe:=by
  rw [show Qf^4=Qf^2*Qf^2 by ring]
  exact h2.mul 7 (by decide) (by decide) (by decide) (by decide) h2
 have h8:Qr 17 69 (Qf^8) Qii:=by
  rw [show Qf^8=Qf^4*Qf^4 by ring]
  exact h4.mul 7 (by decide) (by decide) (by decide) (by decide) h4
 rw [show Qf^16=Qf^8*Qf^8 by ring]
 exact h8.mul_mod 7 (by decide) (by decide) (by decide) (by decide) (by decide) h8 Qk0
def QjI:ℕ:=QW 17 4 (Qbf 17 5 3) 4
def QiG:ℕ:=QW 17 4 (QbI 17 5 3) 4
set_option maxRecDepth 8192 in
theorem QnC :
  QbW 17 4 QjI QiG [0,0,13,4,1] % Qbk 12 0 5=Qfh:=rfl
theorem QmO:∀ i:Fin 5,QY Qez (17*i.val) % 17=QY Qfh i.val % 17:=by
 decide
open PowerSeries in
theorem Qkw :
  ∀ n≤ 4,(17:ℤ) ∣
    coeff n (Qcq - Qd^2*(13*Qe^2+4*Qe*Qd+Qd^2)):=by
 have hX:Qr 17 5 Qe QjI :=
  Qb6 4 4 (by decide) (by decide) (by decide) (by decide)
   (Qdf 17 5 3 (by decide) (by decide) (by decide) (by decide))
 have hY:Qr 17 5 Qd QiG :=
  Qb6 4 4 (by decide) (by decide) (by decide) (by decide)
   (QdE 17 5 3 (by decide) (by decide) (by decide) (by decide))
 have ha:Qr 17 5 (Qd^2*(13*Qe^2+4*Qe*Qd+Qd^2)) Qfh:=by
  have h:=(Qeq 4 (by decide) (by decide) (by decide) (by decide) hX hY
   [0,0,13,4,1]).mod_eq (by decide) QnC
  have heq:Qd^2*(13*Qe^2+4*Qe*Qd+Qd^2) =
    ∑ j:Fin [0,0,13,4,1].length,
      C (([0,0,13,4,1].get j:ℕ):ℤ) *
        Qe^([0,0,13,4,1].length - 1 - j.val)*Qd^j.val:=by
   simp [Fin.sum_univ_five]; ring
  rw [heq]; exact h
 intro n hn
 rw [show (17:ℤ)=((17:ℕ):ℤ) from rfl,←ZMod.intCast_zmod_eq_zero_iff_dvd,map_sub,
  Int.cast_sub,sub_eq_zero]
 have hT:((coeff n Qcq:ℤ):ZMod 17) =
   ((coeff (17*n) (Qf^16):ℤ):ZMod 17):=by
  simp only [Qcq,coeff_mk,Int.cast_add]
  split_ifs
  · rw [Int.cast_mul,Int.cast_pow,show ((17:ℤ):ZMod 17)=0 by decide,
     zero_pow (by decide),zero_mul,add_zero]
  · rw [Int.cast_zero,add_zero]
 rw [hT,QoH (17*n) (by omega),ha n (by omega)]
 have hi:=QmO ⟨n,by omega⟩
 rw [Qb4 _ _ (by omega),Qb4 _ _ (by omega)] at hi
 rw [←ZMod.natCast_mod,←ZMod.natCast_mod (Qo Qfh n),hi]
def Qd2:ℕ:=QbI 23 139 4
def QeK:ℕ:=QQ 23 8 Qd2 Qd2
def Qkg:ℕ:=QQ 23 8 QeK QeK
def QjK:ℕ:=QQ 23 8 QgS QgS
def QlO:ℕ:=QQ 23 8 QjK Qkg
theorem QlK:Qr 23 139 (Qf^22) Qea:=by
 have h1:Qr 23 139 Qf Qd2 :=
  QdE 23 139 4 (by decide) (by decide) (by decide) (by decide)
 have h2:Qr 23 139 (Qf^2) QeK:=by
  rw [pow_two]; exact h1.mul 8 (by decide) (by decide) (by decide) (by decide) h1
 have h4:Qr 23 139 (Qf^4) Qkg:=by
  rw [show Qf^4=Qf^2*Qf^2 by ring]
  exact h2.mul 8 (by decide) (by decide) (by decide) (by decide) h2
 have h8:Qr 23 139 (Qf^8) QgS:=by
  rw [show Qf^8=Qf^4*Qf^4 by ring]
  exact h4.mul_mod 8 (by decide) (by decide) (by decide) (by decide) (by decide) h4 rfl
 have ha:Qr 23 139 (Qf^16) QjK:=by
  rw [show Qf^16=Qf^8*Qf^8 by ring]
  exact h8.mul 8 (by decide) (by decide) (by decide) (by decide) h8
 have hb:Qr 23 139 (Qf^20) QlO:=by
  rw [show Qf^20=Qf^16*Qf^4 by ring]
  exact ha.mul 8 (by decide) (by decide) (by decide) (by decide) h4
 rw [show Qf^22=Qf^20*Qf^2 by ring]
 exact hb.mul_mod 8 (by decide) (by decide) (by decide) (by decide) (by decide) h2 rfl
def QjD:ℕ :=
 let t23:=QbS (fun k=>QY Qea (23*k)) (fun k=>k) 7 3 0
 let t4:=QbI 23 7 3
 QQ 23 4 t23 (QQ 23 4 t4 t4)
def Qjf:ℕ:=QW 23 4 (Qbf 23 7 3) 4
def Qim:ℕ:=QW 23 4 (QbI 23 7 3) 4
set_option maxRecDepth 4096 in
theorem QoG :
  QbW 23 4 Qjf Qim [0,12,16,16,6,21,22] % Qbk 12 0 7=Qfe:=rfl
theorem QmZ:∀ i:Fin 7,QY QjD i.val % 23=QY Qfe i.val % 23:=by
 decide
open PowerSeries in
theorem Ql0 :
  ∀ n≤ 6,(23:ℤ) ∣
    coeff n
     (Qb0*Qf^2 -
       Qd*(12*Qe^5+16*Qe^4*Qd+16*Qe^3*Qd^2 +
        6*Qe^2*Qd^3+21*Qe*Qd^4+22*Qd^5)):=by
 have hf:Qr 23 7 Qb0
   (QbS (fun k=>QY Qea (23*k)) (fun k=>k) 7 3 0):=by
  intro n hn
  have hT:((coeff n Qb0:ℤ):ZMod 23) =
    ((coeff (23*n) (Qf^22):ℤ):ZMod 23):=by
   simp only [Qb0,coeff_mk,Int.cast_add]
   split_ifs
   · rw [Int.cast_mul,Int.cast_neg,Int.cast_pow,QiE,
      zero_pow (by decide),neg_zero,zero_mul,add_zero]
   · rw [Int.cast_zero,add_zero]
  have hc:=Qij (fun k=>QY Qea (23*k)) (fun k=>k) 7 3
   (by decide) strictMono_id (fun _ _=>Nat.mod_lt _ (by decide)) n hn
  rw [hT,QlK (23*n) (by omega),hc,Finset.sum_eq_single n]
  · rw [if_pos rfl,Qb4 _ _ (by omega)]
  · intro k _ hd; rw [if_neg hd]
  · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
 have ha:Qr 23 7 Qf (QbI 23 7 3) :=
  QdE 23 7 3 (by decide) (by decide) (by decide) (by decide)
 have he:Qr 23 7 (Qb0*Qf^2) QjD:=by
  rw [pow_two]
  exact hf.mul 4 (by decide) (by decide) (by decide) (by decide)
   (ha.mul 4 (by decide) (by decide) (by decide) (by decide) ha)
 have hX:Qr 23 7 Qe Qjf :=
  Qb6 4 4 (by decide) (by decide) (by decide) (by decide)
   (Qdf 23 7 3 (by decide) (by decide) (by decide) (by decide))
 have hY:Qr 23 7 Qd Qim :=
  Qb6 4 4 (by decide) (by decide) (by decide) (by decide) ha
 have hb:Qr 23 7
   (Qd*(12*Qe^5+16*Qe^4*Qd+16*Qe^3*Qd^2 +
     6*Qe^2*Qd^3+21*Qe*Qd^4+22*Qd^5)) Qfe:=by
  have h:=(Qeq 4 (by decide) (by decide) (by decide) (by decide) hX hY
   [0,12,16,16,6,21,22]).mod_eq (by decide) QoG
  have heq:Qd*(12*Qe^5+16*Qe^4*Qd+16*Qe^3*Qd^2 +
    6*Qe^2*Qd^3+21*Qe*Qd^4+22*Qd^5) =
    ∑ j:Fin [0,12,16,16,6,21,22].length,
      C (([0,12,16,16,6,21,22].get j:ℕ):ℤ) *
        Qe^([0,12,16,16,6,21,22].length - 1 - j.val)*Qd^j.val:=by
   simp [Fin.sum_univ_succ]; ring
  rw [heq]; exact h
 intro n hn
 rw [show (23:ℤ)=((23:ℕ):ℤ) from rfl,←ZMod.intCast_zmod_eq_zero_iff_dvd,map_sub,
  Int.cast_sub,sub_eq_zero,he n (by omega),hb n (by omega)]
 have hi:=QmZ ⟨n,by omega⟩
 rw [Qb4 _ _ (by omega),Qb4 _ _ (by omega)] at hi
 rw [←ZMod.natCast_mod,←ZMod.natCast_mod (Qo Qfe n),hi]
theorem Qj2 :
  QbF=Qg^7*(Qe^2+4*Qe*Qd+13*Qd^2):=by
 rw [QbF,Qbh]
 change ∑ j:Fin 4,PowerSeries.C (Qec j)*Qg^(15 - 4*j.val)*Qf^(4*j.val)=_
 rw [Fin.sum_univ_four]
 simp only [Qec,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,
  Fin.val_zero,Fin.val_one,Fin.val_two,Qe,Qd,map_ofNat,map_one]
 norm_num; ring
def QfW:ℕ:=Qbf 17 485 5
def Qe5:ℕ:=QQ 17 9 QfW QfW
def QjS:ℕ:=QbA 17 9 Qdq
def QdZ:ℕ:=QQ 17 9 Qdq Qdq
def QgN:ℕ:=QQ 17 9 Qdq QjS
def Qjt:ℕ:=QQ 17 9 (QQ 17 9 Qe5 QfW) Qdq
set_option maxRecDepth 2048 in
theorem QoD:QQ 17 9 Qe5 Qe5 % Qbk 12 0 485=Qdq:=rfl
set_option maxRecDepth 4096 in
theorem Qlb :
  QQ 17 9 Qjt (QbE 17 1 4 13 9 QdZ QgN (QbA 17 9 QdZ)) % Qbk 12 0 485=Qb3:=rfl
theorem Qhy:Qr 17 485 QbF Qb3:=by
 have ha:Qr 17 485 Qg QfW :=
  Qdf 17 485 5 (by decide) (by decide) (by decide) (by decide)
 have hb:Qr 17 485 (Qg^2) Qe5:=by
  rw [pow_two]; exact ha.mul 9 (by decide) (by decide) (by decide) (by decide) ha
 have hX:Qr 17 485 Qe Qdq:=by
  rw [show Qe=Qg^2*Qg^2 by rw [Qe]; ring]
  exact hb.mul_mod 9 (by decide) (by decide) (by decide) (by decide) (by decide) hb QoD
 have hY:Qr 17 485 Qd QjS:=by
  rw [←QcV]; exact hX.negAlt (by decide) (by decide) (by decide) (by decide)
 have hf:Qr 17 485 (Qg^7) Qjt:=by
  rw [show Qg^7=(Qg^2*Qg)*Qe by rw [Qe]; ring]
  exact (hb.mul 9 (by decide) (by decide) (by decide) (by decide) ha).mul 9
   (by decide) (by decide) (by decide) (by decide) hX
 have hc:Qr 17 485 (Qe^2) QdZ:=by
  rw [pow_two]; exact hX.mul 9 (by decide) (by decide) (by decide) (by decide) hX
 have hd:Qr 17 485 (Qe*Qd) QgN :=
  hX.mul 9 (by decide) (by decide) (by decide) (by decide) hY
 have he:Qr 17 485 (Qd^2) (QbA 17 9 QdZ):=by
  rw [show Qd^2=PowerSeries.rescale (-1:ℤ) (Qe^2) by rw [map_pow,QcV]]
  exact hc.negAlt (by decide) (by decide) (by decide) (by decide)
 have hP:Qr 17 485 (Qe^2+4*Qe*Qd+13*Qd^2)
   (QbE 17 1 4 13 9 QdZ QgN (QbA 17 9 QdZ)):=by
  have h:=Qr.linComb3 (p:=17) (d:=9) (c1:=1) (c2:=4) (c3:=13)
   (by decide) (by decide) (by decide) hc hd he
  convert h using 1; simp only [Nat.cast_one,map_one,one_mul,Nat.cast_ofNat,map_ofNat]; ring
 rw [Qj2]
 exact hf.mul_mod 9 (by decide) (by decide) (by decide) (by decide) (by decide) hP Qlb
def Qkn:ℕ:=QW 17 4 (Qbf 17 5 3) 4
def QjB:ℕ:=QW 17 4 (QbI 17 5 3) 4
set_option maxRecDepth 4096 in
theorem QmF :
  QQ 17 4 (QW 17 4 (Qbf 17 5 3) 3) (QbW 17 4 Qkn QjB [0,5,12,0]) %
   Qbk 12 0 5=Qfr:=rfl
def Qed:Fin 5→ ℤ:=![0,-1,1,-1,-1]
theorem Qmq (i:Fin 5):jacobiSym ((-1:ℤ)^7*(i.val:ℤ)) 11=Qed i:=by
 fin_cases i <;> norm_num [Qed]
theorem QkU:∀ i:Fin 5,
  ((QY Qb3 (121*i.val):ZMod 17) +
    (Qed i:ZMod 17)*(11:ZMod 17)^6*(QY Qb3 i.val:ZMod 17) +
    (if 121∣ i.val then (11:ZMod 17)^13*(QY Qb3 (i.val / 121):ZMod 17) else 0) -
    8*(QY Qb3 i.val:ZMod 17) - (QY Qfr i.val:ZMod 17))=0:=by decide
open PowerSeries in
theorem Qk5 :
  ∀ n≤ 4,(17:ℤ)∣ coeff n ((QbB 11 7 QbF - 8*QbF - QbR)*Qg):=by
 apply Qht (p:=17)
 have ha:Qr 17 5 Qg (Qbf 17 5 3) :=
  Qdf 17 5 3 (by decide) (by decide) (by decide) (by decide)
 have hX:Qr 17 5 Qe Qkn:=Qb6 4 4 (by decide) (by decide) (by decide) (by decide) ha
 have hY:Qr 17 5 Qd QjB:=Qb6 4 4 (by decide) (by decide) (by decide) (by decide)
  (QdE 17 5 3 (by decide) (by decide) (by decide) (by decide))
 have hb:Qr 17 5 QbR Qfr:=by
  have h:=((Qb6 4 3 (by decide) (by decide) (by decide) (by decide) ha).mul 4
   (by decide) (by decide) (by decide) (by decide)
   (Qeq 4 (by decide) (by decide) (by decide) (by decide) hX hY [0,5,12,0])).mod_eq
   (by decide) QmF
  intro n hn; rw [←h n hn]
  have heq:QbR=Qg^3*(C 5*Qe^2*Qd+C (-5)*Qe*Qd^2):=by
   rw [QbR,Qbh]
   change ∑ j:Fin 4,C (Qd0 j)*Qg^(15 - 4*j.val)*Qf^(4*j.val)=_
   rw [Fin.sum_univ_four]
   simp only [Qd0,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,
    Fin.val_zero,Fin.val_one,Fin.val_two,Qe,Qd,map_ofNat,map_zero,map_neg]
   norm_num; ring
  have hc:(∑ j:Fin [0,5,12,0].length,
    C (([0,5,12,0].get j:ℕ):ℤ)*Qe^([0,5,12,0].length - 1 - j.val)*Qd^j.val) =
    C 5*Qe^2*Qd+C 12*Qe*Qd^2:=by
   simp [Fin.sum_univ_four,map_ofNat]
  rw [heq,hc,mul_add,mul_add,map_add,map_add,
   show Qg^3*(C 5*Qe^2*Qd)=C 5*(Qg^3*Qe^2*Qd) by ring,
   show Qg^3*(C (-5)*Qe*Qd^2)=C (-5)*(Qg^3*Qe*Qd^2) by ring,
   show Qg^3*(C 12*Qe*Qd^2)=C 12*(Qg^3*Qe*Qd^2) by ring]
  simp only [coeff_C_mul]; push_cast
  rw [show (-5:ZMod 17)=12 by decide]
 intro n hn
 rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
 simp only [map_sub,QbB,coeff_mk,
  show (8:PowerSeries ℤ)*QbF=C 8*QbF by simp [map_ofNat],coeff_C_mul]
 have hi:=QkU ⟨n,by omega⟩
 rw [←Qmq ⟨n,by omega⟩] at hi
 dsimp only at hi
 rw [Qb4 Qb3 (121*n) (by omega),Qb4 Qb3 n (by omega),
  Qb4 Qb3 (n / 121) (by omega),Qb4 Qfr n (by omega)] at hi
 rw [show (11:ℕ)^2=121 by decide]
 simp only [Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_pow,
  Int.cast_ofNat,Int.cast_ite,Int.cast_zero,Nat.cast_ofNat]
 rw [Qhy (121*n) (by omega),Qhy n (by omega),hb n (by omega)]
 split_ifs with hd
 · rw [Qhy (n / 121) (by omega)]; simpa [hd] using hi
 · simpa [hd] using hi
noncomputable def QdB:PowerSeries ℤ :=
 Qe^3*(22*Qe^2+21*Qe*Qd+6*Qd^2) +
 Qd^3*(16*Qe^2+16*Qe*Qd+12*Qd^2)
theorem Qj7:Qbg=Qg*QdB:=by
 rw [Qbg,Qbh]
 change ∑ j:Fin 6,PowerSeries.C (Qef j)*Qg^(21 - 4*j.val)*Qf^(4*j.val)=_
 simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Qef,QdB,
  Matrix.cons_val_zero,Matrix.cons_val_succ,Qe,Qd,map_ofNat]
 norm_num; ring
def Qgd:ℕ:=Qbf 23 1015 5
def Qga:ℕ:=QQ 23 10 Qgd Qgd
def QdQ:ℕ:=QbA 23 10 Qcm
def Qhh:ℕ:=QQ 23 10 Qcm QdQ
def Qe2:ℕ:=QQ 23 10 QeZ Qcm
def Qh4:ℕ:=QbA 23 10 QeZ
def Qip:ℕ:=QbE 23 22 21 6 10 QeZ Qhh Qh4
def QiP:ℕ:=QbE 23 16 16 12 10 QeZ Qhh Qh4
set_option maxRecDepth 2048 in
theorem Qlz:QQ 23 10 Qga Qga % Qbk 12 0 1015=Qcm:=rfl
set_option maxRecDepth 4096 in
theorem QnS :
  QdK 23 10 1 Qe2 Qip 1 (QbA 23 10 Qe2) QiP %
   Qbk 12 0 1015=Qds:=rfl
open PowerSeries in
theorem Qns:Qr 23 1015 QdB Qds:=by
 have ha:Qr 23 1015 Qg Qgd :=
  Qdf 23 1015 5 (by decide) (by decide) (by decide) (by decide)
 have hc:Qr 23 1015 (Qg^2) Qga:=by
  rw [pow_two]; exact ha.mul 10 (by decide) (by decide) (by decide) (by decide) ha
 have hX:Qr 23 1015 Qe Qcm:=by
  rw [show Qe=Qg^2*Qg^2 by rw [Qe]; ring]
  exact hc.mul_mod 10 (by decide) (by decide) (by decide) (by decide) (by decide) hc Qlz
 have hY:Qr 23 1015 Qd QdQ:=by
  rw [←QcV]; exact hX.negAlt (by decide) (by decide) (by decide) (by decide)
 have hb:Qr 23 1015 (Qe^2) QeZ:=by
  rw [pow_two]; exact hX.mul_mod 10 (by decide) (by decide) (by decide) (by decide) (by decide) hX rfl
 have hd:Qr 23 1015 (Qe*Qd) Qhh :=
  hX.mul 10 (by decide) (by decide) (by decide) (by decide) hY
 have he:Qr 23 1015 (Qd^2) Qh4:=by
  rw [show Qd^2=rescale (-1:ℤ) (Qe^2) by rw [map_pow,QcV]]
  exact hb.negAlt (by decide) (by decide) (by decide) (by decide)
 have hf:Qr 23 1015 (Qe^3) Qe2:=by
  rw [show Qe^3=Qe^2*Qe by ring]
  exact hb.mul 10 (by decide) (by decide) (by decide) (by decide) hX
 have hh:Qr 23 1015 (Qd^3) (QbA 23 10 Qe2):=by
  rw [show Qd^3=rescale (-1:ℤ) (Qe^3) by rw [map_pow,QcV]]
  exact hf.negAlt (by decide) (by decide) (by decide) (by decide)
 have hi:Qr 23 1015 (22*Qe^2+21*Qe*Qd+6*Qd^2) Qip:=by
  have h:=Qr.linComb3 (p:=23) (d:=10) (c1:=22) (c2:=21) (c3:=6)
   (by decide) (by decide) (by decide) hb hd he
  have heq:22*Qe^2+21*Qe*Qd+6*Qd^2 =
    C ((22:ℕ):ℤ)*Qe^2+C ((21:ℕ):ℤ)*(Qe*Qd) +
    C ((6:ℕ):ℤ)*Qd^2:=by simp [map_ofNat]; ring
  rw [heq]; exact h
 have hj:Qr 23 1015 (16*Qe^2+16*Qe*Qd+12*Qd^2) QiP:=by
  have h:=Qr.linComb3 (p:=23) (d:=10) (c1:=16) (c2:=16) (c3:=12)
   (by decide) (by decide) (by decide) hb hd he
  have heq:16*Qe^2+16*Qe*Qd+12*Qd^2 =
    C ((16:ℕ):ℤ)*Qe^2+C ((16:ℕ):ℤ)*(Qe*Qd) +
    C ((12:ℕ):ℤ)*Qd^2:=by simp [map_ofNat]; ring
  rw [heq]; exact h
 have hQ:=Qr.linMulAdd_mod (p:=23) (L:=1015) (s:=1) (t:=1) (c:=Qds) 10
  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hf hi hh hj QnS
 have hg:QdB=C ((1:ℕ):ℤ)*(Qe^3*(22*Qe^2+21*Qe*Qd+6*Qd^2)) +
   C ((1:ℕ):ℤ)*(Qd^3*(16*Qe^2+16*Qe*Qd+12*Qd^2)):=by
  simp [QdB]
 rw [hg]; exact hQ
def QgO (Q N:ℕ):ZMod 23 :=
 ∑ k∈ Finset.range 32,
   if k*k≤ N then (if k=0 then (1:ZMod 23) else 2)*(QY Q (N - k*k):ZMod 23) else 0
def QcW (N:ℕ):ZMod 23:=QgO Qds N
theorem QgX (N:ℕ) (hN:N < 1015) :
    ((PowerSeries.coeff N Qbg:ℤ):ZMod 23)=QcW N:=by
  have hg:∀ Q:ℕ,Qr 23 1015 QdB Q →
      ((PowerSeries.coeff N Qbg:ℤ):ZMod 23)=QgO Q N:=by
    intro Q hQ
    rw [Qj7,PowerSeries.coeff_mul,Int.cast_sum,QgO]
    have he:((Finset.range 32).filter (fun k=>k*k≤ N)).image (fun k=>(k*k,N - k*k)) ⊆
        antidiagonal N:=fun x hx=>by
      rcases Finset.mem_image.mp hx with ⟨k,hk,rfl⟩
      rw [mem_antidiagonal]; have:=(Finset.mem_filter.mp hk).2; omega
    rw [←Finset.sum_subset he,Finset.sum_image]
    · conv_lhs=>rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _=>?_
      by_cases ha:k*k≤ N
      · rw [if_pos ha,if_pos ha]; dsimp only
        rw [Int.cast_mul,hQ (N - k*k) (by omega),Qb4 _ _ (by omega)]
        simp only [Qg,PowerSeries.coeff_mk]
        by_cases hb:k=0
        · subst hb; simp
        · simp [hb,Nat.mul_ne_zero hb hb,sq]
      · rw [if_neg ha,if_neg ha]
    · intro k₁ _ k₂ _ h; simp only [Prod.mk.injEq] at h; nlinarith
    · intro x hx hnot
      simp only [Qg,PowerSeries.coeff_mk,Int.cast_mul]
      have hi:=mem_antidiagonal.mp hx
      split_ifs with h0 hd
      · exact absurd (Finset.mem_image.mpr ⟨0,Finset.mem_filter.mpr ⟨by decide,by omega⟩,
          Prod.ext (by omega) (by omega)⟩) hnot
      · set k:=Nat.sqrt x.1
        have hh:k*k=x.1:=by simpa [sq] using hd
        have hf:k < 32:=by by_contra hc; push Not at hc; nlinarith
        exact absurd (Finset.mem_image.mpr ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hf,
          by omega⟩,Prod.ext hh (by omega)⟩) hnot
      · simp
  exact hg Qds Qns
def Qja:ℕ:=QW 23 4 (Qbf 23 7 3) 4
def Qjh:ℕ:=QW 23 4 (QbI 23 7 3) 4
set_option maxRecDepth 4096 in
theorem QmS :
  QQ 23 4 (Qbf 23 7 3) (QbW 23 4 Qja Qjh [0,22,10,16,12,9]) %
   Qbk 12 0 7=QfP:=rfl
def Qeh:Fin 7→ ℤ:=![0,1,-1,1,1,-1,-1]
theorem Qni (i:Fin 7):jacobiSym ((-1:ℤ)^10*(i.val:ℤ)) 13=Qeh i:=by
 fin_cases i <;> norm_num [Qeh]
theorem QkW:∀ i:Fin 7,
  (QcW (169*i.val) +
    (Qeh i:ZMod 23)*(13:ZMod 23)^9*QcW i.val +
    (if 169∣ i.val then (13:ZMod 23)^19*QcW (i.val / 169) else 0) -
    3*QcW i.val - (QY QfP i.val:ZMod 23))=0:=by decide
open PowerSeries in
theorem Qoe :
  ∀ n≤ 6,(23:ℤ)∣ coeff n ((QbB 13 10 Qbg - 3*Qbg - QbM)*Qg^3):=by
 apply Qht (p:=23)
 have ha:Qr 23 7 Qg (Qbf 23 7 3) :=
  Qdf 23 7 3 (by decide) (by decide) (by decide) (by decide)
 have hX:Qr 23 7 Qe Qja:=Qb6 4 4 (by decide) (by decide) (by decide) (by decide) ha
 have hY:Qr 23 7 Qd Qjh:=Qb6 4 4 (by decide) (by decide) (by decide) (by decide)
  (QdE 23 7 3 (by decide) (by decide) (by decide) (by decide))
 have hb:Qr 23 7 QbM QfP:=by
  have h:=(ha.mul 4 (by decide) (by decide) (by decide) (by decide)
   (Qeq 4 (by decide) (by decide) (by decide) (by decide) hX hY
     [0,22,10,16,12,9])).mod_eq (by decide) QmS
  have heq:QbM=Qg *
    ∑ j:Fin [0,22,10,16,12,9].length,
      C (([0,22,10,16,12,9].get j:ℕ):ℤ) *
        Qe^([0,22,10,16,12,9].length - 1 - j.val)*Qd^j.val:=by
   rw [QbM,Qbh]
   change ∑ j:Fin 6,C (QdT j)*Qg^(21 - 4*j.val)*Qf^(4*j.val)=_
   simp [Fin.sum_univ_succ,QdT,Qe,Qd]; ring
  rw [heq]; exact h
 intro n hn
 rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
 simp only [map_sub,QbB,coeff_mk,
  show (3:PowerSeries ℤ)*Qbg=C 3*Qbg by simp [map_ofNat],coeff_C_mul]
 have hi:=QkW ⟨n,by omega⟩
 rw [←Qni ⟨n,by omega⟩] at hi
 dsimp only at hi
 rw [Qb4 QfP n (by omega)] at hi
 rw [show (13:ℕ)^2=169 by decide]
 simp only [Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_pow,
  Int.cast_ofNat,Int.cast_ite,Int.cast_zero,Nat.cast_ofNat]
 rw [QgX (169*n) (by omega),QgX n (by omega),hb n (by omega)]
 split_ifs with hd
 · rw [QgX (n / 169) (by omega)]; simpa [hd] using hi
 · simpa [hd] using hi
noncomputable def Qc5:PowerSeries ℤ:=(Qe*Qd)^2*(2*Qe+Qd)
def Qic:ℕ:=Qbf 19 2891 6
def Qgq:ℕ:=QQ 19 12 Qic Qic
def Qn8:ℕ:=Qcz 11 (QQ 19 11 Qeb Qeb)
def QnI:ℕ:=QbE 19 2 1 0 12 QbP (QbA 19 12 QbP) 0
set_option maxRecDepth 2048 in
theorem Qm2:QQ 19 12 Qgq Qgq % Qbk 12 0 2891=QbP:=rfl
open PowerSeries in
theorem QnP:Qr 19 2891 Qc5 QeJ:=by
 have hb:Qr 19 2891 Qg Qic :=
  Qdf 19 2891 6 (by decide) (by decide) (by decide) (by decide)
 have hd:Qr 19 2891 (Qg^2) Qgq:=by
  rw [pow_two]; exact hb.mul 12 (by decide) (by decide) (by decide) (by decide) hb
 have hX:Qr 19 2891 Qe QbP:=by
  rw [show Qe=Qg^2*Qg^2 by rw [Qe]; ring]
  exact hd.mul_mod 12 (by decide) (by decide) (by decide) (by decide) (by decide) hd Qm2
 have hY:Qr 19 2891 Qd (QbA 19 12 QbP):=by
  rw [←QcV]; exact hX.negAlt (by decide) (by decide) (by decide) (by decide)
 have ha:Qr 19 2891 (Qe*Qd) (QQ 19 12 QbP (QbA 19 12 QbP)) :=
  hX.mul 12 (by decide) (by decide) (by decide) (by decide) hY
 have he:Qr 19 1446 (Ql 2 (Qe*Qd)) Qeb:=by
  have hU:Qr 19 1446 (Ql 2 (Qe*Qd)) (QcN 11 (QQ 19 12 QbP (QbA 19 12 QbP))):=by
   intro n hn
   set xy:=QQ 19 12 QbP (QbA 19 12 QbP)
   have hf:Qo (QcN 11 xy) n=Qo xy (2*n):=by
    rw [Qov,Qo,
     Qdy 32 (2^11) (by decide) (fun i=>Qo xy (2*i))
      (fun _ _=>Nat.mod_lt _ (by decide)),
     if_pos (by omega)]
   rw [Qda,ha (2*n) (by omega),hf]
  exact hU.mod_eq (by decide) rfl
 have hi:Qr 19 1446 ((Ql 2 (Qe*Qd))^2) (QQ 19 11 Qeb Qeb):=by
  rw [pow_two]; exact he.mul 11 (by decide) (by decide) (by decide) (by decide) he
 have hh:Qe*Qd=Qh 2 (Ql 2 (Qe*Qd)) :=
  Qk1 (by rw [map_mul,QcV,Qih,mul_comm])
 have hc:Qr 19 2891 ((Qe*Qd)^2) Qn8:=by
  have hg:(Qe*Qd)^2=Qh 2 ((Ql 2 (Qe*Qd))^2):=by
   rw [pow_two,pow_two,QnB (by decide:0 < 2),←hh]
  rw [hg]
  exact hi.spread (by decide)
 have hZ:Qr 19 2891 (2*Qe+Qd) QnI:=by
  have h:=Qr.linComb3 (p:=19) (d:=12) (c1:=2) (c2:=1) (c3:=0)
   (by decide) (by decide) (by decide) hX hY (QhD 19 2891)
  have heq:2*Qe+Qd=C ((2:ℕ):ℤ)*Qe +
    C ((1:ℕ):ℤ)*Qd+C ((0:ℕ):ℤ)*0:=by
   simp [map_ofNat]
  rw [heq]; exact h
 exact hc.mul_mod 12 (by decide) (by decide) (by decide) (by decide) (by decide) hZ rfl
theorem Qnb :
  let m:=Int.castRingHom (ZMod 19)
  Q7.map m =
   2*(Qh 19 (Qg.map m))^2*Qg.map m +
   6*Qh 19 (Qg.map m)*Qc5.map m:=by
 have:Fact (Nat.Prime 19):=⟨by decide⟩
 dsimp only; set m:=Int.castRingHom (ZMod 19)
 have h0:Q7=2*(Qg^19)^2*Qg+6*Qg^19*Qc5:=by
  rw [Q7,Qbh]
  change ∑ j:Fin 10,PowerSeries.C (Qdx j)*Qg^(39 - 4*j.val)*Qf^(4*j.val)=_
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Qdx,Qc5,
   Matrix.cons_val_zero,Matrix.cons_val_succ,Qe,Qd,map_ofNat,map_zero]
  norm_num; ring
 rw [h0]; simp only [map_add,map_mul,map_pow,map_ofNat,Qhq 19]
open Finset in
def Qf4 (W N:ℕ):ZMod 19 :=
 let s1:ZMod 19 :=
  ∑ a∈ range 13,∑ b∈ range 13,
    if 19*(a*a+b*b)≤ N then
     let rem:=N - 19*(a*a+b*b)
     let r:=Qbv rem
     if r*r=rem then
      (if a=0 then (1:ZMod 19) else 2)*(if b=0 then (1:ZMod 19) else 2) *
      (if r=0 then (1:ZMod 19) else 2)
     else 0
    else 0
 let s2:ZMod 19 :=
  ∑ k∈ range 13,
    if 19*k*k≤ N then
     (if k=0 then (1:ZMod 19) else 2)*(QY W (N - 19*k*k):ZMod 19)
    else 0
 2*s1+6*s2
def QcP (N:ℕ):ZMod 19:=Qf4 QeJ N
theorem Qg5 (f:PowerSeries (ZMod 19)) (N:ℕ) (hN:N≤ 2890) :
    PowerSeries.coeff N (Qh 19 (Qg.map (Int.castRingHom (ZMod 19)))*f) =
      ∑ k∈ Finset.range 13,
        if 19*k*k≤ N then
          (if k=0 then (1:ZMod 19) else 2)*PowerSeries.coeff (N - 19*k*k) f
        else 0:=by
  set m:=Int.castRingHom (ZMod 19)
  rw [PowerSeries.coeff_mul]
  have hf:((Finset.range 13).filter (fun k=>19*k*k≤ N)).image (fun k=>(19*k*k,N - 19*k*k)) ⊆
      antidiagonal N:=fun x hx=>by
    rcases Finset.mem_image.mp hx with ⟨k,hk,rfl⟩
    rw [mem_antidiagonal]; have:=(Finset.mem_filter.mp hk).2; omega
  rw [←Finset.sum_subset hf,Finset.sum_image]
  · conv_lhs=>rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _=>?_
    by_cases ha:19*k*k≤ N
    · rw [if_pos ha,if_pos ha]; dsimp only
      rw [Qb1,show 19*k*k=19*(k*k) by ring,if_pos (dvd_mul_right 19 _),
        Nat.mul_div_cancel_left _ (by decide),PowerSeries.coeff_map]
      simp only [Qg,PowerSeries.coeff_mk]
      by_cases hb:k=0
      · subst hb; simp
      · simp [hb,Nat.mul_ne_zero hb hb,sq]
    · rw [if_neg ha,if_neg ha]
  · intro k₁ _ k₂ _ h; simp only [Prod.mk.injEq] at h; nlinarith
  · intro x hx hnot
    rw [Qb1]
    split_ifs with hc
    · rcases hc with ⟨u,hu⟩
      rw [hu,Nat.mul_div_cancel_left u (by decide),PowerSeries.coeff_map]
      simp only [Qg,PowerSeries.coeff_mk]
      have hi:=mem_antidiagonal.mp hx
      split_ifs with hj he
      · exact absurd (Finset.mem_image.mpr ⟨0,Finset.mem_filter.mpr ⟨by decide,by omega⟩,
          Prod.ext (by omega) (by omega)⟩) hnot
      · set k:=Nat.sqrt u
        have hl:k*k=u:=by simpa [sq] using he
        have hg:19*k*k=x.1:=by nlinarith
        have hd:k < 13:=by by_contra hh; push Not at hh; nlinarith
        exact absurd (Finset.mem_image.mpr ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hd,
          by omega⟩,Prod.ext hg (by omega)⟩) hnot
      · simp
    · simp
open PowerSeries in
theorem Qms (rem:ℕ) (hrem:rem < 4096) :
  coeff rem (Qg.map (Int.castRingHom (ZMod 19))) =
   if Qbv rem*Qbv rem=rem then (if Qbv rem=0 then (1:ZMod 19) else 2) else 0:=by
 rw [Qmf rem hrem,coeff_map]
 simp only [Qg,coeff_mk]
 by_cases h0:rem=0
 · subst h0; simp
 · have hb:Nat.sqrt rem≠ 0:=fun h=>h0 (Nat.sqrt_eq_zero.mp h)
   by_cases ha:Nat.sqrt rem*Nat.sqrt rem=rem
   · simp [h0,hb,ha,show Nat.sqrt rem^2=rem by simpa [sq] using ha]
   · simp [h0,ha,show Nat.sqrt rem^2≠ rem by simpa [sq] using ha]
open PowerSeries Finset in
theorem QmE (W N:ℕ) (hN:N≤ 2890) (hW:Qr 19 2891 Qc5 W) :
  ((coeff N Q7:ℤ):ZMod 19)=Qf4 W N:=by
 set m:=Int.castRingHom (ZMod 19)
 have hc:=congr_arg (coeff N) Qnb
 rw [coeff_map] at hc
 change ((coeff N Q7:ℤ):ZMod 19)=_ at hc
 rw [hc,map_add]
 dsimp only [Qf4]
 refine congrArg₂ (· + ·) ?_ ?_
 · have h2:(2:PowerSeries (ZMod 19))*(Qh 19 (Qg.map m))^2*Qg.map m =
     C 2*(Qh 19 (Qg.map m)*(Qh 19 (Qg.map m)*Qg.map m)):=by
    rw [map_ofNat]; ring
   rw [h2,coeff_C_mul]
   refine congrArg ((2:ZMod 19)*·) ?_
   calc coeff N (Qh 19 (Qg.map m)*(Qh 19 (Qg.map m)*Qg.map m))
     = ∑ a∈ range 13,
         if 19*a*a≤ N then
          (if a=0 then (1:ZMod 19) else 2) *
            coeff (N - 19*a*a) (Qh 19 (Qg.map m)*Qg.map m)
         else 0:=Qg5 _ N hN
    _=_:=by
      refine sum_congr rfl fun a _=>?_
      by_cases ha:19*a*a≤ N
      · rw [if_pos ha]
        calc (if a=0 then (1:ZMod 19) else 2) *
              coeff (N - 19*a*a) (Qh 19 (Qg.map m)*Qg.map m)
          = (if a=0 then (1:ZMod 19) else 2) *
            ∑ b∈ range 13,
              if 19*b*b≤ N - 19*a*a then
               (if b=0 then (1:ZMod 19) else 2) *
                 coeff (N - 19*a*a - 19*b*b) (Qg.map m)
              else 0:=by rw [Qg5 _ (N - 19*a*a) (by omega)]
         _=_:=by
           rw [mul_sum]
           refine sum_congr rfl fun b _=>?_
           have hmul:19*(a*a+b*b)=19*a*a+19*b*b:=by ring
           by_cases hd:19*(a*a+b*b)≤ N
           · have hb:19*b*b≤ N - 19*a*a:=by omega
             rw [if_pos hb,if_pos hd,
              show N - 19*a*a - 19*b*b=N - 19*(a*a+b*b) by omega,
              Qms _ (by omega)]
             split_ifs <;> ring
           · have hb:¬ 19*b*b≤ N - 19*a*a:=by omega
             rw [if_neg hb,if_neg hd,mul_zero]
      · rw [if_neg ha]; symm
        exact sum_eq_zero fun b _=>by
         have hmul:19*(a*a+b*b)=19*a*a+19*b*b:=by ring
         exact if_neg (by omega)
 · have h6:(6:PowerSeries (ZMod 19))*Qh 19 (Qg.map m)*Qc5.map m =
     C 6*(Qh 19 (Qg.map m)*Qc5.map m):=by rw [map_ofNat]; ring
   rw [h6,coeff_C_mul]
   refine congrArg ((6:ZMod 19)*·) ?_
   rw [Qg5 _ N hN]
   refine sum_congr rfl fun k _=>?_
   by_cases hk:19*k*k≤ N
   · rw [if_pos hk,if_pos hk,coeff_map]
     change _*((coeff (N - 19*k*k) Qc5:ℤ):ZMod 19)=_
     rw [hW (N - 19*k*k) (by omega),Qb4 _ _ (by omega)]
   · rw [if_neg hk,if_neg hk]
theorem QeB (N:ℕ) (hN:N≤ 2890) :
  ((PowerSeries.coeff N Q7:ℤ):ZMod 19)=QcP N :=
 QmE QeJ N hN QnP
def Qi4:ℕ:=QW 19 4 (Qbf 19 11 4) 4
def Qj0:ℕ:=QW 19 4 (QbI 19 11 4) 4
set_option maxRecDepth 8192 in
theorem QkM :
  QQ 19 4 (QW 19 4 (Qbf 19 11 4) 3)
   (QbW 19 4 Qi4 Qj0 [0,13,6,16,4,4,15,3,15,0]) %
   Qbk 12 0 11=Qfi:=rfl
def Qe0:Fin 11→ ℤ:=![0,1,1,-1,1,-1,-1,-1,1,1,-1]
theorem Qog (i:Fin 11):jacobiSym ((-1:ℤ)^19*(i.val:ℤ)) 17=Qe0 i:=by
 fin_cases i <;> norm_num [Qe0]
theorem QmL:∀ i:Fin 11,
  (QcP (289*i.val) +
    (Qe0 i:ZMod 19)*(17:ZMod 19)^18*QcP i.val +
    (if 289∣ i.val then (17:ZMod 19)^37*QcP (i.val / 289) else 0) +
    QcP i.val - (QY Qfi i.val:ZMod 19))=0:=by decide
open PowerSeries in
theorem Qnv :
  ∀ n≤ 10,(19:ℤ)∣ coeff n ((QbB 17 19 Q7+Q7 - QbT)*Qg):=by
 apply Qht (p:=19)
 have ha:Qr 19 11 Qg (Qbf 19 11 4) :=
  Qdf 19 11 4 (by decide) (by decide) (by decide) (by decide)
 have hX:Qr 19 11 Qe Qi4:=Qb6 4 4 (by decide) (by decide) (by decide) (by decide) ha
 have hY:Qr 19 11 Qd Qj0:=Qb6 4 4 (by decide) (by decide) (by decide) (by decide)
  (QdE 19 11 4 (by decide) (by decide) (by decide) (by decide))
 have hb:Qr 19 11 QbT Qfi:=by
  have h:=((Qb6 4 3 (by decide) (by decide) (by decide) (by decide) ha).mul 4
   (by decide) (by decide) (by decide) (by decide)
   (Qeq 4 (by decide) (by decide) (by decide) (by decide) hX hY
     [0,13,6,16,4,4,15,3,15,0])).mod_eq (by decide) QkM
  have heq:QbT=Qg^3 *
    ∑ j:Fin [0,13,6,16,4,4,15,3,15,0].length,
      C (([0,13,6,16,4,4,15,3,15,0].get j:ℕ):ℤ) *
        Qe^([0,13,6,16,4,4,15,3,15,0].length - 1 - j.val)*Qd^j.val:=by
   rw [QbT,Qbh]
   change ∑ j:Fin 10,C (Qd4 j)*Qg^(39 - 4*j.val)*Qf^(4*j.val)=_
   simp [Fin.sum_univ_succ,Qd4,Qe,Qd]; ring
  rw [heq]; exact h
 intro n hn
 rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
 simp only [map_sub,map_add,QbB,coeff_mk]
 have hi:=QmL ⟨n,by omega⟩
 rw [←Qog ⟨n,by omega⟩] at hi
 dsimp only at hi
 rw [Qb4 Qfi n (by omega)] at hi
 rw [show (17:ℕ)^2=289 by decide]
 simp only [Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_pow,
  Int.cast_ofNat,Int.cast_ite,Int.cast_zero,Nat.cast_ofNat]
 rw [QeB (289*n) (by omega),QeB n (by omega),hb n (by omega)]
 split_ifs with hd
 · rw [QeB (n / 289) (by omega)]; simpa [hd] using hi
 · simpa [hd] using hi
open PowerSeries in
theorem Qu.add_M4 {m:ℤ} {f g:ModularForm (CongruenceSubgroup.Gamma0 4) m}
  {fPS gPS:PowerSeries ℤ} (hf:Qu f fPS) (hg:Qu g gPS) :
  Qu (⇑(f+g)) (fPS+gPS):=fun z=>by
 have h:=(hf z).add (hg z)
 have ha:(fun n:ℕ=>((coeff n (fPS+gPS):ℤ):ℂ) *
   Complex.exp (2*Real.pi*Complex.I*(n:ℂ)*(z:ℂ))) =
   fun n=>((coeff n fPS:ℤ):ℂ) *
    Complex.exp (2*Real.pi*Complex.I*(n:ℂ)*(z:ℂ)) +
   ((coeff n gPS:ℤ):ℂ) *
     Complex.exp (2*Real.pi*Complex.I*(n:ℂ)*(z:ℂ)):=by
  ext n; simp [map_add,Int.cast_add,add_mul]
 rw [ha]; simpa using h
open PowerSeries in
theorem Qu.sub_M4 {m:ℤ} {f g:ModularForm (CongruenceSubgroup.Gamma0 4) m}
  {fPS gPS:PowerSeries ℤ} (hf:Qu f fPS) (hg:Qu g gPS) :
  Qu (⇑(f - g)) (fPS - gPS):=fun z=>by
 have h:=(hf z).sub (hg z)
 have ha:(fun n:ℕ=>((coeff n (fPS - gPS):ℤ):ℂ) *
   Complex.exp (2*Real.pi*Complex.I*(n:ℂ)*(z:ℂ))) =
   fun n=>((coeff n fPS:ℤ):ℂ) *
    Complex.exp (2*Real.pi*Complex.I*(n:ℂ)*(z:ℂ)) -
   ((coeff n gPS:ℤ):ℂ) *
     Complex.exp (2*Real.pi*Complex.I*(n:ℂ)*(z:ℂ)):=by
  ext n; simp [map_sub,Int.cast_sub,sub_mul]
 rw [ha]; simpa using h
open PowerSeries in
theorem Qu.smul_int_M4 {m:ℤ} (c:ℤ) {f:ModularForm (CongruenceSubgroup.Gamma0 4) m}
  {fPS:PowerSeries ℤ} (hf:Qu f fPS) :
  Qu (⇑(((c:ℝ) • f))) (C c*fPS):=fun z=>by
 have h:=(hf z).mul_left (c:ℂ)
 have ha:(fun n:ℕ=>((coeff n (C c*fPS):ℤ):ℂ) *
   Complex.exp (2*Real.pi*Complex.I*(n:ℂ)*(z:ℂ))) =
   fun n=>(c:ℂ)*(((coeff n fPS:ℤ):ℂ) *
    Complex.exp (2*Real.pi*Complex.I*(n:ℂ)*(z:ℂ))):=by
  ext n; rw [coeff_C_mul]; simp [Int.cast_mul,mul_assoc]
 rw [ha]; simpa [Complex.real_smul] using h
open PowerSeries in
theorem Qop (hoverp:QA*Qf=1)
  (h3A:∀ n:ℕ,(17:ℤ) ∣
    coeff n (Qcq - Qd^2*(13*Qe^2+4*Qe*Qd+Qd^2))) :
  ∀ n:ℕ,(-1:ZMod 17)^n*(Qcd (17*n):ZMod 17) =
    ((coeff n QbF:ℤ):ZMod 17):=by
 have:Fact (Nat.Prime 17):=⟨by decide⟩
 set m:=Int.castRingHom (ZMod 17)
 have h1:QA.map m*Qf.map m=1:=by rw [←map_mul,hoverp,map_one]
 have h3:Ql 17 (QA.map m)*Qf.map m=Ql 17 ((Qf.map m)^16):=by
  rw [←Qi6 (by decide:0 < 17),←Qhq 17,
   show (Qf.map m)^17=Qf.map m*(Qf.map m)^16 by ring,
   ←mul_assoc,h1,one_mul]
 have h4:Ql 17 ((Qf.map m)^16) =
   (Qd^2*(13*Qe^2+4*Qe*Qd+Qd^2)).map m:=by
  ext n
  rw [Qda,←map_pow,coeff_map,coeff_map]
  have hT:((coeff n Qcq:ℤ):ZMod 17) =
    ((coeff (17*n) (Qf^16):ℤ):ZMod 17):=by
   simp only [Qcq,coeff_mk,Int.cast_add]
   split_ifs
   · rw [Int.cast_mul,Int.cast_pow,QkH,
      zero_pow (by decide),zero_mul,add_zero]
   · rw [Int.cast_zero,add_zero]
  have h0:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ 17).mpr (h3A n)
  rw [map_sub,Int.cast_sub,sub_eq_zero,hT] at h0
  simpa [m,eq_intCast] using h0
 have h5:(Ql 17 (QA.map m) -
   (Qf^7*(13*Qe^2+4*Qe*Qd+Qd^2)).map m)*Qf.map m=0:=by
  rw [sub_mul,h3,h4,←map_mul]
  rw [show Qf^7*(13*Qe^2+4*Qe*Qd+Qd^2)*Qf =
   Qd^2*(13*Qe^2+4*Qe*Qd+Qd^2) by rw [Qd]; ring,sub_self]
 have h6:Ql 17 (QA.map m)=(Qf^7*(13*Qe^2+4*Qe*Qd+Qd^2)).map m :=
  sub_eq_zero.mp (QeR
   (by rw [coeff_map,QjM]; simp) h5)
 have h7:rescale (-1:ZMod 17) (Ql 17 (QA.map m))=QbF.map m:=by
  rw [h6]
  have ha:rescale (-1:ZMod 17)
    ((Qf^7*(13*Qe^2+4*Qe*Qd+Qd^2)).map m) =
    (rescale (-1:ℤ) (Qf^7*(13*Qe^2+4*Qe*Qd+Qd^2))).map m:=by
   ext k; rw [coeff_rescale,coeff_map,coeff_map,coeff_rescale]; simp
  rw [ha]; congr 1
  simp only [map_mul,map_add,map_pow,map_ofNat,Qh2,
   QcV,Qih,Qj2]; ring
 intro n
 have hn:=congr_arg (coeff n) h7
 rw [coeff_rescale,Qda,coeff_map,coeff_map] at hn
 simpa [QA,m,eq_intCast] using hn
open PowerSeries in
theorem Qnp (hoverp:QA*Qf=1)
  (h4A:∀ n:ℕ,(23:ℤ) ∣
    coeff n
     (Qb0*Qf^2 -
       Qd*(12*Qe^5+16*Qe^4*Qd+16*Qe^3*Qd^2 +
        6*Qe^2*Qd^3+21*Qe*Qd^4+22*Qd^5))) :
  ∀ n:ℕ,(-1:ZMod 23)^n*(Qcd (23*n):ZMod 23) =
    ((coeff n Qbg:ℤ):ZMod 23):=by
 have:Fact (Nat.Prime 23):=⟨by decide⟩
 set m:=Int.castRingHom (ZMod 23)
 have h1:QA.map m*Qf.map m=1:=by rw [←map_mul,hoverp,map_one]
 have h3:Ql 23 (QA.map m)*Qf.map m=Qb0.map m:=by
  rw [←Qi6 (by decide:0 < 23),←Qhq 23,
   show (Qf.map m)^23=Qf.map m*(Qf.map m)^22 by ring,
   ←mul_assoc,h1,one_mul]
  ext n; rw [Qda,←map_pow,coeff_map,coeff_map]
  simp only [Qb0,coeff_mk,m,eq_intCast,Int.cast_add]
  split_ifs
  · rw [Int.cast_mul,Int.cast_neg,Int.cast_pow,QiE,
     zero_pow (by decide),neg_zero,zero_mul,add_zero]
  · rw [Int.cast_zero,add_zero]
 set P4A:PowerSeries ℤ :=
  12*Qe^5+16*Qe^4*Qd+16*Qe^3*Qd^2 +
  6*Qe^2*Qd^3+21*Qe*Qd^4+22*Qd^5
 have h4:(Qb0*Qf^2).map m=(Qd*P4A).map m:=by
  ext n; rw [coeff_map,coeff_map]
  have h0:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ 23).mpr (h4A n)
  rw [map_sub,Int.cast_sub,sub_eq_zero] at h0; simpa [m,eq_intCast] using h0
 have h5:(Ql 23 (QA.map m) - (Qf*P4A).map m)*(Qf.map m)^3=0:=by
  rw [sub_mul,show (Qf.map m)^3=Qf.map m*(Qf.map m)^2 by ring,
   ←mul_assoc,h3,←map_pow,←map_mul,h4,←map_mul,←map_mul]
  rw [show Qf*P4A*(Qf*Qf^2)=Qd*P4A by rw [Qd]; ring,sub_self]
 have h6:Ql 23 (QA.map m)=(Qf*P4A).map m :=
  sub_eq_zero.mp (QeR
   (by rw [coeff_zero_eq_constantCoeff,map_pow,←coeff_zero_eq_constantCoeff,
     coeff_map,QjM]; simp) h5)
 have h7:rescale (-1:ZMod 23) (Ql 23 (QA.map m))=Qbg.map m:=by
  rw [h6]
  have ha:rescale (-1:ZMod 23) ((Qf*P4A).map m) =
    (rescale (-1:ℤ) (Qf*P4A)).map m:=by
   ext k; rw [coeff_rescale,coeff_map,coeff_map,coeff_rescale]; simp
  rw [ha]; congr 1
  simp only [P4A,map_mul,map_add,map_pow,map_ofNat,Qh2,
   QcV,Qih,Qj7,QdB]; ring
 intro n
 have hn:=congr_arg (coeff n) h7
 rw [coeff_rescale,Qda,coeff_map,coeff_map] at hn
 simpa [QA,m,eq_intCast] using hn
theorem Qfm {n p:ℕ} (hp:1 < p) (h:jacobiSym (n:ℤ) p≠ 0) :
  ¬ p∣ n:=fun ⟨k,hk⟩=>h (by
 rw [hk,Nat.cast_mul,jacobiSym.mul_left,jacobiSym.mod_left (p:ℤ) p,Int.emod_self,
  jacobiSym.zero_left hp,zero_mul])
open PowerSeries CongruenceSubgroup in
theorem main_of_parts
  (Qdt :
    ∀ (m:ℕ) (_hm:Even m) (p:ℕ) (_hp:0 < p)
      (f:ModularForm (Gamma0 4) (m:ℤ)) (fPS:PowerSeries ℤ)
      (_hq:Qu f fPS) (_h0:∀ n≤ m / 2,(p:ℤ)∣ coeff n fPS),
      ∀ n:ℕ,(p:ℤ)∣ coeff n fPS)
  (QdL:QA*Qf=1)
  (Qf0:QZ=16*Qe^2 - 16*Qe*Qd+Qd^2)
  (Qfo:QK = -64*Qe^3+96*Qe^2*Qd - 30*Qe*Qd^2 - Qd^3)
  (Qf5:∀ n:ℕ,((coeff n QK:ℤ):ZMod 7)=if n=0 then 1 else 0)
  (Qhm:∀ n:ℕ,((coeff n (8*QZ^3*QK+12*QK^3):ℤ):ZMod 19)=if n=0 then 1 else 0)
  (Qia :
    ∃ f:ModularForm (Gamma0 4) (8:ℤ),Qu f Qcq)
  (Qg8 :
    ∃ f:ModularForm (Gamma0 4) (12:ℤ),Qu f (Qb0*Qf^2))
  (QeH :
    ∀ (ℓ:ℕ) (_hℓ:ℓ=11∨ ℓ=13∨ ℓ=17) (k:ℕ) (_hk:1≤ k) (c:Fin (k / 2+1)→ ℤ),
      let r:=if Even k then 3 else 1
      let m:=(2*k+1+r) / 2
      ∃ f:ModularForm (Gamma0 4) (m:ℤ),
        Qu f (QbB ℓ k (Qbh k c)*Qg^r))
  (Qdi :
    ∀ (k:ℕ) (_hk:1≤ k) (c:Fin (k / 2+1)→ ℤ),
      let r:=if Even k then 3 else 1
      let m:=(2*k+1+r) / 2
      ∃ f:ModularForm (Gamma0 4) (m:ℤ),
        Qu f (Qbh k c*Qg^r))
  (Qfz :
    ∀ (m:ℕ) (_hm:Even m) (c:Fin (m / 2+1)→ ℤ),
      ∃ f:ModularForm (Gamma0 4) (m:ℤ),
        Qu f (∑ j:Fin (m / 2+1),C (c j)*Qe^(m / 2 - j.val)*Qd^j.val))
  (Qgh :
    QA*Qf=1 →
    QZ=16*Qe^2 - 16*Qe*Qd+Qd^2 →
    QK = -64*Qe^3+96*Qe^2*Qd - 30*Qe*Qd^2 - Qd^3 →
    (∀ n:ℕ,((coeff n QK:ℤ):ZMod 7)=if n=0 then 1 else 0) →
    ∀ n:ℕ,n % 8=3→ jacobiSym (n:ℤ) 7=1→ 7∣ Qcd (2^4*n))
  (QhZ :
    QA*Qf=1 →
    QZ=16*Qe^2 - 16*Qe*Qd+Qd^2 →
    QK = -64*Qe^3+96*Qe^2*Qd - 30*Qe*Qd^2 - Qd^3 →
    (∀ n:ℕ,((coeff n (8*QZ^3*QK+12*QK^3):ℤ):ZMod 19)=if n=0 then 1 else 0) →
    ∀ n:ℕ,n % 8=3→ jacobiSym (n:ℤ) 19=1 →
      ((n:ZMod 19)*(Qcd (4*n):ZMod 19))=((coeff n Q7:ℤ):ZMod 19))
  (Qgv:∀ n:ℕ,n % 8=3→ ((coeff n QbT:ℤ):ZMod 19)=0)
  (Qg4:∀ n:ℕ,n % 8=3→ ((coeff n QbR:ℤ):ZMod 17)=0)
  (QhB:∀ n:ℕ,n % 8=5→ ((coeff n QbM:ℤ):ZMod 23)=0) :
  (∀ n:ℕ,n % 8=3→ jacobiSym n 7=1→ 7∣ Qcd (2^4*n)) ∧
  (∀ n:ℕ,n % 8=3→ jacobiSym n 17 = -1→ jacobiSym n 19=1 →
    19∣ Qcd (17^2*4*n)) ∧
  (∀ n:ℕ,n % 8=3→ jacobiSym n 11 = -1 →
    17∣ Qcd (17*11^2*n)) ∧
  (∀ n:ℕ,n % 8=5→ jacobiSym n 13=1 →
    23∣ Qcd (23*13^2*n)):=by
 refine ⟨Qgh QdL Qf0 Qfo Qf5,?_,?_,?_⟩
 · have:Fact (Nat.Prime 19):=⟨by decide⟩
   rcases QeH 17 (by decide) 19 (by decide) Qdx with ⟨fT,hc⟩
   rcases Qdi 19 (by decide) Qdx with ⟨fh,hs⟩
   rcases Qdi 19 (by decide) Qd4 with ⟨fr,hf⟩
   have hL:(if Even 19 then 3 else 1)=1:=by decide
   have ht:Qu (⇑(fT+fh - fr)) ((QbB 17 19 Q7+Q7 - QbT)*Qg):=by
    convert (hc.add_M4 hs).sub_M4 hf using 1; dsimp only [Q7,QbT]; simp only [hL,pow_one]; ring
   have hG:=Qdt 20 ⟨10,rfl⟩ 19 (by decide) (fT+fh - fr) _ ht Qnv
   set m19:=Int.castRingHom (ZMod 19)
   have hC:(QbB 17 19 Q7+Q7 - QbT).map m19=0:=by
    refine QeR
     (u:=Qg.map m19) (by rw [coeff_map,Qgn]; simp) ?_
    rw [←map_mul]; ext k; rw [coeff_map,map_zero]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 19).mpr (hG k)
   intro n hg hI hB
   have ha:=congr_arg (coeff n) hC
   rw [coeff_map,map_zero,map_sub,map_add] at ha
   simp only [m19,eq_intCast,Int.cast_sub,Int.cast_add,Qgv n hg,sub_zero] at ha
   simp only [QbB,coeff_mk] at ha
   have hA:¬ 17^2∣ n:=fun hd =>
    Qfm (by decide) (by omega) (dvd_trans (dvd_pow_self 17 (by decide)) hd)
   rw [if_neg hA,add_zero,jacobiSym.mul_left,
    show jacobiSym ((-1:ℤ)^19) 17=1 by norm_num,one_mul,hI] at ha
   simp only [Int.cast_add,Int.cast_mul,Int.cast_pow,
    Int.cast_ofNat,Int.cast_neg,Int.cast_one,Nat.cast_ofNat] at ha
   rw [QkG] at ha
   have he:((coeff (17^2*n) Q7:ℤ):ZMod 19)=0:=by linear_combination ha
   have hi:=QhZ QdL Qf0 Qfo
    Qhm (17^2*n) (by omega) (by
     rw [Nat.cast_mul,jacobiSym.mul_left,show jacobiSym ((17^2:ℕ):ℤ) 19=1 by norm_num,one_mul,hB])
   rw [he] at hi
   have hF:((17^2*n:ℕ):ZMod 19)≠ 0:=fun hz =>
    Qfm (by decide) (by omega)
     ((by decide:Nat.Coprime 19 (17^2)).dvd_of_dvd_mul_left ((ZMod.natCast_eq_zero_iff _ 19).mp hz))
   rw [show 17^2*4*n=4*(17^2*n) by ring]
   exact (ZMod.natCast_eq_zero_iff _ 19).mp ((mul_eq_zero.mp hi).resolve_left hF)
 · have:Fact (Nat.Prime 17):=⟨by decide⟩
   rcases Qia with ⟨f17,hK⟩
   rcases Qfz 8 ⟨4,rfl⟩ ![0,0,13,4,1] with ⟨f3A,hD⟩
   have hn:Qu (⇑(f17 - f3A)) (Qcq - Qd^2*(13*Qe^2+4*Qe*Qd+Qd^2)):=by
    convert hK.sub_M4 hD using 1; congr 1
    symm; change ∑ j:Fin 5,C ((![0,0,13,4,1]:Fin 5→ ℤ) j)*Qe^(4 - j.val)*Qd^j.val=_
    simp [Fin.sum_univ_five]; ring
   have hr:=Qop QdL
    (Qdt 8 ⟨4,rfl⟩ 17 (by decide) (f17 - f3A) _ hn Qkw)
   rcases QeH 11 (by decide) 7 (by decide) Qec with ⟨fT,hc⟩
   rcases Qdi 7 (by decide) Qec with ⟨fg,hh⟩
   rcases Qdi 7 (by decide) Qd0 with ⟨fr,hf⟩
   have hv:(if Even 7 then 3 else 1)=1:=by decide
   have hx:Qu (⇑(fT - ((8:ℤ):ℝ) • fg - fr))
     ((QbB 11 7 QbF - 8*QbF - QbR)*Qg):=by
    convert (hc.sub_M4 (hh.smul_int_M4 8)).sub_M4 hf using 1
    dsimp only [QbF,QbR]; simp only [hv,pow_one,map_ofNat]; ring
   have hu:=Qdt 8 ⟨4,rfl⟩ 17 (by decide) (fT - ((8:ℤ):ℝ) • fg - fr) _ hx Qk5
   set m17:=Int.castRingHom (ZMod 17)
   have hJ:(QbB 11 7 QbF - 8*QbF - QbR).map m17=0:=by
    refine QeR
     (u:=Qg.map m17) (by rw [coeff_map,Qgn]; simp) ?_
    rw [←map_mul]; ext k; rw [coeff_map,map_zero]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 17).mpr (hu k)
   intro n hg hj
   have ha:=congr_arg (coeff n) hJ
   rw [coeff_map,map_zero,map_sub,map_sub,map_sub,map_sub,
    show (8:PowerSeries ℤ)*QbF=C 8*QbF by simp [map_ofNat],
    coeff_C_mul] at ha
   simp only [m17,eq_intCast,Qg4 n hg,sub_zero,
    QbB,coeff_mk] at ha
   have hw:¬ 11^2∣ n:=fun hd =>
    Qfm (by decide) (by omega) (dvd_trans (dvd_pow_self 11 (by decide)) hd)
   rw [if_neg hw,add_zero,jacobiSym.mul_left,
    show jacobiSym ((-1:ℤ)^7) 11 = -1 by norm_num,hj] at ha
   simp only [Int.cast_add,Int.cast_mul,Int.cast_pow,
    Int.cast_ofNat,Int.cast_neg,Int.cast_one,Nat.cast_ofNat] at ha
   rw [QnO] at ha
   have he:((coeff (11^2*n) QbF:ℤ):ZMod 17)=0:=by linear_combination ha
   have hb:=hr (11^2*n); rw [he] at hb
   rw [show 17*11^2*n=17*(11^2*n) by ring]
   exact (ZMod.natCast_eq_zero_iff _ 17).mp ((mul_eq_zero.mp hb).resolve_left (pow_ne_zero _ Qox))
 · have:Fact (Nat.Prime 23):=⟨by decide⟩
   rcases Qg8 with ⟨f23,hy⟩
   rcases Qfz 12 ⟨6,rfl⟩ ![0,12,16,16,6,21,22] with ⟨f4A,hE⟩
   have hH:Qu (⇑(f23 - f4A))
     (Qb0*Qf^2 -
       Qd*(12*Qe^5+16*Qe^4*Qd+16*Qe^3*Qd^2 +
        6*Qe^2*Qd^3+21*Qe*Qd^4+22*Qd^5)):=by
    convert hy.sub_M4 hE using 1; congr 1
    symm; change ∑ j:Fin 7,C ((![0,12,16,16,6,21,22]:Fin 7→ ℤ) j)*Qe^(6 - j.val)*Qd^j.val=_
    simp [Fin.sum_univ_succ]; ring
   have hk:=Qnp QdL
    (Qdt 12 ⟨6,rfl⟩ 23 (by decide) (f23 - f4A) _ hH Ql0)
   rcases QeH 13 (by decide) 10 (by decide) Qef with ⟨fT,hc⟩
   rcases Qdi 10 (by decide) Qef with ⟨fg,hh⟩
   rcases Qdi 10 (by decide) QdT with ⟨fr,hf⟩
   have hp:(if Even 10 then 3 else 1)=3:=by decide
   have hl:Qu (⇑(fT - ((3:ℤ):ℝ) • fg - fr))
     ((QbB 13 10 Qbg - 3*Qbg - QbM)*Qg^3):=by
    convert (hc.sub_M4 (hh.smul_int_M4 3)).sub_M4 hf using 1
    dsimp only [Qbg,QbM]; simp only [hp,map_ofNat]; ring
   have hm:=Qdt 12 ⟨6,rfl⟩ 23 (by decide) (fT - ((3:ℤ):ℝ) • fg - fr) _ hl Qoe
   set m23:=Int.castRingHom (ZMod 23)
   have hq:(QbB 13 10 Qbg - 3*Qbg - QbM).map m23=0:=by
    refine QeR (u:=(Qg^3).map m23)
     (by rw [coeff_map,coeff_zero_eq_constantCoeff,map_pow,
       ←coeff_zero_eq_constantCoeff,Qgn]; simp) ?_
    rw [←map_mul]; ext k; rw [coeff_map,map_zero]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 23).mpr (hm k)
   intro n hg ho
   have ha:=congr_arg (coeff n) hq
   rw [coeff_map,map_zero,map_sub,map_sub,map_sub,map_sub,
    show (3:PowerSeries ℤ)*Qbg=C 3*Qbg by simp [map_ofNat],
    coeff_C_mul] at ha
   simp only [m23,eq_intCast,QhB n hg,sub_zero,
    QbB,coeff_mk] at ha
   have hM:¬ 13^2∣ n:=fun hd =>
    Qfm (by decide) (by omega) (dvd_trans (dvd_pow_self 13 (by decide)) hd)
   rw [if_neg hM,add_zero,show (-1:ℤ)^10=1 by decide,one_mul,ho] at ha
   simp only [Int.cast_add,Int.cast_mul,Int.cast_pow,
    Int.cast_ofNat,Int.cast_one,Nat.cast_ofNat] at ha
   rw [QlZ] at ha
   have he:((coeff (13^2*n) Qbg:ℤ):ZMod 23)=0:=by linear_combination ha
   have hb:=hk (13^2*n); rw [he] at hb
   rw [show 23*13^2*n=23*(13^2*n) by ring]
   exact (ZMod.natCast_eq_zero_iff _ 23).mp ((mul_eq_zero.mp hb).resolve_left (pow_ne_zero _ Qnl))
end
end A2603
end
theorem OMA.solution : type_of% @OMA.S_arxiv_2603_08510.main :=
 A2603.main_of_parts A2603.Qdt A2603.QdL A2603.Qf0 A2603.Qfo A2603.Qf5 A2603.Qhm
  A2603.Qia A2603.Qg8
  A2603.QeH (fun k _ c=>A2603.Qdi k c)
  A2603.Qfz
  A2603.Qgh A2603.QhZ A2603.Qgv A2603.Qg4
  A2603.QhB
