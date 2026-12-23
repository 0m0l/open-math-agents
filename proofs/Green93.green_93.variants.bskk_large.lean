import FormalConjectures.GreensOpenProblems.«93»
import Mathlib
section
namespace OMA.aU
open Polynomial Filter
open scoped Topology
def H1:Prop:=∀N Q R l:ℕ,35≤N→Q*R=210→1<Q→l<R→
  (∑k∈Finset.range Q, ‖(∑j∈Finset.range N,
    (Complex.exp (Complex.I* ((Real.pi/105:ℝ):ℂ))^ (k*R+l*Q))^j)/(N:ℂ)‖)/Real.sqrt Q≤199/200
def H2:Prop:=by
  classical
  exact ∃c:ℝ,0<c∧∃n₀:ℕ,∀M n:ℕ,1≤M→n₀≤n→
    (Real.log (M:ℝ))^3≤n→
    (∀Q R l:ℕ,Q*R=210→1<Q→l<R→
      (∑k∈Finset.range Q, ‖(∑j∈Finset.range (M+1),
    (Complex.exp (Complex.I* ((Real.pi/105:ℝ):ℂ))^ (k*R+l*Q))^j)/((M+1:ℕ):ℂ)‖)/Real.sqrt Q≤1- (n:ℝ)^(-(1/10:ℝ)))→
    let eligible:=(Finset.univ:Finset (Fin n→Fin (M+1))).filter fun a=>
      (Green93.monicPoly fun j=> (a j:ℕ)).coeff 0≠0
    ((eligible.filter fun a=>∃g:ℤ[X],g∣Green93.monicPoly (fun j=> (a j:ℕ))∧
      0<g.natDegree∧2*g.natDegree≤n).card:ℝ)≤
      (n:ℝ)^(-c)*eligible.card
lemma bo {n:ℕ} (a:Fin n→ℕ):
    IsMonicOfDegree (Green93.monicPoly a) n:=by
  cases n with
  | zero=>simp [Green93.monicPoly]
  | succ n=>
    unfold Green93.monicPoly
    apply (isMonicOfDegree_X_pow ℤ (n+1)).add_right
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ ?_) (Nat.lt_succ_self n)
    intro i _
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ i.isLt)
lemma c2 {n:ℕ} (a:Fin n→ℕ) (i:Fin n):
    (Green93.monicPoly a).coeff i.val=(a i:ℤ):=by
  classical
  simp only [Green93.monicPoly,coeff_add,coeff_X_pow,if_neg i.isLt.ne,zero_add,
    finsetSum_coeff,coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ a0
    exact if_neg (fun h=>a0 (Fin.ext h.symm))
  · intro hi
    exact (hi (Finset.mem_univ i)).elim
open scoped Classical in
lemma dS {M n:ℕ} (hM:1≤M) (hn:0<n):
    (Finset.univ.filter fun a:Fin n→Fin (M+1)=>
      (Green93.monicPoly fun j=> (a j:ℕ)).coeff 0≠0).Nonempty:=by
  let ones:Fin n→Fin (M+1):=fun _=> ⟨1,by omega⟩
  refine ⟨ones,Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  have h:=c2 (fun j=> (ones j:ℕ)) ⟨0,hn⟩
  rw [h]
  norm_num [ones]
lemma db (f:ℤ[X]) (hm:f.Monic)
    (cp:0<f.natDegree) (a0:¬Irreducible f):
    ∃g:ℤ[X],g∣f∧0<g.natDegree∧2*g.natDegree≤f.natDegree:=by
  classical
  have hf:f≠1:=by
    intro heq
    simp [heq] at cp
  rw [hm.irreducible_iff_lt_natDegree_lt hf] at a0
  push Not at a0
  obtain ⟨g,-,hg,bs⟩:=a0
  rw [Finset.mem_Ioc] at hg
  exact ⟨g,bs,hg.1,by omega⟩
theorem main:H1→H2→type_of%@Green93.green_93.variants.bskk_large:=by
  classical
  intro fy cp
  obtain ⟨c,hc,n₀,eS⟩:=cp
  have lim:Tendsto (fun n:ℕ=> (n:ℝ)^(-(1/10:ℝ))) atTop (𝓝 0):=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/10)).comp tendsto_natCast_atTop_atTop
  obtain ⟨bs,small⟩:=Filter.eventually_atTop.1 (lim.eventually_le_const (by norm_num : (0:ℝ)<1/200))
  refine ⟨c,hc,max 1 (max n₀ bs), ?_⟩
  intro M n hM hn fx
  have fD:1≤n:=(le_max_left 1 _).trans hn
  have ht:max n₀ bs≤n:=(le_max_right 1 _).trans hn
  have fB:=small n ((le_max_right _ _).trans ht)
  have bound:=eS M n (by omega) ((le_max_left _ _).trans ht) fx (by
    intro Q R l fA hQ hl
    have h:=fy (M+1) Q R l (by omega) fA hQ hl
    linarith)
  let poly (a:Fin n→Fin (M+1)):=Green93.monicPoly (fun j=> (a j:ℕ))
  let eligible:=(Finset.univ:Finset (Fin n→Fin (M+1))).filter fun a=>
    (poly a).coeff 0≠0
  let factors:=eligible.filter fun a=>∃g:ℤ[X],g∣poly a∧
    0<g.natDegree∧2*g.natDegree≤n
  let good:=eligible.filter fun a=>Irreducible (poly a)
  let a0:=eligible.filter fun a=>¬Irreducible (poly a)
  change (factors.card:ℝ)≤ (n:ℝ)^(-c)*eligible.card at bound
  have hSub:a0⊆factors:=by
    intro a ha
    obtain ⟨he,hr⟩:=Finset.mem_filter.mp ha
    have deg: (poly a).natDegree=n:=(bo _).natDegree_eq
    have monic: (poly a).Monic:=(bo _).monic
    obtain ⟨g,hd,hp,hh⟩:=db (poly a) monic (by omega) hr
    rw [deg] at hh
    exact Finset.mem_filter.mpr ⟨he,g,hd,hp,hh⟩
  have fC: (a0.card:ℝ)≤factors.card:=by exact_mod_cast Finset.card_le_card hSub
  have hsum: (good.card:ℝ)+a0.card=eligible.card:=by
    exact_mod_cast (Finset.card_filter_add_card_filter_not
      (s:=eligible) (p:=fun a=>Irreducible (poly a)))
  have fv: (0:ℝ)<eligible.card:=by
    exact_mod_cast Finset.card_pos.mpr (dS (M:=M) (n:=n) (by omega) (by omega))
  have fw:Green93.irreducibleProb M n=(good.card:ℝ)/eligible.card:=by
    simp only [Green93.irreducibleProb,good,eligible,poly,Finset.filter_filter,and_comm]
  rw [fw]
  apply (le_div_iff₀ fv).2
  linarith
end OMA.aU
end
section
namespace cP
open scoped BigOperators
private def sym (m:ℕ):ℕ:=
  let r:=m%210
  if r≤105 then r else 210-r
private def ab (r:ℕ):ℕ:=
  if r≤52 then
    if r≤26 then
      if r≤13 then
        if r≤6 then
          if r≤3 then
            (if r≤1 then (if r≤0 then 0 else 149) else (if r≤2 then 299 else 448))
          else
            (if r≤5 then (if r≤4 then 598 else 747) else 896)
        else
          if r≤10 then
            (if r≤8 then (if r≤7 then 1045 else 1193) else (if r≤9 then 1342 else 1490))
          else
            (if r≤12 then (if r≤11 then 1638 else 1785) else 1932)
      else
        if r≤20 then
          if r≤17 then
            (if r≤15 then (if r≤14 then 2079 else 2225) else (if r≤16 then 2370 else 2515))
          else
            (if r≤19 then (if r≤18 then 2660 else 2804) else 2947)
        else
          if r≤23 then
            (if r≤22 then (if r≤21 then 3089 else 3231) else 3372)
          else
            (if r≤25 then (if r≤24 then 3513 else 3652) else 3791)
    else
      if r≤39 then
        if r≤33 then
          if r≤30 then
            (if r≤28 then (if r≤27 then 3929 else 4066) else (if r≤29 then 4202 else 4337))
          else
            (if r≤32 then (if r≤31 then 4471 else 4604) else 4736)
        else
          if r≤36 then
            (if r≤35 then (if r≤34 then 4866 else 4996) else 5125)
          else
            (if r≤38 then (if r≤37 then 5252 else 5378) else 5503)
      else
        if r≤46 then
          if r≤43 then
            (if r≤41 then (if r≤40 then 5626 else 5748) else (if r≤42 then 5869 else 5988))
          else
            (if r≤45 then (if r≤44 then 6106 else 6223) else 6338)
        else
          if r≤49 then
            (if r≤48 then (if r≤47 then 6451 else 6563) else 6673)
          else
            (if r≤51 then (if r≤50 then 6782 else 6889) else 6994)
  else
    if r≤79 then
      if r≤66 then
        if r≤59 then
          if r≤56 then
            (if r≤54 then (if r≤53 then 6974 else 7089) else (if r≤55 then 7202 else 7313))
          else
            (if r≤58 then (if r≤57 then 7421 else 7527) else 7631)
        else
          if r≤63 then
            (if r≤61 then (if r≤60 then 7733 else 7833) else (if r≤62 then 7930 else 8025))
          else
            (if r≤65 then (if r≤64 then 8118 else 8209) else 8297)
      else
        if r≤73 then
          if r≤70 then
            (if r≤68 then (if r≤67 then 8383 else 8467) else (if r≤69 then 8549 else 8629))
          else
            (if r≤72 then (if r≤71 then 8706 else 8781) else 8853)
        else
          if r≤76 then
            (if r≤75 then (if r≤74 then 8924 else 8992) else 9058)
          else
            (if r≤78 then (if r≤77 then 9122 else 9184) else 9243)
    else
      if r≤92 then
        if r≤86 then
          if r≤83 then
            (if r≤81 then (if r≤80 then 9300 else 9355) else (if r≤82 then 9407 else 9458))
          else
            (if r≤85 then (if r≤84 then 9506 else 9552) else 9595)
        else
          if r≤89 then
            (if r≤88 then (if r≤87 then 9637 else 9676) else 9713)
          else
            (if r≤91 then (if r≤90 then 9748 else 9780) else 9810)
      else
        if r≤99 then
          if r≤96 then
            (if r≤94 then (if r≤93 then 9838 else 9864) else (if r≤95 then 9888 else 9909))
          else
            (if r≤98 then (if r≤97 then 9928 else 9945) else 9959)
        else
          if r≤102 then
            (if r≤101 then (if r≤100 then 9971 else 9982) else 9989)
          else
            (if r≤104 then (if r≤103 then 9995 else 9998) else 10000)
private def aC (r:ℕ):ℕ:=
  if r≤52 then
    if r≤26 then
      if r≤13 then
        if r≤6 then
          if r≤3 then
            (if r≤1 then (if r≤0 then 0 else 150) else (if r≤2 then 300 else 449))
          else
            (if r≤5 then (if r≤4 then 599 else 748) else 897)
        else
          if r≤10 then
            (if r≤8 then (if r≤7 then 1046 else 1194) else (if r≤9 then 1343 else 1491))
          else
            (if r≤12 then (if r≤11 then 1639 else 1786) else 1933)
      else
        if r≤20 then
          if r≤17 then
            (if r≤15 then (if r≤14 then 2080 else 2226) else (if r≤16 then 2371 else 2516))
          else
            (if r≤19 then (if r≤18 then 2661 else 2805) else 2948)
        else
          if r≤23 then
            (if r≤22 then (if r≤21 then 3091 else 3233) else 3374)
          else
            (if r≤25 then (if r≤24 then 3514 else 3654) else 3793)
    else
      if r≤39 then
        if r≤33 then
          if r≤30 then
            (if r≤28 then (if r≤27 then 3931 else 4068) else (if r≤29 then 4204 else 4339))
          else
            (if r≤32 then (if r≤31 then 4474 else 4607) else 4739)
        else
          if r≤36 then
            (if r≤35 then (if r≤34 then 4870 else 5001) else 5130)
          else
            (if r≤38 then (if r≤37 then 5257 else 5384) else 5510)
      else
        if r≤46 then
          if r≤43 then
            (if r≤41 then (if r≤40 then 5634 else 5757) else (if r≤42 then 5878 else 5999))
          else
            (if r≤45 then (if r≤44 then 6118 else 6236) else 6352)
        else
          if r≤49 then
            (if r≤48 then (if r≤47 then 6467 else 6580) else 6692)
          else
            (if r≤51 then (if r≤50 then 6802 else 6911) else 7019)
  else
    if r≤79 then
      if r≤66 then
        if r≤59 then
          if r≤56 then
            (if r≤54 then (if r≤53 then 7125 else 7229) else (if r≤55 then 7332 else 7433))
          else
            (if r≤58 then (if r≤57 then 7532 else 7630) else 7726)
        else
          if r≤63 then
            (if r≤61 then (if r≤60 then 7820 else 7912) else (if r≤62 then 8003 else 8092))
          else
            (if r≤65 then (if r≤64 then 8179 else 8265) else 8348)
      else
        if r≤73 then
          if r≤70 then
            (if r≤68 then (if r≤67 then 8430 else 8510) else (if r≤69 then 8587 else 8663))
          else
            (if r≤72 then (if r≤71 then 8738 else 8810) else 8880)
        else
          if r≤76 then
            (if r≤75 then (if r≤74 then 8948 else 9015) else 9079)
          else
            (if r≤78 then (if r≤77 then 9141 else 9202) else 9260)
    else
      if r≤92 then
        if r≤86 then
          if r≤83 then
            (if r≤81 then (if r≤80 then 9316 else 9370) else (if r≤82 then 9422 else 9473))
          else
            (if r≤85 then (if r≤84 then 9521 else 9567) else 9611)
        else
          if r≤89 then
            (if r≤88 then (if r≤87 then 9652 else 9692) else 9730)
          else
            (if r≤91 then (if r≤90 then 9765 else 9799) else 9830)
      else
        if r≤99 then
          if r≤96 then
            (if r≤94 then (if r≤93 then 9859 else 9886) else (if r≤95 then 9911 else 9934))
          else
            (if r≤98 then (if r≤97 then 9955 else 9974) else 9990)
        else
          if r≤102 then
            (if r≤101 then (if r≤100 then 10000 else 10000) else 10000)
          else
            (if r≤104 then (if r≤103 then 10000 else 10000) else 10000)
private def aD:ℕ→ℕ
  | 2=>14142
  | 3=>17320
  | 5=>22360
  | 6=>24494
  | 7=>26457
  | 10=>31622
  | 14=>37416
  | 15=>38729
  | 21=>45825
  | 30=>54772
  | 35=>59160
  | 42=>64807
  | 70=>83666
  | 105=>102469
  | 210=>144913
  | _=>0
private def b1 (N0 r:ℕ):ℕ:=
  if r=0 then 1000000
  else min 1000000 ((1000000*10000+N0*ab r-1)/ (N0*ab r))
private def bd (N k:ℕ):ℕ:=
  let rk:=sym k
  let rn:=sym (k*N)
  if rk=0 then 1000000
  else if rn=0 then 0
  else min 1000000 ((1000000*aC rn+N*ab rk-1)/ (N*ab rk))
private def bb:List ℕ:=
  [2,3,5,6,7,10,14,15,21,30,35,42,70,105,210]
private def cn (r:ℕ):Bool:=
  decide (0<ab r)&&
    decide (ab r* (6*420000^3)≤10000* (6*420000^2* (6283*r)- (6283*r)^3))
private def cq (r:ℕ):Bool:=
  decide (0<ab r)&&
    decide (6283*r≤659736)&&
    decide (ab r* (2*420000^2)≤10000* (2*420000^2- (659736-6283*r)^2))
private def d8 (r:ℕ):Bool:=
  let a:=1309*r
  decide (aC r=10000) ||
    decide (10000* (120*87500^4*a+a^5)≤
      aC r* (120*87500^5)+10000* (20*87500^2*a^3))
private def cU (Q l:ℕ):Bool:=
  let N0:=if Q=210 then 53 else 35
  let tot:=((List.range Q).map fun k=>b1 N0 (sym (k* (210/Q)+l*Q))).sum
  decide (200*10000*tot≤199*1000000*aD Q)
private def d1 (N:ℕ):Bool:=
  let tot:=((List.range 210).map fun k=>bd N k).sum
  decide (200*10000*tot≤199*1000000*aD 210)
private def fi:Bool:=(List.range' 1 52).all cn
private def fj:Bool:=(List.range' 53 52).all cq
private def fk:Bool:=(List.range' 1 104).all d8
private def fl:Bool:=bb.all fun Q=>decide (0<aD Q)&&decide (aD Q^2≤100000000*Q)
private def f7:Bool:=bb.all fun Q=> (List.range (210/Q)).all (cU Q)
private def f8:Bool:=(List.range' 35 18).all d1
private theorem d6:fi=true:=by decide +kernel
private theorem d7:fj=true:=by decide +kernel
private theorem fm:fk=true:=by decide +kernel
private theorem fo:fl=true:=by decide +kernel
private theorem fa:f7=true:=by decide +kernel
private theorem fb:f8=true:=by decide +kernel
private lemma bH (m:ℕ):sym m≤105:=by
  dsimp [sym]
  have hm:=Nat.mod_lt m (by decide :0<210)
  split_ifs <;>omega
private lemma dh {x:ℝ} (hx:0≤x):
    Real.cos x≤1-x^2/2+x^4/24:=by
  let f:ℝ→ℝ:=fun t=>1-t^2/2+t^4/24-Real.cos t
  have a0:∀t:ℝ,HasDerivAt f (Real.sin t- (t-t^3/6)) t:=by
    intro t
    have eS:=(hasDerivAt_pow 2 t).div_const (2:ℝ)
    have fv:=(hasDerivAt_pow 4 t).div_const (24:ℝ)
    exact ((((hasDerivAt_const t (1:ℝ)).sub eS).add fv).sub (Real.hasDerivAt_cos t)).congr_deriv
      (by simp;ring)
  have cp:MonotoneOn f (Set.Ici 0):=by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact Continuous.continuousOn (by fun_prop)
    · exact Differentiable.differentiableOn (fun t=> (a0 t).differentiableAt)
    · intro t ht
      rw [(a0 t).deriv]
      have fw:0≤t:=le_of_lt (by simpa [interior_Ici] using ht)
      linarith [Real.sin_ge_sub_cube fw]
  have bs:=cp (Set.mem_Ici.mpr le_rfl) hx hx
  dsimp only [f] at bs
  norm_num at bs
  linarith
private lemma dx {x:ℝ} (hx:0≤x):
    Real.sin x≤x-x^3/6+x^5/120:=by
  let f:ℝ→ℝ:=fun t=>t-t^3/6+t^5/120-Real.sin t
  have a0:∀t:ℝ,HasDerivAt f (1-t^2/2+t^4/24-Real.cos t) t:=by
    intro t
    have eS:=(hasDerivAt_pow 3 t).div_const (6:ℝ)
    have fv:=(hasDerivAt_pow 5 t).div_const (120:ℝ)
    have h1:HasDerivAt (fun t:ℝ=>t-t^3/6+t^5/120) (1-t^2/2+t^4/24) t:=
      (((hasDerivAt_id t).sub eS).add fv).congr_deriv (by simp;ring)
    exact h1.sub (Real.hasDerivAt_sin t)
  have cp:MonotoneOn f (Set.Ici 0):=by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact Continuous.continuousOn (by fun_prop)
    · exact Differentiable.differentiableOn (fun t=> (a0 t).differentiableAt)
    · intro t ht
      rw [(a0 t).deriv]
      have fw:0≤t:=le_of_lt (by simpa [interior_Ici] using ht)
      linarith [dh fw]
  have bs:=cp (Set.mem_Ici.mpr le_rfl) hx hx
  dsimp only [f] at bs
  norm_num at bs
  linarith
private lemma cZ (m:ℕ):
    |Real.sin ((m:ℝ)*Real.pi/210)| =Real.sin ((sym m:ℝ)*Real.pi/210):=by
  have hdiv:=Nat.mod_add_div m 210
  have heq: (m:ℝ)*Real.pi/210=
      ((m%210:ℕ):ℝ)*Real.pi/210+ ((m/210:ℕ):ℤ)*Real.pi:=by
    have hm: (m:ℝ)=((m%210:ℕ):ℝ)+210* ((m/210:ℕ):ℝ):=by
      exact_mod_cast hdiv.symm
    rw [hm,Int.cast_natCast]
    ring
  rw [heq,Real.sin_add_int_mul_pi,abs_mul]
  have hpow: |(-1:ℝ)^ ((m/210:ℕ):ℤ)| =1:=by
    rw [abs_zpow,abs_neg,abs_one,one_zpow]
  rw [hpow,one_mul]
  have a0:m%210<210:=Nat.mod_lt m (by decide)
  have bs:0≤Real.sin (((m%210:ℕ):ℝ)*Real.pi/210):=by
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) Real.pi_pos.le) (by norm_num)
    · have hle: ((m%210:ℕ):ℝ)≤210:=Nat.cast_le.mpr a0.le
      nlinarith [Real.pi_pos]
  rw [abs_of_nonneg bs]
  dsimp [sym]
  split_ifs with h
  · rfl
  · have cp: ((m%210:ℕ):ℝ)*Real.pi/210=
        Real.pi- ((210-m%210:ℕ):ℝ)*Real.pi/210:=by
      have hle:m%210≤210:=a0.le
      rw [Nat.cast_sub hle]
      push_cast
      ring
    rw [cp,Real.sin_pi_sub]
private lemma f6 {r:ℕ} (a0:0<r) (bs:r≤105):
    0<Real.sin ((r:ℝ)*Real.pi/210):=by
  apply Real.sin_pos_of_pos_of_lt_pi
  · exact div_pos (mul_pos (Nat.cast_pos.mpr a0) Real.pi_pos) (by norm_num)
  · have : (r:ℝ)≤105:=Nat.cast_le.mpr bs
    nlinarith [Real.pi_pos]
private lemma d4 {r:ℕ} (fv:0<r) (fw:r≤105):0<ab r:=by
  by_cases cp:r=105
  · subst cp;decide
  · by_cases eS:r≤52
    · have bs:r∈List.range' 1 52:=List.mem_range'.mpr ⟨r-1,by omega,by omega⟩
      have a0:=List.all_eq_true.mp d6 r bs
      simp only [cn,Bool.and_eq_true,decide_eq_true_eq] at a0
      exact a0.1
    · have bs:r∈List.range' 53 52:=List.mem_range'.mpr ⟨r-53,by omega,by omega⟩
      have a0:=List.all_eq_true.mp d7 r bs
      simp only [cq,Bool.and_eq_true,decide_eq_true_eq] at a0
      exact a0.1.1
private lemma cY {r:ℕ} (fY:0<r) (fH:r≤105):
    (ab r:ℝ)/10000≤Real.sin ((r:ℝ)*Real.pi/210):=by
  have fQ: (3.1415:ℝ)<Real.pi:=Real.pi_gt_d4
  have fP:Real.pi< (3.1416:ℝ):=Real.pi_lt_d4
  have fM: (0:ℝ)<Real.pi:=Real.pi_pos
  have fT: (r:ℝ)≤105:=Nat.cast_le.mpr fH
  have fU: (0:ℝ)≤r:=Nat.cast_nonneg r
  by_cases fE:r=105
  · subst fE
    have fG:ab 105=10000:=by decide
    rw [fG]
    norm_num
    rw [show (105:ℝ)*Real.pi/210=Real.pi/2 by ring,Real.sin_pi_div_two]
  · by_cases fF:r≤52
    · have cp:r∈List.range' 1 52:=List.mem_range'.mpr ⟨r-1,by omega,by omega⟩
      have a0:=List.all_eq_true.mp d6 r cp
      simp only [cn,Bool.and_eq_true,decide_eq_true_eq] at a0
      have eS:ab r* (6*420000^3)≤10000* (6*420000^2* (6283*r)- (6283*r)^3):=
        a0.2
      have fv: (6283*r)^3≤6*420000^2* (6283*r):=by
        have :6283*r≤420000:=by omega
        nlinarith [sq_nonneg (6283*r)]
      have fw: ((6*420000^2* (6283*r)- (6283*r)^3:ℕ):ℝ)=
          6*420000^2* (6283* (r:ℝ))- (6283* (r:ℝ))^3:=by
        rw [Nat.cast_sub fv];norm_cast
      have fB: (ab r:ℝ)* (6*420000^3)≤
          10000* (6*420000^2* (6283* (r:ℝ))- (6283* (r:ℝ))^3):=by
        calc (ab r:ℝ)* (6*420000^3)
            =((ab r* (6*420000^3):ℕ):ℝ):=by norm_cast
          _≤ ((10000* (6*420000^2* (6283*r)- (6283*r)^3):ℕ):ℝ):=Nat.cast_le.mpr eS
          _=10000* (6*420000^2* (6283* (r:ℝ))- (6283* (r:ℝ))^3):=by
              rw [Nat.cast_mul,fw];norm_cast
      let xl:ℝ:=6283* (r:ℝ)/420000
      have fy:0≤xl:=by dsimp [xl];positivity
      have fO: (ab r:ℝ)/10000≤xl-xl^3/6:=by
        dsimp [xl];linarith
      have fN:xl-xl^3/6≤Real.sin xl:=Real.sin_ge_sub_cube fy
      have fx:xl≤ (r:ℝ)*Real.pi/210:=by
        dsimp [xl];nlinarith
      have fJ:Real.sin xl≤Real.sin ((r:ℝ)*Real.pi/210):=by
        have fX: (r:ℝ)≤52:=Nat.cast_le.mpr fF
        apply Real.strictMonoOn_sin.monotoneOn
        · dsimp [xl];exact ⟨by linarith,by linarith⟩
        · exact ⟨by linarith [Real.pi_pos],by nlinarith [Real.pi_pos]⟩
        · exact fx
      linarith
    · have cp:r∈List.range' 53 52:=List.mem_range'.mpr ⟨r-53,by omega,by omega⟩
      have a0:=List.all_eq_true.mp d7 r cp
      simp only [cq,Bool.and_eq_true,decide_eq_true_eq] at a0
      have fC:6283*r≤659736:=a0.1.2
      have fD: (659736-6283*r)^2≤2*420000^2:=by
        have :659736-6283*r≤420000:=by omega
        nlinarith
      have eS:=a0.2
      have hz: ((659736-6283*r:ℕ):ℝ)=659736-6283* (r:ℝ):=by
        rw [Nat.cast_sub fC];norm_cast
      have fI: ((2*420000^2- (659736-6283*r)^2:ℕ):ℝ)=
          2*420000^2- (659736-6283* (r:ℝ))^2:=by
        rw [Nat.cast_sub fD,Nat.cast_pow,hz];norm_cast
      have fB: (ab r:ℝ)* (2*420000^2)≤
          10000* (2*420000^2- (659736-6283* (r:ℝ))^2):=by
        calc (ab r:ℝ)* (2*420000^2)
            =((ab r* (2*420000^2):ℕ):ℝ):=by norm_cast
          _≤ ((10000* (2*420000^2- (659736-6283*r)^2):ℕ):ℝ):=Nat.cast_le.mpr eS
          _=10000* (2*420000^2- (659736-6283* (r:ℝ))^2):=by
              rw [Nat.cast_mul,fI];norm_cast
      let bs:ℝ:=(659736-6283* (r:ℝ))/420000
      have fK: (ab r:ℝ)/10000≤1-bs^2/2:=by
        dsimp [bs];linarith
      let d:ℝ:=Real.pi/2- (r:ℝ)*Real.pi/210
      have fR:0≤d:=by dsimp [d];nlinarith
      have fA:d≤bs:=by dsimp [d,bs];nlinarith
      have fS:d^2≤bs^2:=sq_le_sq' (by linarith) fA
      have fW:1-d^2/2≤Real.cos d:=Real.one_sub_sq_div_two_le_cos
      have fL:Real.sin ((r:ℝ)*Real.pi/210)=Real.cos d:=by
        dsimp [d];rw [Real.cos_pi_div_two_sub]
      linarith
private lemma f5 {r:ℕ} (fD:r≤105):
    Real.sin ((r:ℝ)*Real.pi/210)≤ (aC r:ℝ)/10000:=by
  by_cases cp:r=0
  · subst cp;simp [aC]
  · by_cases a0:r=105
    · subst a0
      have fC:aC 105=10000:=by decide
      rw [fC]
      norm_num
      rw [show (105:ℝ)*Real.pi/210=Real.pi/2 by ring,Real.sin_pi_div_two]
    · have fG:0<r:=Nat.pos_of_ne_zero cp
      have fx:r≤104:=Nat.le_pred_of_lt (lt_of_le_of_ne fD a0)
      have fy: (r:ℝ)≤104:=Nat.cast_le.mpr fx
      have fJ: (0:ℝ)≤r:=Nat.cast_nonneg r
      have eS: (3.1415:ℝ)<Real.pi:=Real.pi_gt_d4
      have fF:Real.pi< (3.1416:ℝ):=Real.pi_lt_d4
      have fB:r∈List.range' 1 104:=List.mem_range'.mpr ⟨r-1,by omega,by omega⟩
      have bs:=List.all_eq_true.mp fm r fB
      simp only [d8,Bool.or_eq_true,decide_eq_true_eq] at bs
      rcases bs with fA | fw
      · rw [fA];norm_num;exact Real.sin_le_one _
      · have fK: (10000:ℝ)* (120*87500^4* (1309* (r:ℝ))+ (1309* (r:ℝ))^5)≤
            (aC r:ℝ)* (120*87500^5)+10000* (20*87500^2* (1309* (r:ℝ))^3):=by
          calc (10000:ℝ)* (120*87500^4* (1309* (r:ℝ))+ (1309* (r:ℝ))^5)
              =((10000* (120*87500^4* (1309*r)+ (1309*r)^5):ℕ):ℝ):=by norm_cast
            _≤ ((aC r* (120*87500^5)+10000* (20*87500^2* (1309*r)^3):ℕ):ℝ):=
                Nat.cast_le.mpr fw
            _=(aC r:ℝ)* (120*87500^5)+10000* (20*87500^2* (1309* (r:ℝ))^3):=by
                norm_cast
        let xh:ℝ:=1309* (r:ℝ)/87500
        have fv:0≤xh:=by dsimp [xh];positivity
        have fH:xh-xh^3/6+xh^5/120≤ (aC r:ℝ)/10000:=by
          dsimp [xh];linarith
        have fE:Real.sin ((r:ℝ)*Real.pi/210)≤Real.sin xh:=by
          apply Real.strictMonoOn_sin.monotoneOn
          · exact ⟨by nlinarith [Real.pi_pos],by nlinarith [Real.pi_pos]⟩
          · exact ⟨by dsimp [xh];linarith [Real.pi_pos],by dsimp [xh];nlinarith [eS,fy]⟩
          · dsimp [xh];nlinarith
        have fI:Real.sin xh≤xh-xh^3/6+xh^5/120:=
          dx fv
        linarith
private lemma cT {num den q:ℕ} (a0:0<den)
    (hq:q=(1000000*num+den-1)/den):
    (num:ℝ)/ (den:ℝ)≤ (q:ℝ)/1000000:=by
  have h1:1000000*num≤q*den:=by
    have cp:=Nat.lt_div_mul_add (a:=1000000*num+den-1) a0
    rw [←hq] at cp
    omega
  have eS: (1000000:ℝ)*num≤q*den:=by exact_mod_cast h1
  have bs: (0:ℝ)<den:=by exact_mod_cast a0
  rw [div_le_div_iff₀ bs (by norm_num)]
  linarith
private lemma bA (m N:ℕ) (hN:0<N):
    ‖(∑j∈Finset.range N,(Complex.exp (Complex.I* ((Real.pi/105:ℝ):ℂ))^m)^j)/ (N:ℂ)‖ ≤1:=by
  let ζ:=Complex.exp (Complex.I* ((Real.pi/105:ℝ):ℂ))
  have a0: ‖ζ^m‖ =1:=by
    simp only [ζ,←Complex.exp_nat_mul]
    rw [show (m:ℂ)* (Complex.I* ((Real.pi/105:ℝ):ℂ))=
        Complex.I* (((m:ℝ)*Real.pi/105:ℝ):ℂ) by push_cast;ring]
    exact Complex.norm_exp_I_mul_ofReal _
  rw [norm_div,Complex.norm_natCast]
  have bs: (0:ℝ)<N:=Nat.cast_pos.mpr hN
  refine div_le_one_of_le₀ ?_ bs.le
  calc ‖∑j∈Finset.range N,(ζ^m)^j‖
      ≤∑j∈Finset.range N, ‖(ζ^m)^j‖ :=norm_sum_le _ _
    _=∑_j∈Finset.range N,(1:ℝ):=by
        refine Finset.sum_congr rfl fun j _=> ?_
        rw [norm_pow,a0,one_pow]
    _=N:=by simp
private lemma c9 (m N:ℕ) (_hN:0<N) (hm:sym m≠0):
    ‖(∑j∈Finset.range N,(Complex.exp (Complex.I* ((Real.pi/105:ℝ):ℂ))^m)^j)/ (N:ℂ)‖ =
      Real.sin ((sym (m*N):ℝ)*Real.pi/210)/
        ((N:ℝ)*Real.sin ((sym m:ℝ)*Real.pi/210)):=by
  let ζ:=Complex.exp (Complex.I* ((Real.pi/105:ℝ):ℂ))
  have fx:0<sym m:=Nat.pos_of_ne_zero hm
  have bs:0<Real.sin ((sym m:ℝ)*Real.pi/210):=f6 fx (bH m)
  have a0 (t:ℕ):ζ^t=Complex.exp (Complex.I* ((2* ((t:ℝ)*Real.pi/210):ℝ):ℂ)):=by
    simp only [ζ,←Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have cp: ‖ζ^m-1‖ =2*Real.sin ((sym m:ℝ)*Real.pi/210):=by
    rw [a0 m]
    have h:=Complex.norm_exp_I_mul_ofReal_sub_one (2* ((m:ℝ)*Real.pi/210))
    rw [show (2* ((m:ℝ)*Real.pi/210))/2=(m:ℝ)*Real.pi/210 by ring,
      Real.norm_eq_abs,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2),cZ] at h
    exact h
  have fv: ‖(ζ^m)^N-1‖ =2*Real.sin ((sym (m*N):ℝ)*Real.pi/210):=by
    rw [←pow_mul,a0 (m*N)]
    have h:=Complex.norm_exp_I_mul_ofReal_sub_one (2* (((m*N:ℕ):ℝ)*Real.pi/210))
    rw [show (2* (((m*N:ℕ):ℝ)*Real.pi/210))/2=((m*N:ℕ):ℝ)*Real.pi/210 by ring,
      Real.norm_eq_abs,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2),cZ] at h
    exact h
  have hmul: (∑j∈Finset.range N,(ζ^m)^j)* (ζ^m-1)=(ζ^m)^N-1:=
    geom_sum_mul (ζ^m) N
  have eS:‖∑j∈Finset.range N,(ζ^m)^j‖ * ‖ζ^m-1‖ = ‖(ζ^m)^N-1‖ :=by
    rw [←norm_mul,hmul]
  have fw:‖∑j∈Finset.range N,(ζ^m)^j‖ =
      Real.sin ((sym (m*N):ℝ)*Real.pi/210)/Real.sin ((sym m:ℝ)*Real.pi/210):=by
    rw [cp,fv] at eS
    rw [eq_div_iff bs.ne']
    linarith
  rw [norm_div,Complex.norm_natCast,fw,div_div,mul_comm (Real.sin _) (N:ℝ)]
private lemma eK (N N0 m:ℕ) (hN:0<N) (fD:N0≤N) (fv:0<N0):
    ‖(∑j∈Finset.range N,(Complex.exp (Complex.I* ((Real.pi/105:ℝ):ℂ))^m)^j)/ (N:ℂ)‖ ≤
      (b1 N0 (sym m):ℝ)/1000000:=by
  by_cases hm:sym m=0
  · simp only [b1,hm,↓reduceIte]
    exact (bA m N hN).trans_eq (by norm_num)
  · simp only [b1,hm,↓reduceIte]
    have bs:0<sym m:=Nat.pos_of_ne_zero hm
    have cp:sym m≤105:=bH m
    have fx:0<ab (sym m):=d4 bs cp
    have fA:=cY bs cp
    have h1:=bA m N hN
    have h2: ‖(∑j∈Finset.range N,(Complex.exp (Complex.I* ((Real.pi/105:ℝ):ℂ))^m)^j)/ (N:ℂ)‖ ≤
        (10000:ℝ)/ ((N0*ab (sym m):ℕ):ℝ):=by
      rw [c9 m N hN hm]
      have fy:Real.sin ((sym (m*N):ℝ)*Real.pi/210)≤1:=Real.sin_le_one _
      have fB: (N0:ℝ)≤N:=Nat.cast_le.mpr fD
      have eS: (0:ℝ)< (ab (sym m):ℝ)/10000:=by positivity
      have fw: (N0:ℝ)* ((ab (sym m):ℝ)/10000)≤
          (N:ℝ)*Real.sin ((sym m:ℝ)*Real.pi/210):=
        mul_le_mul fB fA eS.le (Nat.cast_nonneg N)
      calc Real.sin ((sym (m*N):ℝ)*Real.pi/210)/
              ((N:ℝ)*Real.sin ((sym m:ℝ)*Real.pi/210))
          ≤1/ ((N0:ℝ)* ((ab (sym m):ℝ)/10000)):=
            div_le_div₀ zero_le_one fy (by positivity) fw
        _=10000/ ((N0*ab (sym m):ℕ):ℝ):=by rw [Nat.cast_mul];ring
    have fC:=cT (num:=10000) (den:=N0*ab (sym m)) (Nat.mul_pos fv fx) rfl
    rcases le_total 1000000 ((1000000*10000+N0*ab (sym m)-1)/ (N0*ab (sym m))) with a0 | a0
    · rw [min_eq_left a0];exact h1.trans_eq (by norm_num)
    · rw [min_eq_right a0];exact h2.trans (by exact_mod_cast fC)
private lemma eL (N k:ℕ) (hN:0<N):
    ‖(∑j∈Finset.range N,(Complex.exp (Complex.I* ((Real.pi/105:ℝ):ℂ))^k)^j)/ (N:ℂ)‖ ≤
      (bd N k:ℝ)/1000000:=by
  dsimp [bd]
  by_cases hm:sym k=0
  · simp only [hm,↓reduceIte]
    exact (bA k N hN).trans_eq (by norm_num)
  · simp only [hm,↓reduceIte]
    by_cases bs:sym (k*N)=0
    · simp only [bs,↓reduceIte]
      rw [c9 k N hN hm,bs]
      simp
    · simp only [bs,↓reduceIte]
      have cp:0<sym k:=Nat.pos_of_ne_zero hm
      have fv:sym k≤105:=bH k
      have eS:sym (k*N)≤105:=bH (k*N)
      have fx:0<ab (sym k):=d4 cp fv
      have fA:=cY cp fv
      have fy:=f5 eS
      have h1:=bA k N hN
      have h2: ‖(∑j∈Finset.range N,(Complex.exp (Complex.I* ((Real.pi/105:ℝ):ℂ))^k)^j)/ (N:ℂ)‖ ≤
          (aC (sym (k*N)):ℝ)/ ((N*ab (sym k):ℕ):ℝ):=by
        rw [c9 k N hN hm]
        have fC: (0:ℝ)< (ab (sym k):ℝ)/10000:=by positivity
        have fw: (N:ℝ)* ((ab (sym k):ℝ)/10000)≤
            (N:ℝ)*Real.sin ((sym k:ℝ)*Real.pi/210):=
          mul_le_mul_of_nonneg_left fA (Nat.cast_nonneg N)
        have fD:0≤Real.sin ((sym (k*N):ℝ)*Real.pi/210):=by
          apply Real.sin_nonneg_of_nonneg_of_le_pi
          · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) Real.pi_pos.le) (by norm_num)
          · have : (sym (k*N):ℝ)≤105:=Nat.cast_le.mpr eS
            nlinarith [Real.pi_pos]
        calc Real.sin ((sym (k*N):ℝ)*Real.pi/210)/
                ((N:ℝ)*Real.sin ((sym k:ℝ)*Real.pi/210))
            ≤ ((aC (sym (k*N)):ℝ)/10000)/ ((N:ℝ)* ((ab (sym k):ℝ)/10000)):=
              div_le_div₀ (by positivity) fy (by positivity) fw
          _=(aC (sym (k*N)):ℝ)/ ((N*ab (sym k):ℕ):ℝ):=by
              rw [Nat.cast_mul];field_simp
      have fB:=cT (num:=aC (sym (k*N))) (den:=N*ab (sym k))
        (Nat.mul_pos hN fx) rfl
      rcases le_total 1000000 ((1000000*aC (sym (k*N))+N*ab (sym k)-1)/ (N*ab (sym k))) with a0 | a0
      · rw [min_eq_left a0];exact h1.trans_eq (by norm_num)
      · rw [min_eq_right a0];exact h2.trans (by exact_mod_cast fB)
private lemma fh {Q:ℕ} (hQ:Q∈bb):
    (aD Q:ℝ)/10000≤Real.sqrt Q∧0<aD Q:=by
  have a0:=List.all_eq_true.mp fo Q hQ
  simp only [Bool.and_eq_true,decide_eq_true_eq] at a0
  refine ⟨?_,a0.1⟩
  have cp: (aD Q:ℝ)^2≤100000000* (Q:ℝ):=by
    calc (aD Q:ℝ)^2=((aD Q^2:ℕ):ℝ):=by norm_cast
      _≤ ((100000000*Q:ℕ):ℝ):=Nat.cast_le.mpr a0.2
      _=100000000* (Q:ℝ):=by norm_cast
  have bs: ((aD Q:ℝ)/10000)^2≤ (Q:ℝ):=by linarith
  exact Real.le_sqrt_of_sq_le bs
private lemma eG {Q:ℕ} (eS:∃R,Q*R=210) (cp:1<Q):
    Q∈bb:=by
  obtain ⟨R,hR⟩:=eS
  have fw:Q≤210:=by
    rcases eq_or_ne R 0 with rfl | fv
    · simp at hR
    · have :=Nat.pos_of_ne_zero fv
      nlinarith
  have bs:Q∣210:=⟨R,hR.symm⟩
  have a0:∀q∈List.range 211,1<q→q∣210→q∈bb:=by decide +kernel
  exact a0 Q (List.mem_range.mpr (by omega)) cp bs
private lemma cF (n:ℕ) (f:ℕ→ℕ):
    (((List.range n).map f).sum:ℝ)=∑k∈Finset.range n,(f k:ℝ):=by
  induction n with
  | zero=>simp
  | succ n ih=>
      rw [List.range_succ,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton,
        Nat.cast_add,ih,Finset.sum_range_succ]
private lemma cJ (a b:ℕ) (h:200*10000*a≤199*1000000*b):
    (200:ℝ)*10000* (a:ℝ)≤199*1000000* (b:ℝ):=by
  exact_mod_cast h
theorem fc:OMA.aU.H1:=by
  intro N Q R l hN fx fH hl
  have fv:0<N:=by omega
  have fw:Q∈bb:=eG ⟨R,fx⟩ fH
  have fE:R=210/Q:=by
    have fG:0<Q:=by omega
    exact (Nat.div_eq_of_eq_mul_right fG fx.symm).symm
  obtain ⟨bs,fI⟩:=fh fw
  have eS: (0:ℝ)< (aD Q:ℝ)/10000:=by positivity
  by_cases fF:Q=210∧N<53
  · rcases fF with ⟨rfl,fK⟩
    have fL:R=1:=by omega
    have fM:l=0:=by omega
    subst R;subst l
    have fB:N∈List.range' 35 18:=List.mem_range'.mpr ⟨N-35,by omega,by omega⟩
    have a0:=List.all_eq_true.mp fb N fB
    simp only [d1,decide_eq_true_eq] at a0
    have cp: (∑k∈Finset.range 210,
        ‖(∑j∈Finset.range N,(Complex.exp (Complex.I* ((Real.pi/105:ℝ):ℂ))^ (k*1+0*210))^j)/ (N:ℂ)‖)≤
        (((List.range 210).map fun k=>bd N k).sum:ℝ)/1000000:=by
      rw [cF,Finset.sum_div]
      refine Finset.sum_le_sum fun k _=> ?_
      rw [show k*1+0*210=k by omega]
      exact eL N k fv
    have fD: (200:ℝ)*10000* (((List.range 210).map fun k=>bd N k).sum:ℝ)≤
        199*1000000* (aD 210:ℝ):=cJ _ _ a0
    rw [div_le_iff₀ (eS.trans_le bs)]
    calc ∑k∈Finset.range 210,
            ‖(∑j∈Finset.range N,(Complex.exp (Complex.I* ((Real.pi/105:ℝ):ℂ))^ (k*1+0*210))^j)/ (N:ℂ)‖
        ≤ (((List.range 210).map fun k=>bd N k).sum:ℝ)/1000000:=cp
      _≤ (199/200:ℝ)* ((aD 210:ℝ)/10000):=by linarith
      _≤ (199/200:ℝ)*Real.sqrt 210:=
          mul_le_mul_of_nonneg_left bs (by norm_num)
  · have fC:l∈List.range (210/Q):=List.mem_range.mpr (by omega)
    have a0:=List.all_eq_true.mp (List.all_eq_true.mp fa Q fw) l fC
    simp only [cU,decide_eq_true_eq] at a0
    let N0:=if Q=210 then 53 else 35
    have fA:N0≤N:=by
      dsimp [N0]
      split_ifs with fJ
      · omega
      · exact hN
    have fy:0<N0:=by dsimp [N0];split_ifs <;>omega
    have cp: (∑k∈Finset.range Q,
        ‖(∑j∈Finset.range N,(Complex.exp (Complex.I* ((Real.pi/105:ℝ):ℂ))^ (k*R+l*Q))^j)/ (N:ℂ)‖)≤
        (((List.range Q).map fun k=>b1 N0 (sym (k* (210/Q)+l*Q))).sum:ℝ)/1000000:=by
      rw [cF,Finset.sum_div]
      refine Finset.sum_le_sum fun k _=> ?_
      rw [←fE]
      exact eK N N0 (k*R+l*Q) fv fA fy
    have fD: (200:ℝ)*10000*
        (((List.range Q).map fun k=>b1 N0 (sym (k* (210/Q)+l*Q))).sum:ℝ)≤
        199*1000000* (aD Q:ℝ):=cJ _ _ a0
    rw [div_le_iff₀ (eS.trans_le bs)]
    calc ∑k∈Finset.range Q,
            ‖(∑j∈Finset.range N,(Complex.exp (Complex.I* ((Real.pi/105:ℝ):ℂ))^ (k*R+l*Q))^j)/ (N:ℂ)‖
        ≤ (((List.range Q).map fun k=>b1 N0 (sym (k* (210/Q)+l*Q))).sum:ℝ)/1000000:=cp
      _≤ (199/200:ℝ)* ((aD Q:ℝ)/10000):=by linarith
      _≤ (199/200:ℝ)*Real.sqrt Q:=
          mul_le_mul_of_nonneg_left bs (by norm_num)
end cP
theorem fp:OMA.aU.H1:=
  cP.fc
end
section
section
namespace OMA.b3
open Polynomial Finset
open scoped Classical
open OMA.aU
def H1:Prop:=∃c:ℝ,0<c∧∃N:ℕ,∀M n:ℕ,1≤M→N≤n→
    (Real.log (M:ℝ))^3≤n→ (∀Q R l:ℕ,Q*R=210→1<Q→l<R→
    (∑k∈range Q, ‖(∑j∈range (M+1),
      (Complex.exp (Complex.I* ((Real.pi/105:ℝ):ℂ))^ (k*R+l*Q))^j)/
        ((M+1:ℕ):ℂ)‖)/Real.sqrt Q≤1- (n:ℝ)^ (-(1/10:ℝ)))→
    let E:=univ.filter fun a:Fin n→Fin (M+1)=>
      (Green93.monicPoly fun i=> (a i:ℕ)).coeff 0≠0
    let A:=E.filter fun a=>∃g:ℤ[X],g∣Green93.monicPoly (fun i=> (a i:ℕ))∧
      0<g.natDegree∧ (g.natDegree:ℝ)≤ (n:ℝ)^ (1/10:ℝ)
    (A.card:ℝ)≤ (n:ℝ)^ (-c)/2*E.card
def H2:Prop:=∃c:ℝ,0<c∧∃N:ℕ,∀M n:ℕ,1≤M→N≤n→
    (Real.log (M:ℝ))^3≤n→ (∀Q R l:ℕ,Q*R=210→1<Q→l<R→
    (∑k∈range Q, ‖(∑j∈range (M+1),
      (Complex.exp (Complex.I* ((Real.pi/105:ℝ):ℂ))^ (k*R+l*Q))^j)/
        ((M+1:ℕ):ℂ)‖)/Real.sqrt Q≤1- (n:ℝ)^ (-(1/10:ℝ)))→
    let D:Fin n→Finset (Fin (M+1)):=fun i=>univ.filter fun x:Fin (M+1)=>i.val=0→x.val≠0
    let w: (Fin n→ZMod 210)→ℕ:=fun b=>∏i,((D i).filter fun x=> (x.val:ZMod 210)=b i).card
    let S:=univ.filter fun b:Fin n→ZMod 210=>∃d:ℕ,
      (n:ℝ)^ (1/10:ℝ)<d∧2*d≤n∧
      ∀p:ℕ,p.Prime→∀hp:p∣210,∃g: (ZMod p)[X],
        g.Monic∧g.natDegree=d∧g∣X^n+
          ∑i:Fin n,C (ZMod.castHom hp (ZMod p) (b i))*X^ (i:ℕ)
    ((∑b∈S,w b:ℕ):ℝ)≤
      (n:ℝ)^ (-c)/2* ((∑b:Fin n→ZMod 210,w b:ℕ):ℝ)
section Counting
lemma bB {ι α β:Type} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (D:ι→Finset α) (r:α→β) (S:Finset (ι→β)):
    ((Fintype.piFinset D).filter fun a=> (fun i=>r (a i))∈S).card=
      ∑b∈S,∏i,((D i).filter fun x=>r x=b i).card:=by
  classical
  let A:=(Fintype.piFinset D).filter fun a=> (fun i=>r (a i))∈S
  have a0:∀a∈A,(fun i=>r (a i))∈S:=fun _ h=> (mem_filter.mp h).2
  calc A.card=∑b∈S,(A.filter fun a=> (fun i=>r (a i))=b).card:=
      card_eq_sum_card_fiberwise a0
    _=_:=by
      refine sum_congr rfl fun b hb=> ?_
      have he: (A.filter fun a=> (fun i=>r (a i))=b)=
          Fintype.piFinset (fun i=> (D i).filter fun x=>r x=b i):=by
        ext a
        simp only [A,mem_filter,Fintype.mem_piFinset]
        constructor
        · rintro ⟨⟨ha,_⟩,heq⟩ i
          exact ⟨ha i,congrFun heq i⟩
        · intro h
          have heq: (fun i=>r (a i))=b:=funext fun i=> (h i).2
          exact ⟨⟨fun i=> (h i).1,heq▸hb⟩,heq⟩
      rw [he,Fintype.card_piFinset]
private lemma eT {M n:ℕ} (a:Fin n→Fin (M+1)) (g:ℤ[X])
    (fv:g∣Green93.monicPoly (fun i=> (a i:ℕ))) (p:ℕ) (bs:p.Prime)
    (hp:p∣210):∃q: (ZMod p)[X],q.Monic∧q.natDegree=g.natDegree∧
      q∣X^n+∑i:Fin n,C (ZMod.castHom hp (ZMod p) ((a i).val:ZMod 210))*X^ (i:ℕ):=by
  let _:Fact p.Prime:=⟨bs⟩
  let f:=Green93.monicPoly (fun i=> (a i:ℕ))
  have hf:f.Monic:=(bo (fun i=> (a i:ℕ))).monic
  obtain ⟨h,hmul⟩:=fv
  have cp:g.leadingCoeff*h.leadingCoeff=1:=by
    rw [←Polynomial.leadingCoeff_mul,←hmul]
    exact hf.leadingCoeff
  obtain ⟨g',a0,eS,hdiv⟩:∃g':ℤ[X],g'.Monic∧g'.natDegree=g.natDegree∧g'∣f:=by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp cp with ⟨hg,_⟩ | ⟨hg,_⟩
    · exact ⟨g,hg,rfl,h,hmul⟩
    · refine ⟨-g, ?_,Polynomial.natDegree_neg g,-h, ?_⟩
      · show (-g).leadingCoeff=1
        rw [Polynomial.leadingCoeff_neg,hg,neg_neg]
      · simpa only [neg_mul_neg] using hmul
  let φ:=Int.castRingHom (ZMod p)
  refine ⟨g'.map φ,a0.map _,(a0.natDegree_map _).trans eS, ?_⟩
  have he:f.map φ=X^n+∑i:Fin n,
      C (ZMod.castHom hp (ZMod p) ((a i).val:ZMod 210))*X^ (i:ℕ):=by
    simp [f,φ,Green93.monicPoly,Polynomial.map_sum]
  rw [←he]
  exact map_dvd (Polynomial.mapRingHom φ) hdiv
end Counting
set_option maxHeartbeats 1200000 in
theorem main:H1→H2→OMA.aU.H2:=by
  rintro ⟨c₁,fD,N₁,h₁⟩ ⟨c₂,fE,N₂,h₂⟩
  refine ⟨min c₁ c₂,lt_min fD fE,max 1 (max N₁ N₂), ?_⟩
  intro M n hM hn fx fw
  have fM:1≤n:=(le_max_left _ _).trans hn
  have fL:0<n:=by omega
  have fH:1≤ (n:ℝ):=by exact_mod_cast fM
  have fG:=h₁ M n hM (by omega) fx fw
  have eS:=h₂ M n hM (by omega) fx fw
  let E:=univ.filter fun a:Fin n→Fin (M+1)=>
      (Green93.monicPoly fun i=> (a i:ℕ)).coeff 0≠0
  let D:Fin n→Finset (Fin (M+1)):=fun i=>univ.filter fun x:Fin (M+1)=>i.val=0→x.val≠0
  let w: (Fin n→ZMod 210)→ℕ:=fun b=>∏i,((D i).filter fun x=> (x.val:ZMod 210)=b i).card
  let S:=univ.filter fun b:Fin n→ZMod 210=>∃d:ℕ,
      (n:ℝ)^ (1/10:ℝ)<d∧2*d≤n∧
      ∀p:ℕ,p.Prime→∀hp:p∣210,∃g: (ZMod p)[X],
        g.Monic∧g.natDegree=d∧g∣X^n+
          ∑i:Fin n,C (ZMod.castHom hp (ZMod p) (b i))*X^ (i:ℕ)
  let small:=E.filter fun a=>∃g:ℤ[X],g∣Green93.monicPoly (fun i=> (a i:ℕ))∧
      0<g.natDegree∧ (g.natDegree:ℝ)≤ (n:ℝ)^ (1/10:ℝ)
  let r (x:Fin (M+1)):ZMod 210:=x.val
  let res (a:Fin n→Fin (M+1)):=fun i=>r (a i)
  have a0:E=Fintype.piFinset D:=by
    ext a
    let z:Fin n:=⟨0,fL⟩
    have fC: (Green93.monicPoly fun i=> (a i:ℕ)).coeff 0=((a z).val:ℤ):=
      c2 (fun i=> (a i:ℕ)) z
    simp only [E,D,mem_filter,mem_univ,true_and,Fintype.mem_piFinset,fC,
      ne_eq,Nat.cast_eq_zero]
    constructor
    · intro h i hi
      have fK:i=z:=Fin.ext hi
      simpa only [fK] using h
    · exact fun h=>h z rfl
  let A:=E.filter fun a=>∃g:ℤ[X],g∣Green93.monicPoly (fun i=> (a i:ℕ))∧
    0<g.natDegree∧2*g.natDegree≤n
  let B:=E.filter fun a=>res a∈S
  have fJ:A⊆small∪B:=by
    intro a ha
    obtain ⟨fy,g,fv,fI,fF⟩:=mem_filter.mp ha
    by_cases cp: (g.natDegree:ℝ)≤ (n:ℝ)^ (1/10:ℝ)
    · exact mem_union_left _ (mem_filter.mpr ⟨fy,g,fv,fI,cp⟩)
    · apply mem_union_right
      refine mem_filter.mpr ⟨fy,mem_filter.mpr ⟨mem_univ _,g.natDegree,
        lt_of_not_ge cp,fF, ?_⟩⟩
      exact eT a g fv
  have fA:B.card=∑b∈S,w b:=by
    change (E.filter fun a=>res a∈S).card=_
    rw [a0]
    simpa only [res,w,r] using (bB D r S)
  have fB:E.card=∑b:Fin n→ZMod 210,w b:=by
    rw [a0]
    simpa only [w,r,mem_univ,filter_true] using (bB D r (univ:Finset (Fin n→ZMod 210)))
  change ((∑b∈S,w b:ℕ):ℝ)≤
    (n:ℝ)^ (-c₂)/2* ((∑b:Fin n→ZMod 210,w b:ℕ):ℝ) at eS
  rw [←fA,←fB] at eS
  change (A.card:ℝ)≤ (n:ℝ)^ (-min c₁ c₂)*E.card
  have hsum: (A.card:ℝ)≤ small.card+ (B.card:ℝ):=by
    exact_mod_cast (card_le_card fJ).trans (card_union_le small B)
  have hE: (0:ℝ)≤E.card:=by positivity
  have bs (c:ℝ) (hc:min c₁ c₂≤c):
      (n:ℝ)^ (-c)/2*E.card≤ (n:ℝ)^ (-min c₁ c₂)/2*E.card:=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le fH (neg_le_neg hc)) (by norm_num)) hE
  change (small.card:ℝ)≤ (n:ℝ)^ (-c₁)/2*E.card at fG
  linarith [bs c₁ (min_le_left _ _),bs c₂ (min_le_right _ _)]
end OMA.b3
end
section
open Complex renaming norm_intCast→𝓌,isPrimitiveRoot_exp→𝔈,norm_natCast→𝖁,exp→𝖂
open Finset renaming mem_filter→𝒜,univ→𝒞,mem_univ→𝒥,card_univ→𝒳,sum_le_sum→𝒵,sum_congr→𝒹,sum_const→𝒽,mem_image→𝓃,mem_of_mem_erase→𝓅,card_le_card_of_injOn→𝓈,mem_Icc→𝓍,range→𝓏,prod_eq_zero→𝓑,sum_add_sum_compl→𝓒,not_nonempty_iff_eq_empty→𝓘,Icc→𝓜,card_le_card→𝓣,mem_biUnion→𝓦,card_compl→𝓪,mem_range→𝓭,mem_compl→𝓮,prod_ne_zero_iff→𝓰,card_biUnion_le→𝓱,card_biUnion→𝓹,prod_const→𝓾,card_val→𝔇,card_powersetCard→𝔒,card_erase_of_mem→𝔓,mem_powersetCard→𝔘,ne_of_mem_erase→𝔛,disjoint_filter→𝔜,card_image_le→𝔣,card_le_univ→𝔦,mem_product→𝔪,sum_insert→𝔭,card_range→𝔮,card_bij→𝔴,mul_sum→𝔶,mem_coe→𝔷,val→𝖄,sum_subset→𝖅,sum_sub_distrib→𝖆,sum_mul→𝖇,sum_le_sum_of_subset_of_nonneg→𝖈,sum_ite_eq'→𝖉,sum_ite→𝖊,sum_image→𝖋,sum_eq_zero→𝖌,sum_eq_single→𝖍,sum_eq_multiset_sum→𝖎,sum_const_zero→𝖏,sum_coe_sort→𝖐,sum_add_distrib→𝖑,subset_univ→𝖒,single_le_sum→𝖓,prod_le_prod→𝖔,prod_eq_zero_iff→𝖕,prod_eq_multiset_prod→𝖖,prod_congr→𝖗,powersetCard→𝖘,notMem_empty→𝖙,mul_prod_erase→𝖚,mem_union_right→𝖛,mem_union_left→𝖜,mem_image_of_mem→𝖝,mem_erase→𝖞,mem_antidiagonal→𝖟,max'_mem→Ā,le_max'→ā,induction_on→Ă,filter_subset→ă,ext_iff→Ą,disjoint_left→ą,card_union_le→Ć,card_product→ć,card_image_of_injective→Ĉ,card_filter_le→ĉ,add_sum_erase→Ċ
open Fintype renaming card_fin→𝒯,card_fun→𝓛,piFinset→𝔁,card_coe→𝔂,card_piFinset→𝔚,mem_piFinset→𝔞,card_bool→𝔩,sum_equiv→𝕾,equivFinOfCardEq→𝕿,card→𝖀
open Int renaming castRingHom→𝒢,one_le_abs→𝕊
open Multiset renaming card_map→𝓻,map_map→𝓽,prod_coe→𝕲,powersetCard_map→𝕳,pmap_eq_map→𝕴,ofList→𝕵,map_pmap→𝕶,map_congr→𝕷,map_coe→𝕸,length_toList→𝕹,esymm→𝕺,coe_toList→𝕻
open MvPolynomial renaming aeval→𝒦,psum→𝒱,esymm→𝒲,C→𝒷,rename →𝓀,X→𝓁,psum_isSymmetric→𝓂,aeval_X→𝓗,map→𝓥,coeff_zero→𝔄,aeval_C→𝔊,coeff→𝔑,eval→𝔗,rename_C→𝕔,notMem_support_iff→𝕕,mul_esymm_eq_sum→𝕖,monomial→𝕗,induction_on→𝕘,eval_X→𝕙,eval_C→𝕚,esymm_zero→𝕛,esymmAlgHom→𝕜,esymmAlgEquiv_apply→𝕝,esymmAlgEquiv→𝕞,coeff_sum→𝕟,coeff_monomial→𝕠,coeff_map→𝕡,coeff_C_mul→𝕢,coeff_C→𝕣
open Nat renaming choose→𝒬,mod_eq_of_lt→𝒴,choose_mul_factorial_mul_factorial→𝒻,sub_add_cancel→𝒿,mul_div_cancel'→𝓆,clog→𝓊,pow_le_pow_left→𝓓,factorial_succ→𝓖,pow_le_pow_right→𝓢,add_sub_of_le→𝓬,mul_comm→𝓴,mod_lt→𝔀,lt_succ_iff→𝔍,div_add_mod→𝔎,mul_le_mul→𝔔,eq_of_mul_eq_mul_right→𝔖,strong_induction_on→𝔡,mul_div_cancel_left→𝔢,mod_self→𝔤,totient_prime_pow→𝔧,lt_div_iff_mul_lt→𝔨,pow_lt_pow_right→𝔫,div_le_of_le_mul→𝔬,mul_le_mul_left→𝔲,add_sub_cancel→𝔳,floor→𝔸,sub_sub_self→𝔾,cast_ne_zero→𝕀,totient_mul→𝕁,prime_two→𝕐,le_floor→𝕒,floor_le→𝕓
open Nat.Coprime renaming pow_left→𝔏
open Polynomial renaming eval_prod→𝒾,coeff_eq_zero_of_natDegree_lt→𝓇,coeff_eq_esymm_roots_of_card→𝓉,eval_map→𝓎,monic_X_sub_C→𝓐,aeval_def→𝓚,X_sub_C_ne_zero→𝓠,roots_X_sub_C→𝓧,aeval→𝓨,roots_prod→𝓯,eval_mul→𝓳,map_mul→𝓶,natDegree_prod_of_monic→𝓷,splits_iff_card_roots→𝓺,monic_prod_of_monic→𝓼,coeff_C_mul_X_pow→𝓿,map_cyclotomic→𝔃,coeff_map→𝔐,map_map→𝔙,prod_multiset_X_sub_C_of_monic_of_roots_card_eq→𝕤,natDegree_neg→𝕥,natDegree_le_of_dvd→𝕦,natDegree_cyclotomic→𝕧,mul_coeff_zero→𝕨,leadingCoeff_neg→𝕩,leadingCoeff_mul→𝕪,leadingCoeff→𝕫,finset_sum_coeff→𝕬,coeff_zero_eq_eval_zero→𝕭,coeff_add→𝕮,coeff_X_pow→𝕯,Monic→𝕰
open Polynomial.cyclotomic renaming monic→𝔯,irreducible_rat→𝔰
open Real renaming sqrt→𝒩,log→𝒪,rpow_natCast→𝒰,rpow_mul→𝒶,rpow_le_rpow_of_exponent_le→𝒸,rpow_le_rpow→𝓋,rpow_add→𝓔,sqrt_le_sqrt→𝓙,log_le_sub_one_of_pos→𝓩,sqrt_pos→𝓫,log_pow→𝓲,log_le_log→𝓵,exp→𝓸,one_le_rpow→𝔅,le_log_iff_exp_le→𝔟,exp_one_lt_d9→𝔱,exp_nat_mul→𝔵,log_nonneg→𝔹,sqrt_mul→𝕂,sqrt_div→𝕃,rpow_one→𝕄,log_rpow→𝕆,log_pos→𝕌,log_mul→𝕍,exp_pos→𝕎,exp_log→𝕏,sqrt_sq→Č,sqrt_one→č,sqrt_le_left→Ď,sqrt_eq_rpow→ď,rpow_sub_one→Đ,rpow_neg_one→đ,exp_le_exp→Ē
open Set renaming InjOn→𝔉
namespace OMA.b2
open Polynomial Finset Classical
private lemma cC {G:ℤ[X]} (hG:G.Monic):
    ∃z:Fin G.natDegree→ℂ,
      G.map (𝒢 ℂ)=∏i:Fin G.natDegree,(X-C (z i)):=by
  set Gc:ℂ[X]:=G.map (𝒢 ℂ)
  have cp:Gc.Monic:=hG.map _
  have fx:Gc.natDegree=G.natDegree:=hG.natDegree_map _
  have bs:Gc.Splits:=IsAlgClosed.splits Gc
  have eS:Gc.roots.card=G.natDegree:=by
    rw [←fx]
    exact 𝓺.mp bs
  have fw:Gc=(Gc.roots.map fun r=>X-C r).prod:=by
    have h:=𝕤 cp
      (𝓺.mp bs)
    exact h.symm
  let L:=Gc.roots.toList
  have a0:L.length=G.natDegree:=by
    rw [𝕹,eS]
  refine ⟨fun i=>L.get (i.cast a0.symm), ?_⟩
  rw [fw]
  have fy:Gc.roots=𝕵 L:=(𝕻 _).symm
  rw [fy,𝕸,𝕲]
  have fv:L.map (fun r=>X-C r)=
      List.ofFn (fun i:Fin G.natDegree=>X-C (L.get (i.cast a0.symm))):=by
    apply List.ext_get (by simp [a0])
    intro i h1 h2
    simp [List.get_eq_getElem]
  rw [fv,List.prod_ofFn]
private lemma bX {d:ℕ} (z:Fin d→ℂ) (k:ℕ):
    ((𝒞:Finset (Fin d)).val.map z).esymm k=
      𝒦 z (𝒲 (Fin d) ℤ k):=by
  rw [𝕺,𝒲,map_sum,𝖎]
  simp only [map_prod,𝓗,𝖖]
  rw [𝕳,𝓽]
  have a0: ((𝒞:Finset (Fin d)).powersetCard k).val.map 𝖄=
      (𝒞:Finset (Fin d)).val.powersetCard k:=by
    simp [𝖘,𝕶,𝕴]
  rw [←a0,𝓽]
  congr 1
  refine 𝕷 rfl fun s _=> ?_
  simp [map_multiset_prod,𝓽,Function.comp_def]
private lemma cG {d:ℕ} (G:ℤ[X]) (hG:G.Monic) (hd:G.natDegree=d)
    (z:Fin d→ℂ) (hz:G.map (𝒢 ℂ)=∏i:Fin d,(X-C (z i)))
    (k:ℕ) (hk:k≤d):
    𝒦 z (𝒲 (Fin d) ℤ k)=
      (((-1:ℤ)^k*G.coeff (d-k):ℤ):ℂ):=by
  set Gc:ℂ[X]:=G.map (𝒢 ℂ)
  have eS:Gc.Monic:=hG.map _
  have bs:Gc.natDegree=d:=(hG.natDegree_map _).trans hd
  have cp:Gc.roots=(𝒞:Finset (Fin d)).val.map z:=by
    rw [show Gc=∏i:Fin d,(X-C (z i)) from hz]
    have fA: (∏i:Fin d,(X-C (z i)):ℂ[X])≠0:=
      𝓰.mpr fun i _=>𝓠 _
    rw [𝓯 (f:=fun i:Fin d=> (X-C (z i):ℂ[X])) 𝒞 fA]
    simp [𝓧]
  have fw:Gc.roots.card=Gc.natDegree:=by
    rw [cp,𝓻,𝔇,𝒳,𝒯,bs]
  have a0:=𝓉 fw (k:=d-k) (by omega)
  rw [bs,eS.leadingCoeff,one_mul,𝔾 hk] at a0
  have fv:Gc.coeff (d-k)=(G.coeff (d-k):ℂ):=by
    simp [Gc,𝔐]
  rw [fv] at a0
  have fy:Gc.roots.esymm k=𝒦 z (𝒲 (Fin d) ℤ k):=by
    rw [cp];exact bX z k
  rw [←fy]
  have fx: ((-1:ℂ)^k)* ((-1:ℂ)^k)=1:=by
    rw [←mul_pow];norm_num
  have hmul:=congrArg (fun x:ℂ=> (-1:ℂ)^k*x) a0
  rw [←mul_assoc,fx,one_mul] at hmul
  push_cast
  exact hmul.symm
private lemma c4 {d:ℕ} (G:ℤ[X]) (hG:G.Monic) (hd:G.natDegree=d)
    (z:Fin d→ℂ) (hz:G.map (𝒢 ℂ)=∏i:Fin d,(X-C (z i)))
    (P:MvPolynomial (Fin d) ℤ) (hP:P.IsSymmetric):
    ∃m:ℤ,𝒦 z P=(m:ℂ):=by
  let e:=𝕞 (Fin d) ℤ (𝒯 d)
  let Q:MvPolynomial (Fin d) ℤ:=e.symm ⟨P,hP⟩
  have cp: (e Q).val=P:=congrArg Subtype.val (e.apply_symm_apply ⟨P,hP⟩)
  let a0:Fin d→ℤ:=fun k=> (-1:ℤ)^ (k.val+1)*G.coeff (d- (k.val+1))
  refine ⟨𝔗 a0 Q, ?_⟩
  rw [←cp]
  have bs:∀R:MvPolynomial (Fin d) ℤ,
      𝒦 z (e R).val=((𝔗 a0 R:ℤ):ℂ):=by
    intro R
    induction R using 𝕘 with
    | C a=>
      have : (e (𝒷 a)).val=𝒷 a:=by
        change ((e (algebraMap ℤ (MvPolynomial (Fin d) ℤ) a)).val)=_
        rw [AlgEquiv.commutes]
        rfl
      rw [this,𝔊,𝕚]
      rfl
    | add f g ihf ihg=>
      rw [map_add,Subalgebra.coe_add,map_add,map_add,Int.cast_add,ihf,ihg]
    | mul_X f k ihf=>
      rw [map_mul,Subalgebra.coe_mul,map_mul,map_mul,Int.cast_mul,ihf]
      congr 1
      have hX: (e (𝓁 k)).val=𝒲 (Fin d) ℤ (k.val+1):=by
        rw [𝕝]
        simp [𝕜]
      rw [hX,𝕙]
      exact cG G hG hd z hz (k.val+1) (by omega)
  exact bs Q
private lemma el {R:Type*} [CommSemiring R] {ι:Type*}
    (p:ℕ) [Fact p.Prime] [CharP R p] (s:Finset ι) (f:ι→R):
    (∑i∈s,f i)^p=∑i∈s,(f i)^p:=by
  induction s using Ă with
  | empty=>simp [(Fact.out:p.Prime).ne_zero]
  | insert a s ha ih=>
    rw [𝔭 ha,𝔭 ha,add_pow_char,ih]
private lemma e4 {d p h:ℕ} (hp:p.Prime):
    ∃Q:MvPolynomial (Fin d) ℤ,Q.IsSymmetric∧
      𝒱 (Fin d) ℤ (p*h)- (𝒱 (Fin d) ℤ h)^p=
        𝒷 (p:ℤ)*Q:=by
  have :Fact p.Prime:=⟨hp⟩
  set F:MvPolynomial (Fin d) ℤ:=
    𝒱 (Fin d) ℤ (p*h)- (𝒱 (Fin d) ℤ h)^p
  have eS:F.IsSymmetric:=by
    intro σ
    have h1:=𝓂 (Fin d) ℤ (p*h) σ
    have h2:=𝓂 (Fin d) ℤ h σ
    simp only [F,map_sub,map_pow,h1,h2]
  have cp:𝓥 (𝒢 (ZMod p)) F=0:=by
    simp only [F,map_sub,map_pow]
    have fx:𝓥 (𝒢 (ZMod p)) (𝒱 (Fin d) ℤ (p*h))=
        ∑i:Fin d,(𝓁 i:MvPolynomial (Fin d) (ZMod p))^ (p*h):=by
      simp [𝒱,map_sum,map_pow]
    have fy:𝓥 (𝒢 (ZMod p)) (𝒱 (Fin d) ℤ h)=
        ∑i:Fin d,(𝓁 i:MvPolynomial (Fin d) (ZMod p))^h:=by
      simp [𝒱,map_sum,map_pow]
    rw [fx,fy,el p]
    have heq:∀i:Fin d,
        ((𝓁 i:MvPolynomial (Fin d) (ZMod p))^h)^p=
          (𝓁 i:MvPolynomial (Fin d) (ZMod p))^ (p*h):=fun i=>by
      rw [←pow_mul,𝓴]
    simp_rw [heq]
    exact sub_self _
  have bs:∀m:Fin d→₀ ℕ,(p:ℤ)∣F.coeff m:=by
    intro m
    have h0:𝔑 m (𝓥 (𝒢 (ZMod p)) F)=0:=by
      rw [cp,𝔄]
    rw [𝕡] at h0
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (F.coeff m) p).mp h0
  let Q:MvPolynomial (Fin d) ℤ:=
    ∑m∈F.support,𝕗 m (F.coeff m/ (p:ℤ))
  have a0:F=𝒷 (p:ℤ)*Q:=by
    ext m
    rw [𝕢,𝕟]
    simp only [𝕠]
    rw [𝖉]
    by_cases hm:m∈F.support
    · rw [if_pos hm]
      exact (Int.mul_ediv_cancel' (bs m)).symm
    · rw [if_neg hm,mul_zero]
      exact 𝕕.mp hm
  have fv:Q.IsSymmetric:=by
    intro σ
    have h1:𝒷 (p:ℤ)*𝓀 σ Q=𝒷 (p:ℤ)*Q:=by
      calc 𝒷 (p:ℤ)*𝓀 σ Q
          =𝓀 σ (𝒷 (p:ℤ))*𝓀 σ Q:=by
              rw [𝕔]
        _=𝓀 σ (𝒷 (p:ℤ)*Q):=(map_mul _ _ _).symm
        _=𝓀 σ F:=by rw [←a0]
        _=F:=eS σ
        _=𝒷 (p:ℤ)*Q:=a0
    have fw: (𝒷 (p:ℤ):MvPolynomial (Fin d) ℤ)≠0:=by
      intro hc
      have h0:=congrArg (𝔑 0) hc
      rw [𝕣,if_pos rfl,𝔄] at h0
      exact hp.ne_zero (Int.natCast_eq_zero.mp h0)
    exact mul_left_cancel₀ fw h1
  exact ⟨Q,fv,a0⟩
private lemma dJ {d:ℕ} (u v:Fin d→ℂ)
    (hsum:∀h:ℕ,1≤h→h≤d→∑i:Fin d,u i^h=∑i:Fin d,v i^h):
    ∀k:ℕ,k≤d→
      𝒦 u (𝒲 (Fin d) ℤ k)=
      𝒦 v (𝒲 (Fin d) ℤ k):=by
  intro k hk
  induction k using 𝔡 with
  | h k ih=>
    cases k with
    | zero=>simp [𝕛]
    | succ m=>
      have fw: ((m+1:ℕ):ℂ)≠0:=𝕀.mpr (Nat.succ_ne_zero m)
      have a0:=𝕖 (Fin d) ℤ (m+1)
      have hu:=congrArg (𝒦 u) a0
      have hv:=congrArg (𝒦 v) a0
      simp only [map_mul,map_natCast,map_pow,map_neg,map_one,map_sum] at hu hv
      apply mul_left_cancel₀ fw
      rw [hu,hv]
      congr 1
      refine 𝒹 rfl fun a ha=> ?_
      have eS:a.1< m+1:=(𝒜.mp ha).2
      have fy:a.1+a.2=m+1:=by
        simpa [𝖟] using (𝒜.mp ha).1
      have bs:1≤a.2:=by omega
      have cp:a.2≤d:=by omega
      have fv:𝒦 u (𝒲 (Fin d) ℤ a.1)=
          𝒦 v (𝒲 (Fin d) ℤ a.1):=ih a.1 eS (by omega)
      have fx:𝒦 u (𝒱 (Fin d) ℤ a.2)=
          𝒦 v (𝒱 (Fin d) ℤ a.2):=by
        simp only [𝒱,map_sum,map_pow,𝓗]
        exact hsum a.2 bs cp
      rw [fv,fx]
private lemma dw {d:ℕ} (u v:Fin d→ℂ)
    (fA:∀k:ℕ,k≤d→
      𝒦 u (𝒲 (Fin d) ℤ k)=
      𝒦 v (𝒲 (Fin d) ℤ k)):
    (∏i:Fin d,(X-C (u i)):ℂ[X])=∏i:Fin d,(X-C (v i)):=by
  set Pu:ℂ[X]:=∏i:Fin d,(X-C (u i))
  set Pv:ℂ[X]:=∏i:Fin d,(X-C (v i))
  have fv:Pu.Monic:=𝓼 _ _ fun i _=>𝓐 _
  have fw:Pv.Monic:=𝓼 _ _ fun i _=>𝓐 _
  have a0:Pu.natDegree=d:=by
    rw [𝓷 _ _ fun i _=>𝓐 _]
    simp
  have bs:Pv.natDegree=d:=by
    rw [𝓷 _ _ fun i _=>𝓐 _]
    simp
  have cp:Pu.roots=(𝒞:Finset (Fin d)).val.map u:=by
    rw [𝓯 (f:=fun i:Fin d=> (X-C (u i):ℂ[X])) 𝒞
      (𝓰.mpr fun i _=>𝓠 _)]
    simp [𝓧]
  have eS:Pv.roots=(𝒞:Finset (Fin d)).val.map v:=by
    rw [𝓯 (f:=fun i:Fin d=> (X-C (v i):ℂ[X])) 𝒞
      (𝓰.mpr fun i _=>𝓠 _)]
    simp [𝓧]
  have fx:Pu.roots.card=Pu.natDegree:=by
    rw [cp,𝓻,𝔇,𝒳,𝒯,a0]
  have fy:Pv.roots.card=Pv.natDegree:=by
    rw [eS,𝓻,𝔇,𝒳,𝒯,bs]
  ext k
  by_cases hk:k≤d
  · rw [𝓉 fx (a0▸hk),
      𝓉 fy (bs▸hk),
      a0,bs,fv.leadingCoeff,fw.leadingCoeff]
    congr 1
    have h1:Pu.roots.esymm (d-k)=𝒦 u (𝒲 (Fin d) ℤ (d-k)):=by
      rw [cp];exact bX u (d-k)
    have h2:Pv.roots.esymm (d-k)=𝒦 v (𝒲 (Fin d) ℤ (d-k)):=by
      rw [eS];exact bX v (d-k)
    rw [h1,h2]
    exact fA (d-k) (by omega)
  · rw [𝓇 (by omega),
      𝓇 (by omega)]
private lemma eH {G:ℤ[X]} (hG:G.Monic) (hd:1≤G.natDegree)
    (h0:G.coeff 0≠0):
    (∃z:ℂ,(G.map (𝒢 ℂ)).eval z=0∧
      (2:ℝ)^ ((1:ℝ)/ (8* (G.natDegree:ℝ)^2))< ‖z‖)∨
    (∃z:ℂ,(G.map (𝒢 ℂ)).eval z=0∧∃m:ℕ,1≤ m∧z^m=1):=by
  set d:=G.natDegree
  obtain ⟨z,hz⟩:=cC hG
  by_cases eS:∃i:Fin d,(2:ℝ)^ ((1:ℝ)/ (8* (d:ℝ)^2))< ‖z i‖
  · obtain ⟨i,hi⟩:=eS
    left
    refine ⟨z i, ?_,hi⟩
    rw [hz,𝒾]
    exact 𝓑 (𝒥 i) (by simp)
  · push_neg at eS
    right
    obtain ⟨p,hp,fU,g7⟩:=Nat.exists_prime_lt_and_le_two_mul (4*d) (by omega)
    have fP:∀h:ℕ,1≤h→h≤d→∑i:Fin d,(z i^p)^h=∑i:Fin d,z i^h:=by
      intro h ga gb
      have fN:∑i:Fin d,(z i^p)^h=∑i:Fin d,z i^ (p*h):=
        𝒹 rfl fun i _=>by rw [←pow_mul]
      rw [fN]
      obtain ⟨Sh,fE⟩:=c4 G hG rfl z hz
        (𝒱 (Fin d) ℤ h) (𝓂 _ _ _)
      obtain ⟨a0,fD⟩:=c4 G hG rfl z hz
        (𝒱 (Fin d) ℤ (p*h)) (𝓂 _ _ _)
      obtain ⟨Q,fK,fY⟩:=e4 (d:=d) (h:=h) hp
      obtain ⟨mQ,g0⟩:=c4 G hG rfl z hz Q fK
      have fy:∑i:Fin d,z i^h=(Sh:ℂ):=by
        simpa [𝒱,map_sum,map_pow,𝓗] using fE
      have fx:∑i:Fin d,z i^ (p*h)=(a0:ℂ):=by
        simpa [𝒱,map_sum,map_pow,𝓗] using fD
      have fL: ((a0-Sh^p:ℤ):ℂ)=((p*mQ:ℤ):ℂ):=by
        have h:=congrArg (𝒦 z) fY
        simp only [map_sub,map_pow,map_mul,𝔊,map_intCast,map_natCast,
          eq_intCast,Int.cast_natCast] at h
        rw [fD,fE,g0] at h
        push_cast
        exact h
      have fG:a0-Sh^p=(p:ℤ)*mQ:=Int.cast_injective fL
      have fO: (p:ℤ)∣Sh^p-Sh:=(Int.ModEq.pow_prime_eq_self hp Sh).symm.dvd
      have fX: (p:ℤ)∣a0-Sh:=by
        have fW:=dvd_add (⟨mQ,fG⟩: (p:ℤ)∣a0-Sh^p) fO
        rwa [show a0-Sh^p+ (Sh^p-Sh)=a0-Sh by ring] at fW
      have fw:∀k:ℕ,k≤8*d^2→‖∑i:Fin d,z i^k‖ ≤2* (d:ℝ):=by
        intro k hk
        calc ‖∑i:Fin d,z i^k‖
            ≤∑i:Fin d, ‖z i^k‖ :=norm_sum_le _ _
          _=∑i:Fin d, ‖z i‖ ^k:=𝒹 rfl fun i _=>norm_pow _ _
          _≤∑_i:Fin d,((2:ℝ)^ ((1:ℝ)/ (8* (d:ℝ)^2)))^k:=
              𝒵 fun i _=>pow_le_pow_left₀ (norm_nonneg _) (eS i) k
          _=(d:ℝ)* (2:ℝ)^ ((k:ℝ)/ (8* (d:ℝ)^2)):=by
              rw [𝒽,𝒳,𝒯,nsmul_eq_mul,
                ←𝒰,←𝒶 (by norm_num : (0:ℝ)≤2)]
              congr 2;ring
          _≤ (d:ℝ)* (2:ℝ)^ (1:ℝ):=by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              apply 𝒸 (by norm_num)
              rw [div_le_one (by positivity)]
              exact_mod_cast hk
          _=2* (d:ℝ):=by rw [𝕄];ring
      have g5: |(Sh:ℝ)| ≤2* (d:ℝ):=by
        have hb:=fw h (by nlinarith)
        rw [fy,𝓌] at hb
        exact hb
      have g3: |(a0:ℝ)| ≤2* (d:ℝ):=by
        have hb:=fw (p*h) (by nlinarith)
        rw [fx,𝓌] at hb
        exact hb
      have g4: |(a0-Sh:ℤ)| < (p:ℤ):=by
        have hr: (|(a0-Sh:ℤ)| :ℝ)< (p:ℝ):=by
          have g8: (4* (d:ℝ))< (p:ℝ):=by exact_mod_cast fU
          have g9: |(a0:ℝ)- (Sh:ℝ)| ≤ |(a0:ℝ)| + |(Sh:ℝ)| :=abs_sub _ _
          push_cast
          linarith
        exact_mod_cast hr
      have fM:a0-Sh=0:=by
        obtain ⟨c,hc⟩:=fX
        by_contra g1
        have fZ:c≠0:=fun h0=>g1 (by simp [hc,h0])
        have h1: (p:ℤ)≤ |(a0-Sh:ℤ)| :=by
          rw [hc,abs_mul,abs_of_pos (by exact_mod_cast hp.pos: (0:ℤ)<p)]
          have :1≤ |c| :=𝕊 fZ
          nlinarith
        omega
      rw [fx,fy]
      have :a0=Sh:=sub_eq_zero.mp fM
      rw [this]
    have fI: (∏i:Fin d,(X-C (z i^p)):ℂ[X])=∏i:Fin d,(X-C (z i)):=
      dw (fun i=>z i^p) z
        (dJ (fun i=>z i^p) z fP)
    have fJ:∀w∈𝒞.image z,w^p∈𝒞.image z:=by
      intro w hw
      obtain ⟨i,_,rfl⟩:=𝓃.mp hw
      have fC: (∏j:Fin d,(X-C (z j)):ℂ[X]).eval (z i^p)=0:=by
        rw [←fI,𝒾]
        exact 𝓑 (𝒥 i) (by simp)
      rw [𝒾,𝖕] at fC
      obtain ⟨j,_,hj⟩:=fC
      have heq:z i^p=z j:=sub_eq_zero.mp (by simpa using hj)
      exact 𝓃.mpr ⟨j,𝒥 j,heq.symm⟩
    let i0:Fin d:=⟨0,hd⟩
    have fB:z i0≠0:=by
      intro g2
      have fF: (G.map (𝒢 ℂ)).eval 0=0:=by
        rw [hz,𝒾]
        exact 𝓑 (𝒥 i0) (by simp [g2])
      rw [←𝕭,𝔐] at fF
      exact h0 (by simpa using fF)
    have fT:∀k:ℕ,z i0^ (p^k)∈𝒞.image z:=by
      intro k
      induction k with
      | zero=>simp [𝖝 z (𝒥 i0)]
      | succ k ih=>
        rw [pow_succ,pow_mul]
        exact fJ _ ih
    have bs:¬𝔉 (fun k:ℕ=>z i0^ (p^k)) (𝓏 (d+1):Set ℕ):=by
      intro hinj
      have fH: (𝓏 (d+1)).card≤ (𝒞.image z).card:=
        𝓈 (fun k=>z i0^ (p^k)) (fun k _=>𝔷.mpr (fT k)) hinj
      have g6: (𝒞.image z).card≤d:=by
        exact 𝔣.trans (by rw [𝒳,𝒯])
      rw [𝔮] at fH
      omega
    unfold 𝔉 at bs
    push_neg at bs
    obtain ⟨a,_,b,_,fA,fQ⟩:=bs
    have fR:a<b∨b<a:=Nat.lt_or_gt_of_ne fQ
    have fS:∃m:ℕ,1≤ m∧z i0^m=1:=by
      rcases fR with fv | fv
      · have cp:p^a<p^b:=𝔫 hp.one_lt fv
        refine ⟨p^b-p^a,by omega, ?_⟩
        have hmul:z i0^ (p^a)*z i0^ (p^b-p^a)=z i0^ (p^a)*1:=by
          rw [←pow_add,𝓬 cp.le,mul_one,fA]
        exact mul_left_cancel₀ (pow_ne_zero _ fB) hmul
      · have cp:p^b<p^a:=𝔫 hp.one_lt fv
        refine ⟨p^a-p^b,by omega, ?_⟩
        have hmul:z i0^ (p^b)*z i0^ (p^a-p^b)=z i0^ (p^b)*1:=by
          rw [←pow_add,𝓬 cp.le,mul_one,fA.symm]
        exact mul_left_cancel₀ (pow_ne_zero _ fB) hmul
    refine ⟨z i0, ?_,fS⟩
    rw [hz,𝒾]
    exact 𝓑 (𝒥 i0) (by simp)
private lemma cI (n q:ℕ) (hq:1≤q):
    ((𝒞:Finset (Fin n)).filter fun j:Fin n=>q∣j.val).card=
      (n+q-1)/q:=by
  have cp: ((𝒞:Finset (Fin n)).filter fun j:Fin n=>q∣j.val).card=
      (𝓏 ((n+q-1)/q)).card:=by
    refine 𝔴 (fun j _=>j.val/q) ?_ ?_ ?_
    · intro j hj
      have fA:j.val<n:=j.isLt
      have eS:q∣j.val:=(𝒜.mp hj).2
      rw [𝓭]
      obtain ⟨k,hk⟩:=eS
      rw [hk,𝔢 _ hq]
      have fy:k*q<n:=by nlinarith [𝓴 k q]
      exact (𝔨 (by omega :0<q)).mpr (by omega)
    · intro fv a0 fw bs hdiv
      have h1:q∣fv.val:=(𝒜.mp a0).2
      have h2:q∣fw.val:=(𝒜.mp bs).2
      apply Fin.ext
      rw [←𝓆 h1,←𝓆 h2,hdiv]
    · intro k hk
      rw [𝓭] at hk
      have fx:k*q<n:=by
        have h1:=(𝔨 (by omega :0<q)).mp hk
        omega
      refine ⟨⟨k*q,fx⟩,𝒜.mpr ⟨𝒥 _,dvd_mul_left q k⟩, ?_⟩
      exact Nat.mul_div_cancel k hq
  rw [cp,𝔮]
private lemma bY {n:ℕ} (a:Fin n→ℕ) (z:ℂ):
    ((Green93.monicPoly a).map (𝒢 ℂ)).eval z=
      z^n+∑j:Fin n,(a j:ℂ)*z^j.val:=by
  simp [Green93.monicPoly,𝓎,Polynomial.eval₂_add,Polynomial.eval₂_finset_sum]
private lemma ds {M n q:ℕ} (hM:1≤M) (hq:1≤q)
    (z:ℂ) (hz: (M+1:ℝ)≤ ‖z‖ ^q):
    ((𝒞:Finset (Fin n→Fin (M+1))).filter fun a=>
      ((Green93.monicPoly fun j=> (a j:ℕ)).map (𝒢 ℂ)).eval z=0).card≤
      (M+1)^ (n- (n+q-1)/q):=by
  let S:Finset (Fin n):=𝒞.filter fun j=>q∣j.val
  let T:Finset (Fin n):=Sᶜ
  have hS:S.card=(n+q-1)/q:=cI n q hq
  have hT:T.card=n- (n+q-1)/q:=by
    rw [𝓪,𝒯,hS]
  let g1:=(𝒞:Finset (Fin n→Fin (M+1))).filter fun a=>
    ((Green93.monicPoly fun j=> (a j:ℕ)).map (𝒢 ℂ)).eval z=0
  have hinj:𝔉 (fun (a:Fin n→Fin (M+1)) (j:T)=>a j.val) (g1:Set _):=by
    intro a ha b hb fF
    by_contra g4
    have fw: (𝒞.filter fun j:Fin n=>a j≠b j).Nonempty:=by
      by_contra fx
      rw [𝓘] at fx
      apply g4;funext j
      by_contra hj
      have :j∈𝒞.filter fun j:Fin n=>a j≠b j:=
        𝒜.mpr ⟨𝒥 j,hj⟩
      rw [fx] at this;exact 𝖙 j this
    have bs: (𝒞.filter fun j:Fin n=>a j≠b j)⊆S:=by
      intro j hj
      by_contra g2
      have g3:j∈T:=𝓮.mpr g2
      have heq:=congr_fun fF ⟨j,g3⟩
      exact (𝒜.mp hj).2 heq
    let a0:=𝒞.filter fun j:Fin n=>a j≠b j
    let j0:=a0.max' fw
    have cp:j0∈a0:=Ā a0 fw
    have fM:j0∈S:=bs cp
    have fE:q∣j0.val:=(𝒜.mp fM).2
    obtain ⟨h,hh⟩:=fE
    have fy:=(𝒜.mp ha).2
    have fA:=(𝒜.mp hb).2
    rw [bY] at fy fA
    have fD:∑j∈a0,((a j:ℂ)- (b j:ℂ))*z^j.val=0:=by
      have fJ:∑j:Fin n,((a j:ℂ)- (b j:ℂ))*z^j.val=0:=by
        have h1:∑j:Fin n,(a j:ℂ)*z^j.val=∑j:Fin n,(b j:ℂ)*z^j.val:=by
          linear_combination fy-fA
        calc ∑j:Fin n,((a j:ℂ)- (b j:ℂ))*z^j.val
            =∑j:Fin n,((a j:ℂ)*z^j.val- (b j:ℂ)*z^j.val):=
                𝒹 rfl fun j _=>sub_mul _ _ _
          _=∑j:Fin n,(a j:ℂ)*z^j.val-∑j:Fin n,(b j:ℂ)*z^j.val:=
                𝖆 _ _
          _=0:=sub_eq_zero.mpr h1
      rw [←fJ]
      apply 𝖅 (𝖒 _)
      intro j _ fv
      have hab:a j=b j:=by
        by_contra fY;exact fv (𝒜.mpr ⟨𝒥 j,fY⟩)
      simp [hab]
    have fH: ((a j0:ℂ)- (b j0:ℂ))*z^j0.val=
        -∑j∈a0.erase j0,((a j:ℂ)- (b j:ℂ))*z^j.val:=by
      have h1:=Ċ _ (fun j:Fin n=> ((a j:ℂ)- (b j:ℂ))*z^j.val) cp
      exact eq_neg_of_add_eq_zero_left (h1.trans fD)
    set r:ℝ:= ‖z‖ ^q
    have ga: (M+1:ℝ)≤r:=hz
    have fG: (1:ℝ)<r:=by
      have : (1:ℝ)≤ (M:ℝ):=by exact_mod_cast hM
      linarith
    have fC: (1:ℝ)≤ ‖(a j0:ℂ)- (b j0:ℂ)‖ :=by
      have g6: (a j0:ℕ)≠ (b j0:ℕ):=fun e=> (𝒜.mp cp).2 (Fin.ext e)
      have fT: ((a j0:ℤ)- (b j0:ℤ))≠0:=by omega
      have h1: (1:ℤ)≤ |(a j0:ℤ)- (b j0:ℤ)| :=𝕊 fT
      have hcast: ((a j0:ℂ)- (b j0:ℂ))=(((a j0:ℤ)- (b j0:ℤ):ℤ):ℂ):=by push_cast;ring
      rw [hcast,𝓌]
      exact_mod_cast h1
    have fU:r^h≤ ‖((a j0:ℂ)- (b j0:ℂ))*z^j0.val‖ :=by
      rw [norm_mul,norm_pow,hh,pow_mul]
      calc r^h=1*r^h:=(one_mul _).symm
        _≤ ‖(a j0:ℂ)- (b j0:ℂ)‖ *r^h:=mul_le_mul_of_nonneg_right fC (by positivity)
    have gb:‖-∑j∈a0.erase j0,((a j:ℂ)- (b j:ℂ))*z^j.val‖ ≤r^h-1:=by
      rw [norm_neg]
      have h1:‖∑j∈a0.erase j0,((a j:ℂ)- (b j:ℂ))*z^j.val‖ ≤
          ∑j∈a0.erase j0,(M:ℝ)*r^ (j.val/q):=by
        calc ‖∑j∈a0.erase j0,((a j:ℂ)- (b j:ℂ))*z^j.val‖
            ≤∑j∈a0.erase j0, ‖((a j:ℂ)- (b j:ℂ))*z^j.val‖ :=norm_sum_le _ _
          _≤∑j∈a0.erase j0,(M:ℝ)*r^ (j.val/q):=by
              refine 𝒵 fun j hj=> ?_
              have fv:j∈a0:=𝓅 hj
              have eS:q∣j.val:=(𝒜.mp (bs fv)).2
              rw [norm_mul,norm_pow]
              have hpow: ‖z‖ ^j.val=r^ (j.val/q):=by
                rw [show r= ‖z‖ ^q from rfl,←pow_mul,𝓆 eS]
              rw [hpow]
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              have hcast: ((a j:ℂ)- (b j:ℂ))=(((a j:ℤ)- (b j:ℤ):ℤ):ℂ):=by push_cast;ring
              rw [hcast,𝓌]
              have g7: (a j:ℕ)≤M:=𝔍.mp (a j).isLt
              have g8: (b j:ℕ)≤M:=𝔍.mp (b j).isLt
              have fW: |(a j:ℤ)- (b j:ℤ)| ≤M:=by rw [abs_le];omega
              exact_mod_cast fW
      have h2:∑j∈a0.erase j0,(M:ℝ)*r^ (j.val/q)≤
          ∑i∈𝓏 h,(M:ℝ)*r^i:=by
        have fX:∑j∈a0.erase j0,(M:ℝ)*r^ (j.val/q)=
            ∑i∈ (a0.erase j0).image (fun j:Fin n=>j.val/q),(M:ℝ)*r^i:=by
          symm
          apply 𝖋
          intro fZ fQ g0 fR heq
          dsimp only at heq
          have fK:q∣fZ.val:=(𝒜.mp (bs (𝓅 fQ))).2
          have fL:q∣g0.val:=(𝒜.mp (bs (𝓅 fR))).2
          apply Fin.ext
          rw [←𝓆 fK,←𝓆 fL,heq]
        rw [fX]
        apply 𝖈
        · intro i hi
          obtain ⟨j,hj,rfl⟩:=𝓃.mp hi
          rw [𝓭]
          have fN:j≤j0:=ā a0 j (𝓅 hj)
          have fP:j≠j0:=𝔛 hj
          have fO:j.val<j0.val:=lt_of_le_of_ne fN (fun e=>fP (Fin.ext e))
          have eS:q∣j.val:=(𝒜.mp (bs (𝓅 hj))).2
          rw [hh] at fO
          have :=𝓆 eS
          nlinarith
        · intro i _ _;positivity
      have g9:∑i∈𝓏 h,(M:ℝ)*r^i=(M:ℝ)* ((r^h-1)/ (r-1)):=by
        rw [←𝔶,geom_sum_eq fG.ne']
      have h3: (M:ℝ)* ((r^h-1)/ (r-1))≤r^h-1:=by
        have fB:0<r-1:=by linarith
        have g5: (M:ℝ)≤r-1:=by linarith
        have fS:0≤r^h-1:=by
          have : (1:ℝ)≤r^h:=one_le_pow₀ (by linarith)
          linarith
        calc (M:ℝ)* ((r^h-1)/ (r-1))
            ≤ (r-1)* ((r^h-1)/ (r-1)):=
              mul_le_mul_of_nonneg_right g5 (div_nonneg fS fB.le)
          _=r^h-1:=mul_div_cancel₀ _ fB.ne'
      linarith
    rw [fH] at fU
    linarith
  have fI:=𝓈 (fun (a:Fin n→Fin (M+1)) (j:T)=>a j.val)
    (fun _ _=>𝒥 _) hinj
  simpa [𝓛,𝒯,hT] using fI
private lemma eA {M n:ℕ} (hM:1≤M) (a:Fin n→Fin (M+1))
    (z:ℂ) (hz: ((Green93.monicPoly fun j=> (a j:ℕ)).map (𝒢 ℂ)).eval z=0):
    ‖z‖ ≤ (M+1:ℝ):=by
  by_contra cp
  push_neg at cp
  rw [bY] at hz
  have fw:z^n=-∑j:Fin n,(a j:ℂ)*z^j.val:=eq_neg_of_add_eq_zero_left hz
  have h1: ‖z‖ ^n=‖-∑j:Fin n,(a j:ℂ)*z^j.val‖ :=by
    rw [←norm_pow,fw]
  have eS: (1:ℝ)< ‖z‖ :=by
    have : (1:ℝ)≤ (M:ℝ):=by exact_mod_cast hM
    linarith
  have h2:‖-∑j:Fin n,(a j:ℂ)*z^j.val‖ ≤ ‖z‖ ^n-1:=by
    rw [norm_neg]
    calc ‖∑j:Fin n,(a j:ℂ)*z^j.val‖
        ≤∑j:Fin n, ‖(a j:ℂ)*z^j.val‖ :=norm_sum_le _ _
      _≤∑j:Fin n,(M:ℝ)* ‖z‖ ^j.val:=by
          refine 𝒵 fun j _=> ?_
          rw [norm_mul,norm_pow,𝖁]
          have : ((a j:ℕ):ℝ)≤M:=by exact_mod_cast 𝔍.mp (a j).isLt
          exact mul_le_mul_of_nonneg_right this (by positivity)
      _=(M:ℝ)*∑i∈𝓏 n, ‖z‖ ^i:=by
          rw [←𝔶,Fin.sum_univ_eq_sum_range (fun i=> ‖z‖ ^i) n]
      _=(M:ℝ)* ((‖z‖ ^n-1)/ (‖z‖ -1)):=by rw [geom_sum_eq eS.ne']
      _≤ ‖z‖ ^n-1:=by
          have a0:0< ‖z‖ -1:=by linarith
          have fv: (M:ℝ)≤ ‖z‖ -1:=by linarith
          have bs:0≤ ‖z‖ ^n-1:=by
            have : (1:ℝ)≤ ‖z‖ ^n:=one_le_pow₀ (by linarith)
            linarith
          calc (M:ℝ)* ((‖z‖ ^n-1)/ (‖z‖ -1))
              ≤ (‖z‖ -1)* ((‖z‖ ^n-1)/ (‖z‖ -1)):=
                mul_le_mul_of_nonneg_right fv (div_nonneg bs a0.le)
            _= ‖z‖ ^n-1:=mul_div_cancel₀ _ a0.ne'
  linarith
private lemma dF {G:ℤ[X]} (hG:G.Monic) (B:ℕ)
    (eS:∀z:ℂ,(G.map (𝒢 ℂ)).eval z=0→ ‖z‖ ≤ (B:ℝ)):
    ∀k:ℕ,k<G.natDegree→ |G.coeff k| ≤ ((B+1:ℕ)^G.natDegree:ℤ):=by
  set d:=G.natDegree
  obtain ⟨z,hz⟩:=cC hG
  intro k hk
  have fw:∀i:Fin d, ‖z i‖ ≤ (B:ℝ):=fun i=>by
    apply eS (z i)
    rw [hz,𝒾]
    exact 𝓑 (𝒥 i) (by simp)
  have a0:=cG G hG rfl z hz (d-k) (by omega)
  rw [𝔾 hk.le] at a0
  have fv: |(G.coeff k:ℝ)| ≤ (𝒬 d (d-k):ℝ)* (B:ℝ)^ (d-k):=by
    have h1: ‖(((-1:ℤ)^ (d-k)*G.coeff k:ℤ):ℂ)‖ = |(G.coeff k:ℝ)| :=by
      rw [𝓌]
      push_cast
      rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    rw [←h1,←a0,𝒲,map_sum]
    calc ‖∑t∈ (𝒞:Finset (Fin d)).powersetCard (d-k),
            𝒦 z (∏i∈t,𝓁 i)‖
        ≤∑t∈ (𝒞:Finset (Fin d)).powersetCard (d-k),
            ‖𝒦 z (∏i∈t,𝓁 i)‖ :=norm_sum_le _ _
      _≤∑_t∈ (𝒞:Finset (Fin d)).powersetCard (d-k),(B:ℝ)^ (d-k):=by
          refine 𝒵 fun t ht=> ?_
          rw [map_prod,norm_prod]
          have bs:t.card=d-k:=(𝔘.mp ht).2
          calc ∏i∈t, ‖𝒦 z (𝓁 i)‖
              ≤∏_i∈t,(B:ℝ):=𝖔 (fun _ _=>norm_nonneg _)
                  fun i _=>by simpa using fw i
            _=(B:ℝ)^ (d-k):=by rw [𝓾,bs]
      _=(𝒬 d (d-k):ℝ)* (B:ℝ)^ (d-k):=by
          rw [𝒽,𝔒,𝒳,𝒯,nsmul_eq_mul]
  have cp: (𝒬 d (d-k):ℝ)* (B:ℝ)^ (d-k)≤ ((B:ℝ)+1)^d:=by
    have hsum: ((B:ℝ)+1)^d=∑j∈𝓏 (d+1),(B:ℝ)^j* (1:ℝ)^ (d-j)* (𝒬 d j:ℝ):=by
      rw [add_pow]
    rw [hsum]
    have fx:d-k∈𝓏 (d+1):=𝓭.mpr (by omega)
    have hle:=𝖓 (f:=fun j=> (B:ℝ)^j* (1:ℝ)^ (d-j)* (𝒬 d j:ℝ))
      (fun j _=>by positivity) fx
    simpa [mul_comm] using hle
  have hr: (|G.coeff k| :ℝ)≤ (((B+1:ℕ)^d:ℤ):ℝ):=by
    push_cast
    exact fv.trans cp
  exact_mod_cast hr
private noncomputable def b8 (D B:ℕ):Finset ℤ[X]:=
  (𝓜 1 D).biUnion fun d=>
    (𝔁 fun _:Fin d=>𝓜 (-(B:ℤ)) (B:ℤ)).image fun c=>
      X^d+∑j:Fin d,C (c j)*X^j.val
private lemma dY {D B:ℕ} {G:ℤ[X]} (hG:G.Monic)
    (fv:1≤G.natDegree) (fw:G.natDegree≤D)
    (cp:∀k<G.natDegree, |G.coeff k| ≤ (B:ℤ)):
    G∈b8 D B:=by
  rw [b8,𝓦]
  refine ⟨G.natDegree,𝓍.mpr ⟨fv,fw⟩,𝓃.mpr ?_⟩
  refine ⟨fun j:Fin G.natDegree=>G.coeff j.val, ?_, ?_⟩
  · rw [𝔞]
    intro j
    rw [𝓍]
    exact abs_le.mp (cp j.val j.isLt)
  · ext k
    rw [𝕮,𝕯,𝕬]
    by_cases bs:k<G.natDegree
    · rw [if_neg bs.ne,zero_add]
      rw [𝖍 (⟨k,bs⟩:Fin G.natDegree)]
      · simp
      · intro j _ fx
        rw [𝓿,if_neg (fun e=>fx (Fin.ext e.symm))]
      · intro h;exact (h (𝒥 _)).elim
    · have eS:∑j:Fin G.natDegree,(C (G.coeff j.val)*X^j.val).coeff k=0:=
        𝖌 fun j _=>by
          rw [𝓿,if_neg (by omega)]
      rw [eS,add_zero]
      by_cases a0:k=G.natDegree
      · rw [if_pos a0,a0];exact hG.leadingCoeff.symm
      · rw [if_neg a0]
        exact (𝓇 (by omega)).symm
private lemma dA (D B:ℕ):
    (b8 D B).card≤D* (2*B+1)^D:=by
  calc (b8 D B).card
      ≤∑d∈𝓜 1 D,
          ((𝔁 fun _:Fin d=>𝓜 (-(B:ℤ)) (B:ℤ)).image fun c=>
            X^d+∑j:Fin d,C (c j)*X^j.val).card:=𝓱
    _≤∑d∈𝓜 1 D,(2*B+1)^d:=by
        refine 𝒵 fun d _=>𝔣.trans ?_
        rw [𝔚]
        simp only [Int.card_Icc,𝓾,𝒳,𝒯]
        have : ((B:ℤ)+1- -(B:ℤ)).toNat=2*B+1:=by omega
        rw [this]
    _≤∑_d∈𝓜 1 D,(2*B+1)^D:=
        𝒵 fun d hd=>𝓢 (by omega) (𝓍.mp hd).2
    _=D* (2*B+1)^D:=by simp
private lemma di {f g:ℤ[X]} (hf:f.Monic) (cp:g∣f):
    ∃G:ℤ[X],G.Monic∧G∣f∧G.natDegree=g.natDegree:=by
  obtain ⟨h,a0⟩:=cp
  have eS:g.leadingCoeff*h.leadingCoeff=1:=by
    have :=congrArg 𝕫 a0
    rw [hf.leadingCoeff,𝕪] at this
    exact this.symm
  have bs:g.leadingCoeff=1∨g.leadingCoeff=-1:=Int.mul_eq_one_iff_eq_one_or_neg_one.mp eS |>.imp And.left And.left
  rcases bs with h1 | fv
  · exact ⟨g,h1,⟨h,a0⟩,rfl⟩
  · refine ⟨-g, ?_,⟨-h,by rw [a0];ring⟩,𝕥 g⟩
    rw [𝕰,𝕩,fv];norm_num
private lemma e8 {M n:ℕ} (hM:1≤M) (hn:10^12≤n)
    (gk: (𝒪 (M:ℝ))^3≤ (n:ℝ)):
    let D:=𝔸 ((n:ℝ)^ (1/10:ℝ))
    let bs:=(𝒞:Finset (Fin n→Fin (M+1))).filter fun a=>
      ∃G:ℤ[X],G.Monic∧G∣Green93.monicPoly (fun j=> (a j:ℕ))∧
        1≤G.natDegree∧G.natDegree≤D∧
        ∃z:ℂ,(G.map (𝒢 ℂ)).eval z=0∧
          (2:ℝ)^ ((1:ℝ)/ (8* (G.natDegree:ℝ)^2))< ‖z‖
    (bs.card:ℝ)≤ (1/ (n:ℝ))* ((M+1:ℝ)^n):=by
  intro D bs
  have fW:1≤D:=by
    have h1: (1:ℝ)≤ (n:ℝ)^ (1/10:ℝ):=
      𝔅 (by exact_mod_cast (show 1≤n by omega)) (by norm_num)
    exact 𝕒 (by simpa using h1)
  have fE: (D:ℝ)≤ (n:ℝ)^ (1/10:ℝ):=𝕓 (by positivity)
  set B:=(M+2)^D
  set q:=8*D^2* (𝓊 2 (M+1)+1)
  have fw:1≤q:=by dsimp [q];nlinarith
  let cp:=(b8 D B).filter fun G=>
    ∃z:ℂ,(G.map (𝒢 ℂ)).eval z=0∧
      (2:ℝ)^ ((1:ℝ)/ (8* (D:ℝ)^2))< ‖z‖
  have fy:bs⊆cp.biUnion fun G=>
      (𝒞:Finset (Fin n→Fin (M+1))).filter fun a=>
        G∣Green93.monicPoly (fun j=> (a j:ℕ)):=by
    intro a ha
    obtain ⟨_,G,fA,fD,g4,fx,z,fv,eS⟩:=𝒜.mp ha
    rw [𝓦]
    have fX:G∈b8 D B:=by
      apply dY fA g4 fx
      intro k hk
      have fO:∀w:ℂ,(G.map (𝒢 ℂ)).eval w=0→ ‖w‖ ≤ (M+1:ℝ):=by
        intro w hw
        obtain ⟨Q,hQ⟩:=fD
        apply eA (by omega) a w
        rw [hQ,𝓶,𝓳,hw,zero_mul]
      have gn:=dF fA (M+1) (by simpa using fO) k hk
      have fT: ((M+2:ℕ)^G.natDegree:ℤ)≤ ((M+2:ℕ)^D:ℤ):=by
        exact_mod_cast 𝓢 (by omega) fx
      exact gn.trans fT
    have fP: (2:ℝ)^ ((1:ℝ)/ (8* (D:ℝ)^2))< ‖z‖ :=by
      refine lt_of_le_of_lt ?_ eS
      apply 𝒸 (by norm_num)
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      have : (G.natDegree:ℝ)≤ (D:ℝ):=by exact_mod_cast fx
      nlinarith
    exact ⟨G,𝒜.mpr ⟨fX,z,fv,fP⟩,
      𝒜.mpr ⟨𝒥 a,fD⟩⟩
  have g0:∀G∈cp,
      ((𝒞:Finset (Fin n→Fin (M+1))).filter fun a=>
        G∣Green93.monicPoly (fun j=> (a j:ℕ))).card≤
        (M+1)^ (n- (n+q-1)/q):=by
    intro G hG
    obtain ⟨_,z,fv,eS⟩:=𝒜.mp hG
    have g2: (M+1:ℝ)≤ ‖z‖ ^q:=by
      have h1: (2:ℝ)^ (𝓊 2 (M+1)+1)≤ ‖z‖ ^q:=by
        have gd: ((2:ℝ)^ ((1:ℝ)/ (8* (D:ℝ)^2)))^q≤ ‖z‖ ^q:=
          pow_le_pow_left₀ (by positivity) eS.le q
        refine le_trans ?_ gd
        rw [←𝒰 ((2:ℝ)^ ((1:ℝ)/ (8* (D:ℝ)^2))),
          ←𝒶 (by norm_num : (0:ℝ)≤2)]
        have gj: (1:ℝ)/ (8* (D:ℝ)^2)* (q:ℝ)=((𝓊 2 (M+1)+1:ℕ):ℝ):=by
          dsimp [q];push_cast;field_simp
        rw [gj,𝒰]
      have h2: (M+1:ℕ)≤2^ (𝓊 2 (M+1)+1):=
        (Nat.le_pow_clog (by decide :1<2) (M+1)).trans (𝓢 (by decide) (Nat.le_succ _))
      exact (by exact_mod_cast h2: (M+1:ℝ)≤ (2:ℝ)^ (𝓊 2 (M+1)+1)).trans h1
    refine (𝓣 ?_).trans (ds (by omega) fw z g2)
    intro a ha
    obtain ⟨_,Q,hQ⟩:=𝒜.mp ha
    refine 𝒜.mpr ⟨𝒥 a, ?_⟩
    rw [hQ,𝓶,𝓳,fv,zero_mul]
  have fH:bs.card≤ (D* (2*B+1)^D)* (M+1)^ (n- (n+q-1)/q):=by
    calc bs.card
        ≤ (cp.biUnion fun G=> (𝒞:Finset (Fin n→Fin (M+1))).filter fun a=>
            G∣Green93.monicPoly (fun j=> (a j:ℕ))).card:=𝓣 fy
      _≤∑G∈cp,((𝒞:Finset (Fin n→Fin (M+1))).filter fun a=>
            G∣Green93.monicPoly (fun j=> (a j:ℕ))).card:=𝓱
      _≤∑_G∈cp,(M+1)^ (n- (n+q-1)/q):=𝒵 g0
      _=cp.card* (M+1)^ (n- (n+q-1)/q):=by rw [𝒽,smul_eq_mul]
      _≤ (D* (2*B+1)^D)* (M+1)^ (n- (n+q-1)/q):=
          Nat.mul_le_mul_right _ ((ĉ _ _).trans (dA D B))
  set k:=(n+q-1)/q
  have g7:k≤n:=by
    dsimp [k]
    have h3:n+q-1≤q*n:=by
      have :1≤n:=by omega
      have :n+q≤q*n+1:=by nlinarith
      omega
    exact 𝔬 h3
  have fB: (0:ℝ)< (M+1:ℝ):=by positivity
  have gB: (1:ℝ)< (M+1:ℝ):=by exact_mod_cast (show 1<M+1 by omega)
  have gr: (1/2:ℝ)≤𝒪 (M+1:ℝ):=by
    have g3:𝓸 (1/2:ℝ)≤ (M+1:ℝ):=by
      have he:𝓸 (1/2:ℝ)≤2:=by
        have h:=𝔱
        have gq: (𝓸 (1/2:ℝ))^2=𝓸 1:=by
          rw [←𝔵];norm_num
        nlinarith [𝕎 (1/2:ℝ)]
      have : (2:ℝ)≤ (M+1:ℝ):=by exact_mod_cast (show 2≤M+1 by omega)
      linarith
    exact (𝔟 fB).mpr g3
  have fJ:𝒪 (M+2:ℝ)≤4* (n:ℝ)^ (1/3:ℝ):=by
    have fZ: (M+2:ℝ)≤ (M+1:ℝ)^2:=by
      have : (1:ℝ)≤ (M:ℝ):=by exact_mod_cast hM
      nlinarith
    have fY: (M+1:ℝ)≤2* (M:ℝ):=by
      have : (1:ℝ)≤ (M:ℝ):=by exact_mod_cast hM
      linarith
    have h1:𝒪 (M+2:ℝ)≤2* (𝒪 2+𝒪 (M:ℝ)):=by
      have gm: (0:ℝ)< (M:ℝ):=by exact_mod_cast (show 0<M by omega)
      calc 𝒪 (M+2:ℝ)≤𝒪 ((M+1:ℝ)^2):=𝓵 (by positivity) fZ
        _=2*𝒪 (M+1:ℝ):=by rw [𝓲];ring
        _≤2*𝒪 (2* (M:ℝ)):=by linarith [𝓵 fB fY]
        _=2* (𝒪 2+𝒪 (M:ℝ)):=by rw [𝕍 (by norm_num) gm.ne']
    have gx:𝒪 2≤1:=by
      have :=𝓩 (by norm_num : (0:ℝ)<2)
      linarith
    have gy:𝒪 (M:ℝ)≤ (n:ℝ)^ (1/3:ℝ):=by
      have gp:0≤𝒪 (M:ℝ):=𝔹 (by exact_mod_cast hM)
      calc 𝒪 (M:ℝ)=((𝒪 (M:ℝ))^3)^ (1/3:ℝ):=by
            rw [←𝒰,←𝒶 gp];norm_num
        _≤ (n:ℝ)^ (1/3:ℝ):=𝓋 (by positivity) gk (by norm_num)
    have gL: (1:ℝ)≤ (n:ℝ)^ (1/3:ℝ):=
      𝔅 (by exact_mod_cast (show 1≤n by omega)) (by norm_num)
    linarith
  have ga: (q:ℝ)≤48* (D:ℝ)^2*𝒪 (M+1:ℝ):=by
    have gG: (𝓊 2 (M+1):ℝ)≤𝒪 (M+1:ℝ)/𝒪 2+1:=by
      by_cases h1:M+1≤1
      · omega
      · have g9:2^ (𝓊 2 (M+1)-1)<M+1:=
          Nat.pow_pred_clog_lt_self (by decide :1<2) (by omega)
        have g1: (2:ℝ)^ (𝓊 2 (M+1)-1)≤ (M+1:ℝ):=by exact_mod_cast g9.le
        have g8:0<𝒪 2:=𝕌 (by norm_num)
        have h2: ((𝓊 2 (M+1)-1:ℕ):ℝ)*𝒪 2≤𝒪 (M+1:ℝ):=by
          rw [←𝓲];exact 𝓵 (by positivity) g1
        have g5:1≤𝓊 2 (M+1):=by
          have :0<𝓊 2 (M+1):=Nat.clog_pos (by decide) (by omega)
          omega
        have fy: ((𝓊 2 (M+1)-1:ℕ):ℝ)=(𝓊 2 (M+1):ℝ)-1:=by
          rw [Nat.cast_sub g5,Nat.cast_one]
        rw [fy] at h2
        have h3:=(le_div_iff₀ g8).mpr h2
        linarith
    have gw: (1/2:ℝ)≤𝒪 2:=by
      have :𝓸 (1/2:ℝ)≤2:=by
        have h:=𝔱
        have gq: (𝓸 (1/2:ℝ))^2=𝓸 1:=by
          rw [←𝔵];norm_num
        nlinarith [𝕎 (1/2:ℝ)]
      exact (𝔟 (by norm_num)).mpr this
    have hdiv:𝒪 (M+1:ℝ)/𝒪 2≤2*𝒪 (M+1:ℝ):=by
      rw [div_le_iff₀ (𝕌 (by norm_num))]
      nlinarith
    have gv: (𝓊 2 (M+1):ℝ)+1≤6*𝒪 (M+1:ℝ):=by
      linarith
    dsimp [q]
    push_cast
    nlinarith [sq_nonneg (D:ℝ)]
  have g6: (n:ℝ)/ (48* (D:ℝ)^2*𝒪 (M+1:ℝ))≤ (k:ℝ):=by
    have h1: (n:ℝ)≤ (k:ℝ)* (q:ℝ):=by
      have :n≤k*q:=by
        have hdiv:=𝔎 (n+q-1) q
        have gJ:=𝔀 (n+q-1) fw
        have hmul:q* ((n+q-1)/q)=k*q:=𝓴 _ _
        omega
      exact_mod_cast this
    have fC: (0:ℝ)< (q:ℝ):=by exact_mod_cast fw
    calc (n:ℝ)/ (48* (D:ℝ)^2*𝒪 (M+1:ℝ))
        ≤ (n:ℝ)/ (q:ℝ):=div_le_div_of_nonneg_left (by positivity) fC ga
      _≤ (k:ℝ):=(div_le_iff₀ fC).mpr h1
  have fK:𝒪 ((D:ℝ)* (2* (B:ℝ)+1)^D* (n:ℝ))≤
      (k:ℝ)*𝒪 (M+1:ℝ):=by
    have gg:2* (B:ℝ)+1≤ (M+2:ℝ)^ (D+1):=by
      dsimp [B];push_cast
      rw [pow_succ]
      have gN: (3:ℝ)≤ (M+2:ℝ):=by exact_mod_cast (show 3≤M+2 by omega)
      have gH: (1:ℝ)≤ (M+2:ℝ)^D:=one_le_pow₀ (by linarith)
      nlinarith
    have fN: (D:ℝ)* (2* (B:ℝ)+1)^D* (n:ℝ)≤
        (n:ℝ)^2* (M+2:ℝ)^ ((D+1)*D):=by
      have gl: (D:ℝ)≤ (n:ℝ):=by
        have : (n:ℝ)^ (1/10:ℝ)≤ (n:ℝ)^ (1:ℝ):=
          𝒸 (by exact_mod_cast (show 1≤n by omega)) (by norm_num)
        rw [𝕄] at this
        exact fE.trans this
      calc (D:ℝ)* (2* (B:ℝ)+1)^D* (n:ℝ)
          ≤ (n:ℝ)* ((M+2:ℝ)^ (D+1))^D* (n:ℝ):=by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact mul_le_mul gl (pow_le_pow_left₀ (by positivity) gg D) (by positivity) (by positivity)
        _=(n:ℝ)^2* (M+2:ℝ)^ ((D+1)*D):=by rw [←pow_mul];ring
    have gs:𝒪 ((D:ℝ)* (2* (B:ℝ)+1)^D* (n:ℝ))≤
        2*𝒪 (n:ℝ)+ ((D:ℝ)+1)* (D:ℝ)*𝒪 (M+2:ℝ):=by
      calc 𝒪 ((D:ℝ)* (2* (B:ℝ)+1)^D* (n:ℝ))
          ≤𝒪 ((n:ℝ)^2* (M+2:ℝ)^ ((D+1)*D)):=
            𝓵 (by positivity) fN
        _=𝒪 ((n:ℝ)^2)+𝒪 ((M+2:ℝ)^ ((D+1)*D)):=
            𝕍 (by positivity) (by positivity)
        _=2*𝒪 (n:ℝ)+ ((D:ℝ)+1)* (D:ℝ)*𝒪 (M+2:ℝ):=by
            rw [𝓲,𝓲];push_cast;ring
    have a0: (0:ℝ)< (n:ℝ):=by positivity
    have gD: (D:ℝ)^2≤ (n:ℝ)^ (1/5:ℝ):=by
      calc (D:ℝ)^2≤ ((n:ℝ)^ (1/10:ℝ))^2:=pow_le_pow_left₀ (by positivity) fE 2
        _=(n:ℝ)^ (1/5:ℝ):=by rw [←𝒰,←𝒶 a0.le];norm_num
    have fR: ((D:ℝ)+1)* (D:ℝ)≤2* (n:ℝ)^ (1/5:ℝ):=by
      have gM: (1:ℝ)≤ (D:ℝ):=by exact_mod_cast fW
      nlinarith
    have gu: (n:ℝ)^ (4/5:ℝ)/48≤ (k:ℝ)*𝒪 (M+1:ℝ):=by
      have h1: (n:ℝ)/ (48* (D:ℝ)^2)≤ (k:ℝ)*𝒪 (M+1:ℝ):=by
        have :=mul_le_mul_of_nonneg_right g6 (by linarith : (0:ℝ)≤𝒪 (M+1:ℝ))
        have gb: (n:ℝ)/ (48* (D:ℝ)^2*𝒪 (M+1:ℝ))*𝒪 (M+1:ℝ)=
            (n:ℝ)/ (48* (D:ℝ)^2):=by
          have hl:𝒪 (M+1:ℝ)≠0:=by linarith
          field_simp
        rwa [gb] at this
      refine le_trans ?_ h1
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      calc (n:ℝ)^ (4/5:ℝ)* (48* (D:ℝ)^2)
          ≤ (n:ℝ)^ (4/5:ℝ)* (48* (n:ℝ)^ (1/5:ℝ)):=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _=(n:ℝ)*48:=by
            rw [mul_comm (48:ℝ),←mul_assoc,←𝓔 a0];norm_num
    have gz:𝒪 (n:ℝ)≤ (n:ℝ)^ (1/5:ℝ):=by
      have h1:𝒪 ((n:ℝ)^ (1/5:ℝ))≤ (n:ℝ)^ (1/5:ℝ)-1:=
        𝓩 (by positivity)
      rw [𝕆 a0] at h1
      have : (n:ℝ)^ (1/5:ℝ)≥1:=𝔅 (by exact_mod_cast (show 1≤n by omega)) (by norm_num)
      have h2:𝒪 (n:ℝ)≤5* (n:ℝ)^ (1/5:ℝ):=by linarith
      have fF:𝒪 ((n:ℝ)^ (1/10:ℝ))≤ (n:ℝ)^ (1/10:ℝ):=
        (𝓩 (by positivity)).trans (by linarith)
      rw [𝕆 a0] at fF
      have gK: (10:ℝ)≤ (n:ℝ)^ (1/10:ℝ):=by
        have fU: (10:ℝ)^ (10:ℕ)≤ (n:ℝ):=by exact_mod_cast (show 10^10≤n by omega)
        calc (10:ℝ)=((10:ℝ)^ (10:ℕ))^ (1/10:ℝ):=by
              rw [←𝒰,←𝒶 (by norm_num)];norm_num
          _≤ (n:ℝ)^ (1/10:ℝ):=𝓋 (by positivity) fU (by norm_num)
      have gC: (n:ℝ)^ (1/10:ℝ)* (n:ℝ)^ (1/10:ℝ)=(n:ℝ)^ (1/5:ℝ):=by
        rw [←𝓔 a0];norm_num
      nlinarith
    have fL: (n:ℝ)^ (1/5:ℝ)* (n:ℝ)^ (1/3:ℝ)=(n:ℝ)^ (8/15:ℝ):=by
      rw [←𝓔 a0];norm_num
    have gI: (100:ℝ)≤ (n:ℝ)^ (4/15:ℝ):=by
      have gf: (100:ℝ)^ (15:ℕ)≤ (n:ℝ)^ (4:ℕ):=by
        have h1: (10:ℕ)^30≤ (10^12:ℕ)^4:=by norm_num
        have h2: (10^12:ℕ)^4≤n^4:=𝓓 hn 4
        have h3: (100:ℕ)^15=10^30:=by norm_num
        exact_mod_cast h3.le.trans (h1.trans h2)
      calc (100:ℝ)=((100:ℝ)^ (15:ℕ))^ (1/15:ℝ):=by
            rw [←𝒰,←𝒶 (by norm_num)];norm_num
        _≤ ((n:ℝ)^ (4:ℕ))^ (1/15:ℝ):=𝓋 (by positivity) gf (by norm_num)
        _=(n:ℝ)^ (4/15:ℝ):=by
            rw [←𝒰,←𝒶 a0.le];norm_num
    have fQ: (n:ℝ)^ (8/15:ℝ)* (n:ℝ)^ (4/15:ℝ)=(n:ℝ)^ (4/5:ℝ):=by
      rw [←𝓔 a0];norm_num
    have gA: (n:ℝ)^ (1/5:ℝ)≤ (n:ℝ)^ (8/15:ℝ):=
      𝒸 (by exact_mod_cast (show 1≤n by omega)) (by norm_num)
    have gE: ((D:ℝ)+1)* (D:ℝ)*𝒪 (M+2:ℝ)≤8* (n:ℝ)^ (8/15:ℝ):=by
      calc ((D:ℝ)+1)* (D:ℝ)*𝒪 (M+2:ℝ)
          ≤ (2* (n:ℝ)^ (1/5:ℝ))* (4* (n:ℝ)^ (1/3:ℝ)):=
            mul_le_mul fR fJ (𝔹 (by exact_mod_cast (show 1≤M+2 by omega))) (by positivity)
        _=8* (n:ℝ)^ (8/15:ℝ):=by linarith [fL]
    have fF:10* (n:ℝ)^ (8/15:ℝ)≤ (n:ℝ)^ (4/5:ℝ)/48:=by
      have gh: (480:ℝ)≤ (n:ℝ)^ (4/15:ℝ):=by
        have fM: (480:ℝ)^ (15:ℕ)≤ (n:ℝ)^ (4:ℕ):=by
          have h1: (480:ℕ)^15≤ (10^12:ℕ)^4:=by norm_num
          have h2: (10^12:ℕ)^4≤n^4:=𝓓 hn 4
          exact_mod_cast h1.trans h2
        calc (480:ℝ)=((480:ℝ)^ (15:ℕ))^ (1/15:ℝ):=by
              rw [←𝒰,←𝒶 (by norm_num)];norm_num
          _≤ ((n:ℝ)^ (4:ℕ))^ (1/15:ℝ):=𝓋 (by positivity) fM (by norm_num)
          _=(n:ℝ)^ (4/15:ℝ):=by
              rw [←𝒰,←𝒶 a0.le];norm_num
      have gF: (n:ℝ)^ (8/15:ℝ)*480≤ (n:ℝ)^ (4/5:ℝ):=by
        rw [←fQ]
        exact mul_le_mul_of_nonneg_left gh (by positivity)
      linarith
    linarith
  have fI: (D:ℝ)* (2* (B:ℝ)+1)^D* (n:ℝ)≤ (M+1:ℝ)^k:=by
    rw [←𝕏 (by positivity : (0:ℝ)< (D:ℝ)* (2* (B:ℝ)+1)^D* (n:ℝ)),
      ←𝕏 (by positivity : (0:ℝ)< (M+1:ℝ)^k),𝓲]
    exact Ē.mpr fK
  have fS: (bs.card:ℝ)≤ ((D:ℝ)* (2* (B:ℝ)+1)^D)* (M+1:ℝ)^ (n-k):=by
    exact_mod_cast fH
  have fG: (M+1:ℝ)^n=(M+1:ℝ)^k* (M+1:ℝ)^ (n-k):=by
    rw [←pow_add,𝓬 g7]
  rw [fG]
  have a0: (0:ℝ)< (n:ℝ):=by positivity
  calc (bs.card:ℝ)
      ≤ ((D:ℝ)* (2* (B:ℝ)+1)^D)* (M+1:ℝ)^ (n-k):=fS
    _=(1/ (n:ℝ))* (((D:ℝ)* (2* (B:ℝ)+1)^D* (n:ℝ))* (M+1:ℝ)^ (n-k)):=by
        field_simp
    _≤ (1/ (n:ℝ))* ((M+1:ℝ)^k* (M+1:ℝ)^ (n-k)):=by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_right fI (by positivity)
private lemma du (m:ℕ) (hm:1≤ m):
    m≤2* (m.totient)^2:=by
  have fy:∀u:ℕ,1≤u→Odd u→u≤ (u.totient)^2:=by
    intro u
    induction u using 𝔡 with
    | h u ih=>
      intro fR fv
      by_cases hu:u=1
      · subst hu;simp
      · obtain ⟨p,hp,fw⟩:=Nat.exists_prime_and_dvd hu
        have fM:p≠2:=by
          intro h2;subst h2
          obtain ⟨k,hk⟩:=fv
          obtain ⟨t,ht⟩:=fw
          omega
        have fP:3≤p:=by have :=hp.two_le;omega
        let e:=padicValNat p u
        have fC:1≤e:=by
          have :Fact p.Prime:=⟨hp⟩
          exact one_le_padicValNat_of_dvd (by omega) fw
        have fA:p^e∣u:=pow_padicValNat_dvd
        obtain ⟨v,hv⟩:=fA
        have fG:1≤v:=by
          by_contra fS;simp [show v=0 by omega] at hv;omega
        have a0: (p^e).Coprime v:=by
          refine 𝔏 e ?_
          rw [hp.coprime_iff_not_dvd]
          intro fJ
          have :Fact p.Prime:=⟨hp⟩
          have h1:p^ (e+1)∣u:=by
            rw [hv,pow_succ]
            exact mul_dvd_mul_left (p^e) fJ
          have h2:e+1≤padicValNat p u:=(padicValNat_dvd_iff_le (by omega)).mp h1
          omega
        have fI:v<u:=by
          have fL:1<p^e:=one_lt_pow₀ hp.one_lt (by omega)
          nlinarith
        have fF:Odd v:=by
          obtain ⟨k,hk⟩:=fv
          by_contra eS
          rw [Nat.not_odd_iff_even] at eS
          obtain ⟨t,ht⟩:=eS
          have :2∣u:=⟨p^e*t,by rw [hv,ht];ring⟩
          omega
        have fK:v≤v.totient^2:=ih v fI fG fF
        have fD:p^e≤ (p^e).totient^2:=by
          rw [𝔧 hp (by omega)]
          have h1:p^ (e-1)* (p-1)≥p^ (e-1)*2:=𝔲 _ (by omega)
          have h2: (p^ (e-1)* (p-1))^2=p^ (2* (e-1))* (p-1)^2:=by ring
          rw [h2]
          have h3:p≤ (p-1)^2:=by
            have fN: (p-1)+1=p:=𝒿 (by omega)
            nlinarith
          have h4:p^ (e-1)≤p^ (2* (e-1)):=𝓢 hp.pos (by omega)
          calc p^e=p^ (e-1)*p:=by rw [←pow_succ,𝒿 fC]
            _≤p^ (2* (e-1))* (p-1)^2:=𝔔 h4 h3
        rw [hv,𝕁 a0,mul_pow]
        exact 𝔔 fD fK
  let a:=padicValNat 2 m
  have fx:2^a∣m:=pow_padicValNat_dvd
  obtain ⟨u,hu⟩:=fx
  have fE:1≤u:=by
    by_contra fQ;simp [show u=0 by omega] at hu;omega
  have cp:Odd u:=by
    rw [Nat.odd_iff]
    by_contra fO
    have bs:2∣u:=Nat.dvd_of_mod_eq_zero (by omega)
    have h1:2^ (a+1)∣m:=by rw [hu,pow_succ];exact mul_dvd_mul_left (2^a) bs
    have h2:a+1≤padicValNat 2 m:=(padicValNat_dvd_iff_le (by omega)).mp h1
    omega
  have a0: (2^a).Coprime u:=by
    refine 𝔏 a ?_
    rw [𝕐.coprime_iff_not_dvd]
    intro bs
    obtain ⟨k,hk⟩:=cp
    obtain ⟨t,ht⟩:=bs
    omega
  have fB:2^a≤2* (2^a).totient^2:=by
    cases a with
    | zero=>simp
    | succ k=>
      rw [𝔧 𝕐 (by omega)]
      simp only [𝔳,Nat.sub_self,mul_one]
      have :2^k≤ (2^k)^2:=by nlinarith [Nat.one_le_two_pow (n:=k)]
      rw [pow_succ];linarith
  have fH:u≤u.totient^2:=fy u fE cp
  rw [hu,𝕁 a0,mul_pow]
  have hmul:=𝔔 fB fH
  linarith
private lemma ek (r:ℕ) (hr:1≤r):
    (𝒬 r (r/2):ℝ)/ (2:ℝ)^r≤1/𝒩 (r:ℝ):=by
  have fv:∀h:ℕ,((𝒬 (2*h) h:ℝ)/ (4:ℝ)^h)^2≤1/ (2* (h:ℝ)+1):=by
    intro h
    induction h with
    | zero=>norm_num
    | succ h ih=>
      have hrec: (𝒬 (2* (h+1)) (h+1):ℝ)* (h+1:ℝ)=
          (𝒬 (2*h) h:ℝ)* (2* (2*h+1):ℝ):=by
        have cp:𝒬 (2* (h+1)) (h+1)* (h+1)=
            𝒬 (2*h) h* (2* (2*h+1)):=by
          have h3:2* (h+1)=2*h+2:=by omega
          rw [h3]
          have a0:=𝒻 (show h+1≤2*h+2 by omega)
          have bs:=𝒻 (show h≤2*h by omega)
          rw [show 2*h+2- (h+1)=h+1 by omega] at a0
          rw [show 2*h-h=h by omega] at bs
          have fB: (2*h+2).factorial=(2*h+2)* ((2*h+1)* (2*h).factorial):=by
            rw [𝓖,𝓖]
          have fy: (h+1).factorial=(h+1)*h.factorial:=𝓖 h
          have eS:0<h.factorial*h.factorial* (h+1):=by positivity
          apply 𝔖 eS
          calc 𝒬 (2*h+2) (h+1)* (h+1)* (h.factorial*h.factorial* (h+1))
              =𝒬 (2*h+2) (h+1)* ((h+1)*h.factorial)* ((h+1)*h.factorial):=by ring
            _=(2*h+2).factorial:=by rw [←fy,a0]
            _=(2*h+2)* ((2*h+1)* (2*h).factorial):=fB
            _=(2*h+2)* ((2*h+1)* (𝒬 (2*h) h*h.factorial*h.factorial)):=by rw [←bs]
            _=𝒬 (2*h) h* (2* (2*h+1))* (h.factorial*h.factorial* (h+1)):=by ring
        exact_mod_cast cp
      have fA: (𝒬 (2* (h+1)) (h+1):ℝ)/ (4:ℝ)^ (h+1)=
          ((2* (h:ℝ)+1)/ (2* (h:ℝ)+2))* ((𝒬 (2*h) h:ℝ)/ (4:ℝ)^h):=by
        rw [pow_succ]
        have fE: (h:ℝ)+1≠0:=by positivity
        have h4: (4:ℝ)^h≠0:=by positivity
        field_simp
        nlinarith [hrec]
      rw [fA,mul_pow]
      calc ((2* (h:ℝ)+1)/ (2* (h:ℝ)+2))^2* ((𝒬 (2*h) h:ℝ)/ (4:ℝ)^h)^2
          ≤ ((2* (h:ℝ)+1)/ (2* (h:ℝ)+2))^2* (1/ (2* (h:ℝ)+1)):=
            mul_le_mul_of_nonneg_left ih (by positivity)
        _≤1/ (2* ((h+1:ℕ):ℝ)+1):=by
            push_cast
            rw [div_pow,div_mul_div_comm,div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
  have fD: ((𝒬 r (r/2):ℝ)/ (2:ℝ)^r)^2≤1/ (r:ℝ):=by
    rcases Nat.even_or_odd r with ⟨h,rfl⟩ | ⟨h,rfl⟩
    · have h2:h+h=2*h:=by omega
      rw [h2,𝔢 h (by decide :0<2)]
      have h4: (2:ℝ)^ (2*h)=(4:ℝ)^h:=by rw [pow_mul];norm_num
      rw [h4]
      refine (fv h).trans ?_
      apply div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast (show 0<2*h by omega))
      push_cast;linarith
    · have hdiv: (2*h+1)/2=h:=by omega
      rw [hdiv]
      have hrec: (𝒬 (2*h+1) h:ℝ)/ (2:ℝ)^ (2*h+1)≤
          (𝒬 (2*h) h:ℝ)/ (4:ℝ)^h:=by
        have cp:𝒬 (2*h+1) h* (h+1)=𝒬 (2*h) h* (2*h+1):=by
          have a0:=𝒻 (show h≤2*h+1 by omega)
          have bs:=𝒻 (show h≤2*h by omega)
          rw [show 2*h+1-h=h+1 by omega] at a0
          rw [show 2*h-h=h by omega] at bs
          have eS:0<h.factorial*h.factorial:=by positivity
          apply 𝔖 eS
          calc 𝒬 (2*h+1) h* (h+1)* (h.factorial*h.factorial)
              =𝒬 (2*h+1) h*h.factorial* ((h+1)*h.factorial):=by ring
            _=(2*h+1).factorial:=by rw [←𝓖,a0]
            _=(2*h+1)* (2*h).factorial:=𝓖 _
            _=(2*h+1)* (𝒬 (2*h) h*h.factorial*h.factorial):=by rw [←bs]
            _=𝒬 (2*h) h* (2*h+1)* (h.factorial*h.factorial):=by ring
        have hR: (𝒬 (2*h+1) h:ℝ)* ((h:ℝ)+1)=
            (𝒬 (2*h) h:ℝ)* (2* (h:ℝ)+1):=by exact_mod_cast cp
        have fx: (2:ℝ)^ (2*h+1)=2* (4:ℝ)^h:=by
          rw [pow_succ,pow_mul];norm_num;ring
        rw [fx,div_le_div_iff₀ (by positivity) (by positivity)]
        have hle: (2* (h:ℝ)+1)≤2* ((h:ℝ)+1):=by linarith
        nlinarith [hR,show (0:ℝ)≤ (𝒬 (2*h) h:ℝ) by positivity,
          show (0:ℝ)< (4:ℝ)^h by positivity]
      have fC: ((𝒬 (2*h+1) h:ℝ)/ (2:ℝ)^ (2*h+1))^2≤
          ((𝒬 (2*h) h:ℝ)/ (4:ℝ)^h)^2:=
        pow_le_pow_left₀ (by positivity) hrec 2
      exact fC.trans (by push_cast;exact fv h)
  have fw:=𝓙 fD
  rw [Č (by positivity),𝕃 (by norm_num),č] at fw
  exact fw
private lemma eM {L N:ℕ} (hL:1≤L) (hN:2≤N) (t:ℕ):
    (((𝒞:Finset (Fin L→Fin N)).filter fun x=>∑k:Fin L,(x k).val=t).card:ℝ)≤
      (2/𝒩 (L:ℝ))* (N:ℝ)^L:=by
  let fv:=(𝒞:Finset (Fin L→Fin N)).filter fun x=>∑k:Fin L,(x k).val=t
  let a0 (b:Fin L→Fin N) (ε:Fin L→Bool):Fin L→Fin N:=
    fun k=> ⟨((b k).val+if ε k then 1 else 0)%N,𝔀 _ (by omega)⟩
  let bs:=(𝒞:Finset ((Fin L→Fin N)× (Fin L→Bool))).filter fun p=>
    ∑k:Fin L,(a0 p.1 p.2 k).val=t
  have fP:2^L*fv.card=bs.card:=by
    have fZ:bs.card=(fv×ˢ (𝒞:Finset (Fin L→Bool))).card:=by
      refine 𝔴 (fun p _=> (a0 p.1 p.2,p.2)) ?_ ?_ ?_
      · intro p hp
        exact 𝔪.mpr ⟨𝒜.mpr ⟨𝒥 _,(𝒜.mp hp).2⟩,
          𝒥 _⟩
      · intro p₁ _ p₂ _ heq
        have ⟨hx,hε⟩:=Prod.mk.inj heq
        ext :1
        · funext k
          have hk:=congrArg Fin.val (congr_fun hx k)
          dsimp [a0] at hk
          rw [hε] at hk
          have h1: (p₁.1 k).val<N:=(p₁.1 k).isLt
          have h2: (p₂.1 k).val<N:=(p₂.1 k).isLt
          apply Fin.ext
          cases fB:p₂.2 k
          · simp only [fB,Bool.false_eq_true,↓reduceIte,add_zero] at hk
            rw [𝒴 h1,𝒴 h2] at hk;exact hk
          · simp only [fB,↓reduceIte] at hk
            by_cases g3: (p₁.1 k).val+1=N<;>by_cases g4: (p₂.1 k).val+1=N
            · omega
            · rw [g3,𝔤,𝒴 (by omega)] at hk;omega
            · rw [g4,𝔤,𝒴 (by omega)] at hk;omega
            · rw [𝒴 (by omega),𝒴 (by omega)] at hk;omega
        · exact hε
      · intro q hq
        obtain ⟨hx,_⟩:=𝔪.mp hq
        let b:Fin L→Fin N:=fun k=>
          ⟨((q.1 k).val+N-if q.2 k then 1 else 0)%N,𝔀 _ (by omega)⟩
        have fC:a0 b q.2=q.1:=by
          funext k
          apply Fin.ext
          dsimp [a0,b]
          have fG: (q.1 k).val<N:=(q.1 k).isLt
          cases q.2 k
          · simp [Nat.add_mod,𝒴 fG]
          · simp only [↓reduceIte]
            by_cases h0: (q.1 k).val=0
            · rw [h0];simp [𝒴 (show N-1<N by omega),𝒿 (by omega :1≤N)]
            · have : ((q.1 k).val+N-1)%N=(q.1 k).val-1:=by
                rw [show (q.1 k).val+N-1=((q.1 k).val-1)+N by omega,
                  Nat.add_mod_right,𝒴 (by omega)]
              rw [this,𝒿 (by omega :1≤ (q.1 k).val),𝒴 fG]
        refine ⟨(b,q.2),𝒜.mpr ⟨𝒥 _, ?_⟩,Prod.ext fC rfl⟩
        simpa [fC] using (𝒜.mp hx).2
    rw [fZ,ć,𝒳,𝓛,𝔩,𝒯,
      𝓴]
  have fO:∀b:Fin L→Fin N,
      (((𝒞:Finset (Fin L→Bool)).filter fun ε=>
          ∑k:Fin L,(a0 b ε k).val=t).card:ℝ)≤
        (2/𝒩 (L:ℝ))* (2:ℝ)^L:=by
    intro b
    let A:Finset (Fin L):=𝒞.filter fun k=> (b k).val+1<N
    let B:Finset (Fin L):=Aᶜ
    have gl:A.card+B.card=L:=by
      have h1:A.card+Aᶜ.card=𝖀 (Fin L):=by
        rw [𝓪];exact 𝓬 (𝔦 A)
      simpa [B] using h1
    have fU:∃ (I:Finset (Fin L)) (δ:ℤ),δ≠0∧ (L+1)/2≤I.card∧
        ∀k∈I,∀e:Bool,
          (((a0 b (fun j=>if j=k then e else false) k).val:ℤ))=
            (b k).val+if e then δ else 0:=by
      by_cases hA: (L+1)/2≤A.card
      · refine ⟨A,1,by omega,hA,fun k hk e=> ?_⟩
        have g6: (b k).val+1<N:=(𝒜.mp hk).2
        cases e<;>simp [a0,𝒴 (b k).isLt,𝒴 g6]
      · refine ⟨B,-((N:ℤ)-1),by omega,by omega,fun k hk e=> ?_⟩
        have gm:¬ ((b k).val+1<N):=by
          intro h;exact (𝓮.mp hk) (𝒜.mpr ⟨𝒥 k,h⟩)
        have g0: (b k).val+1=N:=by have :=(b k).isLt;omega
        cases e
        · simp [a0,𝒴 (b k).isLt]
        · simp only [a0,↓reduceIte,g0,𝔤,Nat.cast_zero]
          omega
    obtain ⟨I,δ,fR,gf,fM⟩:=fU
    set r:=I.card
    have fQ:1≤r:=by omega
    let eS:=(𝒞:Finset (Fin L→Bool)).filter fun ε=>
      ∑k:Fin L,(a0 b ε k).val=t
    have fS:eS.card≤2^ (L-r)*𝒬 r (r/2):=by
      let fw (ε:Fin L→Bool): (↥(Iᶜ:Finset (Fin L))→Bool):=fun k=>ε k.val
      have fJ: (Iᶜ:Finset (Fin L)).card=L-r:=by
        rw [𝓪,𝒯]
      calc eS.card
          =∑g: (↥(Iᶜ:Finset (Fin L))→Bool),(eS.filter fun ε=>fw ε=g).card:=by
              rw [←𝓹]
              · congr 1;ext ε;simp [fw]
              · intro g₁ _ g₂ _ fy
                exact 𝔜.mpr fun ε _ h1 h2=>fy (h1.symm.trans h2)
        _≤∑_g: (↥(Iᶜ:Finset (Fin L))→Bool),𝒬 r (r/2):=by
            refine 𝒵 fun g _=> ?_
            let Fg:=eS.filter fun ε=>fw ε=g
            by_cases fx:Fg.Nonempty
            · obtain ⟨cp,fE⟩:=fx
              let s:=(I.filter fun k=>cp k=true).card
              have fH:∀ε∈Fg,(I.filter fun k=>ε k=true).card=s:=by
                intro ε hε
                have gp: (∑k:Fin L,((a0 b ε k).val:ℤ))=(t:ℤ):=by
                  exact_mod_cast (𝒜.mp (𝒜.mp hε).1).2
                have gn: (∑k:Fin L,((a0 b cp k).val:ℤ))=(t:ℤ):=by
                  exact_mod_cast (𝒜.mp (𝒜.mp fE).1).2
                have gd:∑k∈Iᶜ,((a0 b ε k).val:ℤ)=∑k∈Iᶜ,((a0 b cp k).val:ℤ):=by
                  refine 𝒹 rfl fun k hk=> ?_
                  have he:ε k=cp k:=by
                    have h1:=congr_fun (𝒜.mp hε).2 ⟨k,hk⟩
                    have h2:=congr_fun (𝒜.mp fE).2 ⟨k,hk⟩
                    exact h1.trans h2.symm
                  simp [a0,he]
                have fT:∑k∈I,((a0 b ε k).val:ℤ)=∑k∈I,((a0 b cp k).val:ℤ):=by
                  have gb:=𝓒 I (fun k=> ((a0 b ε k).val:ℤ))
                  have ga:=𝓒 I (fun k=> ((a0 b cp k).val:ℤ))
                  linarith
                have fD:∀f:Fin L→Bool,
                    ∑k∈I,((a0 b f k).val:ℤ)=
                      (∑k∈I,((b k).val:ℤ))+ ((I.filter fun k=>f k=true).card:ℤ)*δ:=by
                  intro f
                  have fX:∀k∈I,((a0 b f k).val:ℤ)=
                      ((b k).val:ℤ)+if f k=true then δ else 0:=fun k hk=>by
                    simpa [a0] using fM k hk (f k)
                  rw [𝒹 rfl fX,𝖑,𝖊,
                    𝒽,𝖏,add_zero,nsmul_eq_mul]
                rw [fD ε,fD cp] at fT
                have hmul: (((I.filter fun k=>ε k=true).card:ℤ)- (s:ℤ))*δ=0:=by
                  linarith
                have g2: ((I.filter fun k=>ε k=true).card:ℤ)=(s:ℤ):=
                  sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right fR)
                exact_mod_cast g2
              have hinj:𝔉 (fun ε:Fin L→Bool=>I.filter fun k=>ε k=true) (Fg:Set _):=by
                intro ε₁ h₁ ε₂ h₂ heq
                funext k
                by_cases hk:k∈I
                · have gj: (ε₁ k=true)↔ (ε₂ k=true):=by
                    have h1:=Ą.mp heq k
                    simpa [hk] using h1
                  cases h1:ε₁ k<;>cases h2:ε₂ k<;>simp_all
                · have fF:k∈Iᶜ:=𝓮.mpr hk
                  exact (congr_fun (𝒜.mp h₁).2 ⟨k,fF⟩).trans
                    (congr_fun (𝒜.mp h₂).2 ⟨k,fF⟩).symm
              have fA:=𝓈
                (fun ε:Fin L→Bool=>I.filter fun k=>ε k=true)
                (fun ε hε=>𝔷.mpr (𝔘.mpr ⟨ă _ I,fH ε hε⟩))
                hinj
              rw [𝔒] at fA
              exact fA.trans (Nat.choose_le_middle s r)
            · rw [𝓘] at fx
              change Fg.card≤_
              rw [fx]
              simp
        _=2^ (L-r)*𝒬 r (r/2):=by
            rw [𝒽,𝒳,𝓛,𝔩,
              𝔂,fJ,smul_eq_mul]
    have fY: (eS.card:ℝ)≤ (2:ℝ)^ (L-r)* (𝒬 r (r/2):ℝ):=by
      exact_mod_cast fS
    have fW:r≤L:=by exact (𝔦 I).trans (by simp)
    have fL: (2:ℝ)^L=(2:ℝ)^ (L-r)* (2:ℝ)^r:=by
      rw [←pow_add,𝒿 fW]
    have g5:=ek r fQ
    have fK:1/𝒩 (r:ℝ)≤2/𝒩 (L:ℝ):=by
      rw [div_le_div_iff₀ (𝓫.mpr (by positivity)) (𝓫.mpr (by positivity))]
      have h1: (L:ℝ)≤4* (r:ℝ):=by exact_mod_cast (show L≤4*r by omega)
      calc 1*𝒩 (L:ℝ)=𝒩 (L:ℝ):=one_mul _
        _≤𝒩 (4* (r:ℝ)):=𝓙 h1
        _=2*𝒩 (r:ℝ):=by rw [𝕂 (by norm_num)];norm_num
    calc (eS.card:ℝ)
        ≤ (2:ℝ)^ (L-r)* (𝒬 r (r/2):ℝ):=fY
      _=((𝒬 r (r/2):ℝ)/ (2:ℝ)^r)* (2:ℝ)^L:=by
          rw [fL];field_simp
      _≤ (1/𝒩 (r:ℝ))* (2:ℝ)^L:=mul_le_mul_of_nonneg_right g5 (by positivity)
      _≤ (2/𝒩 (L:ℝ))* (2:ℝ)^L:=mul_le_mul_of_nonneg_right fK (by positivity)
  have fN: (bs.card:ℝ)=
      ∑b:Fin L→Fin N,
        (((𝒞:Finset (Fin L→Bool)).filter fun ε=>
            ∑k:Fin L,(a0 b ε k).val=t).card:ℝ):=by
    have g1:bs.card=∑b:Fin L→Fin N,
        ((𝒞:Finset (Fin L→Bool)).filter fun ε=>
            ∑k:Fin L,(a0 b ε k).val=t).card:=by
      have fI:∀b:Fin L→Fin N,
          (((𝒞:Finset (Fin L→Bool)).filter fun ε=>
              ∑k:Fin L,(a0 b ε k).val=t).image fun ε=> (b,ε)).card=
          ((𝒞:Finset (Fin L→Bool)).filter fun ε=>
              ∑k:Fin L,(a0 b ε k).val=t).card:=fun b=>
        Ĉ _ fun _ _ h=>congrArg Prod.snd h
      simp_rw [←fI]
      rw [←𝓹]
      · congr 1;ext ⟨b,ε⟩
        simp only [bs,𝒜,𝒥,true_and,𝓦,
          𝓃,Prod.mk.injEq]
        exact ⟨fun h=> ⟨b,ε,h,rfl,rfl⟩,fun ⟨_,_,h,rfl,rfl⟩=>h⟩
      · intro gh _ b₂ _ fy
        rw [Function.onFun,ą]
        intro p g7 g8
        obtain ⟨ε₁,_,rfl⟩:=𝓃.mp g7
        obtain ⟨ε₂,_,h2⟩:=𝓃.mp g8
        exact fy (congrArg Prod.fst h2).symm
    exact_mod_cast g1
  have gg: (bs.card:ℝ)≤ (2/𝒩 (L:ℝ))* (2:ℝ)^L* (N:ℝ)^L:=by
    rw [fN]
    calc ∑b:Fin L→Fin N,
            (((𝒞:Finset (Fin L→Bool)).filter fun ε=>
                ∑k:Fin L,(a0 b ε k).val=t).card:ℝ)
        ≤∑_b:Fin L→Fin N,(2/𝒩 (L:ℝ))* (2:ℝ)^L:=
          𝒵 fun b _=>fO b
      _=(N:ℝ)^L* ((2/𝒩 (L:ℝ))* (2:ℝ)^L):=by
          rw [𝒽,𝒳,𝓛,𝒯,𝒯,nsmul_eq_mul]
          push_cast;rfl
      _=(2/𝒩 (L:ℝ))* (2:ℝ)^L* (N:ℝ)^L:=by ring
  have g9: (2:ℝ)^L* (fv.card:ℝ)=(bs.card:ℝ):=by exact_mod_cast fP
  have gk: (0:ℝ)< (2:ℝ)^L:=by positivity
  nlinarith
private lemma e9 {M n m:ℕ} (hM:1≤M) (fw:1≤ m) (fX:m≤n)
    (ζ:ℂ) (fY:ζ^m=1):
    (((𝒞:Finset (Fin n→Fin (M+1))).filter fun a=>
      ((Green93.monicPoly fun j=> (a j:ℕ)).map (𝒢 ℂ)).eval ζ=0).card:ℝ)≤
      (2*𝒩 ((m:ℝ)/ (n:ℝ)))* ((M+1:ℝ)^n):=by
  let S:Finset (Fin n):=𝒞.filter fun j=>m∣j.val
  let T:Finset (Fin n):=Sᶜ
  set L:=(n+m-1)/m
  have fx:S.card=L:=cI n m fw
  have fK:T.card=n-L:=by rw [𝓪,𝒯,fx]
  have fM:1≤L:=by
    dsimp [L]
    exact Nat.div_pos (by omega) fw
  have fQ:L≤n:=by
    dsimp [L]
    have fU:n+m-1≤ m*n:=by
      have :1≤n:=le_trans fw fX
      have :n+m≤ m*n+1:=by nlinarith
      omega
    exact 𝔬 fU
  let bs:=(𝒞:Finset (Fin n→Fin (M+1))).filter fun a=>
    ((Green93.monicPoly fun j=> (a j:ℕ)).map (𝒢 ℂ)).eval ζ=0
  let cp (a:Fin n→Fin (M+1)): (↥T→Fin (M+1)):=fun j=>a j.val
  have fI: (bs.card:ℝ)=∑g: (↥T→Fin (M+1)),((bs.filter fun a=>cp a=g).card:ℝ):=by
    have fW:bs.card=∑g: (↥T→Fin (M+1)),(bs.filter fun a=>cp a=g).card:=by
      rw [←𝓹]
      · congr 1;ext a;simp [cp]
      · intro g₁ _ g₂ _ fv
        exact 𝔜.mpr fun a _ h1 h2=>fv (h1.symm.trans h2)
    exact_mod_cast fW
  have fN:∀g: (↥T→Fin (M+1)),
      ((bs.filter fun a=>cp a=g).card:ℝ)≤ (2/𝒩 (L:ℝ))* ((M+1:ℝ)^L):=by
    intro g
    let Fg:=bs.filter fun a=>cp a=g
    by_cases fv:Fg.Nonempty
    · obtain ⟨a0,fC⟩:=fv
      let t:=∑j∈S,(a0 j:ℕ)
      have fG:∀a∈Fg,∑j∈S,(a j:ℕ)=t:=by
        intro a ha
        have h1:=(𝒜.mp (𝒜.mp ha).1).2
        have h0:=(𝒜.mp (𝒜.mp fC).1).2
        rw [bY] at h1 h0
        have fR:∑j∈T,(a j:ℂ)*ζ^j.val=∑j∈T,(a0 j:ℂ)*ζ^j.val:=by
          refine 𝒹 rfl fun j hj=> ?_
          have he:a j=a0 j:=
            (congr_fun (𝒜.mp ha).2 ⟨j,hj⟩).trans
              (congr_fun (𝒜.mp fC).2 ⟨j,hj⟩).symm
          rw [he]
        have fy:∑j∈S,(a j:ℂ)*ζ^j.val=∑j∈S,(a0 j:ℂ)*ζ^j.val:=by
          have fF:=𝓒 S (fun j:Fin n=> (a j:ℂ)*ζ^j.val)
          have fE:=𝓒 S (fun j:Fin n=> (a0 j:ℂ)*ζ^j.val)
          change ∑j∈S,(a j:ℂ)*ζ^j.val+∑j∈T,(a j:ℂ)*ζ^j.val=_ at fF
          change ∑j∈S,(a0 j:ℂ)*ζ^j.val+∑j∈T,(a0 j:ℂ)*ζ^j.val=_ at fE
          linear_combination h1-h0+fF-fE-fR
        have fA:∀j∈S,ζ^j.val=1:=fun j hj=>by
          obtain ⟨q,hq⟩:=(𝒜.mp hj).2
          rw [hq,pow_mul,fY,one_pow]
        have fT:∑j∈S,(a j:ℂ)*ζ^j.val=((∑j∈S,(a j:ℕ):ℕ):ℂ):=by
          push_cast
          exact 𝒹 rfl fun j hj=>by rw [fA j hj,mul_one]
        have fS:∑j∈S,(a0 j:ℂ)*ζ^j.val=(t:ℂ):=by
          dsimp [t];push_cast
          exact 𝒹 rfl fun j hj=>by rw [fA j hj,mul_one]
        rw [fT,fS] at fy
        exact Nat.cast_injective fy
      let eS:Fin L≃↥S:=(𝕿 (by rw [𝔂,fx])).symm
      have hinj:𝔉 (fun (a:Fin n→Fin (M+1)) (k:Fin L)=>a (eS k).val) (Fg:Set _):=by
        intro a₁ h₁ a₂ h₂ heq
        funext j
        by_cases hj:j∈S
        · have hk:=congr_fun heq (eS.symm ⟨j,hj⟩)
          simpa using hk
        · have fD:j∈T:=𝓮.mpr hj
          exact (congr_fun (𝒜.mp h₁).2 ⟨j,fD⟩).trans
            (congr_fun (𝒜.mp h₂).2 ⟨j,fD⟩).symm
      have fJ:Fg.card≤
          ((𝒞:Finset (Fin L→Fin (M+1))).filter fun x=>∑k:Fin L,(x k).val=t).card:=by
        refine 𝓈 (fun a k=>a (eS k).val) ?_ hinj
        intro a ha
        refine 𝒜.mpr ⟨𝒥 _, ?_⟩
        have fO:∑k:Fin L,(a (eS k).val).val=∑j∈S,(a j).val:=by
          rw [←𝖐 S (fun j=> (a j).val)]
          exact 𝕾 eS (fun k=> (a (eS k).val).val) (fun j=> (a j.val).val) fun _=>rfl
        rw [fO]
        exact fG a ha
      have fL: (Fg.card:ℝ)≤
          (((𝒞:Finset (Fin L→Fin (M+1))).filter fun x=>∑k:Fin L,(x k).val=t).card:ℝ):=by
        exact_mod_cast fJ
      exact fL.trans (by simpa using eM fM (by omega :2≤M+1) t)
    · rw [𝓘] at fv
      simp [Fg,fv]
      positivity
  have fH:2/𝒩 (L:ℝ)≤2*𝒩 ((m:ℝ)/ (n:ℝ)):=by
    have fZ:0<n:=by omega
    have fP: (n:ℝ)/ (m:ℝ)≤ (L:ℝ):=by
      rw [div_le_iff₀ (by positivity)]
      have :n≤L*m:=by
        have hdiv:=𝔎 (n+m-1) m
        have g0:=𝔀 (n+m-1) fw
        have hmul:m* ((n+m-1)/m)=L*m:=𝓴 _ _
        omega
      exact_mod_cast this
    have fB:𝒩 ((n:ℝ)/ (m:ℝ))≤𝒩 (L:ℝ):=𝓙 fP
    rw [𝕃 (by positivity)] at fB⊢
    rw [div_le_iff₀ (𝓫.mpr (by positivity))]
    calc (2:ℝ)=2* (𝒩 (m:ℝ)/𝒩 (n:ℝ))* (𝒩 (n:ℝ)/𝒩 (m:ℝ)):=by
          have g1:𝒩 (m:ℝ)≠0:=(𝓫.mpr (by positivity)).ne'
          have g2:𝒩 (n:ℝ)≠0:=(𝓫.mpr (by positivity)).ne'
          field_simp
      _≤2* (𝒩 (m:ℝ)/𝒩 (n:ℝ))*𝒩 (L:ℝ):=
          mul_le_mul_of_nonneg_left fB (by positivity)
  rw [fI]
  calc ∑g: (↥T→Fin (M+1)),((bs.filter fun a=>cp a=g).card:ℝ)
      ≤∑_g: (↥T→Fin (M+1)),(2/𝒩 (L:ℝ))* ((M+1:ℝ)^L):=
        𝒵 fun g _=>fN g
    _=((M+1:ℝ)^ (n-L))* ((2/𝒩 (L:ℝ))* ((M+1:ℝ)^L)):=by
        rw [𝒽,𝒳,𝓛,𝔂,𝒯,
          fK,nsmul_eq_mul]
        push_cast;rfl
    _=(2/𝒩 (L:ℝ))* ((M+1:ℝ)^n):=by
        have hpow: (M+1:ℝ)^ (n-L)* (M+1:ℝ)^L=(M+1:ℝ)^n:=by
          rw [←pow_add,𝒿 fQ]
        rw [←hpow];ring
    _≤ (2*𝒩 ((m:ℝ)/ (n:ℝ)))* ((M+1:ℝ)^n):=
        mul_le_mul_of_nonneg_right fH (by positivity)
private lemma eu {M n:ℕ} (hM:1≤M) (hn:10^12≤n):
    let D:=𝔸 ((n:ℝ)^ (1/10:ℝ))
    let cyc:=(𝒞:Finset (Fin n→Fin (M+1))).filter fun a=>
      ∃G:ℤ[X],G.Monic∧G∣Green93.monicPoly (fun j=> (a j:ℕ))∧
        1≤G.natDegree∧G.natDegree≤D∧
        ∃z:ℂ,(G.map (𝒢 ℂ)).eval z=0∧∃m:ℕ,1≤ m∧z^m=1
    (cyc.card:ℝ)≤ (6* (n:ℝ)^ (-1/5:ℝ))* ((M+1:ℝ)^n):=by
  intro D cyc
  have fA: (D:ℝ)≤ (n:ℝ)^ (1/10:ℝ):=𝕓 (by positivity)
  have fI:2*D^2≤n:=by
    have h1: (2* (D:ℝ)^2)≤2* (n:ℝ)^ (1/5:ℝ):=by
      have : (D:ℝ)^2≤ (n:ℝ)^ (1/5:ℝ):=by
        calc (D:ℝ)^2≤ ((n:ℝ)^ (1/10:ℝ))^2:=pow_le_pow_left₀ (by positivity) fA 2
          _=(n:ℝ)^ (1/5:ℝ):=by rw [←𝒰,←𝒶 (by positivity)];norm_num
      linarith
    have h2:2* (n:ℝ)^ (1/5:ℝ)≤ (n:ℝ):=by
      have g6: (n:ℝ)^ (1/5:ℝ)*2≤ (n:ℝ)^ (1/5:ℝ)* (n:ℝ)^ (4/5:ℝ):=by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have : (2:ℝ)≤ (n:ℝ)^ (4/5:ℝ):=by
          have fY: (2:ℝ)^ (5:ℕ)≤ (n:ℝ)^ (4:ℕ):=by
            have h1: (2:ℕ)^5≤ (10^12:ℕ)^4:=by norm_num
            have h2: (10^12:ℕ)^4≤n^4:=𝓓 hn 4
            exact_mod_cast h1.trans h2
          calc (2:ℝ)=((2:ℝ)^ (5:ℕ))^ (1/5:ℝ):=by
                rw [←𝒰,←𝒶 (by norm_num)];norm_num
            _≤ ((n:ℝ)^ (4:ℕ))^ (1/5:ℝ):=𝓋 (by positivity) fY (by norm_num)
            _=(n:ℝ)^ (4/5:ℝ):=by rw [←𝒰,←𝒶 (by positivity)];norm_num
        exact this
      have g5: (n:ℝ)^ (1/5:ℝ)* (n:ℝ)^ (4/5:ℝ)=(n:ℝ):=by
        rw [←𝓔 (by positivity)];norm_num
      linarith
    exact_mod_cast h1.trans h2
  let ζ:ℕ→ℂ:=fun m=>𝖂 (2*Real.pi*Complex.I/ (m:ℂ))
  have g2:cyc⊆ (𝓜 1 (2*D^2)).biUnion fun m=>
      (𝒞:Finset (Fin n→Fin (M+1))).filter fun a=>
        ((Green93.monicPoly fun j=> (a j:ℕ)).map (𝒢 ℂ)).eval (ζ m)=0:=by
    intro a ha
    obtain ⟨_,G,fx,fQ,_,fU,z,fO,m,bs,fv⟩:=𝒜.mp ha
    let m0:=Nat.find (⟨m,bs,fv⟩:∃k:ℕ,1≤k∧z^k=1)
    have a0:1≤ m0∧z^m0=1:=Nat.find_spec (⟨m,bs,fv⟩:∃k:ℕ,1≤k∧z^k=1)
    have fF:IsPrimitiveRoot z m0:=by
      refine IsPrimitiveRoot.iff_def z m0 |>.mpr ⟨a0.2,fun l hl=> ?_⟩
      by_contra fW
      have fG:1≤l%m0:=by
        have :=Nat.dvd_iff_mod_eq_zero.not.mp fW;omega
      have fL:l%m0< m0:=𝔀 l a0.1
      have fT:z^ (l%m0)=1:=by
        have hdiv:=𝔎 l m0
        have h1:z^l=(z^m0)^ (l/m0)*z^ (l%m0):=by
          rw [←pow_mul,←pow_add,hdiv]
        rw [hl,a0.2,one_pow,one_mul] at h1
        exact h1.symm
      exact Nat.find_min (⟨m,bs,fv⟩:∃k:ℕ,1≤k∧z^k=1) fL ⟨fG,fT⟩
    have fE:Irreducible (Polynomial.cyclotomic m0 ℚ):=
      𝔰 a0.1
    have fC:𝓨 z (Polynomial.cyclotomic m0 ℚ)=0:=by
      have h1: (Polynomial.cyclotomic m0 ℂ).IsRoot z:=fF.isRoot_cyclotomic a0.1
      have eS: (Polynomial.cyclotomic m0 ℚ).map (algebraMap ℚ ℂ)=Polynomial.cyclotomic m0 ℂ:=
        𝔃 m0 (algebraMap ℚ ℂ)
      rw [𝓚,←𝓎,eS]
      exact h1
    have fK:minpoly ℚ z=Polynomial.cyclotomic m0 ℚ:=by
      have fS: (Polynomial.cyclotomic m0 ℚ).Monic:=𝔯 m0 ℚ
      exact (minpoly.eq_of_irreducible_of_monic fE fC fS).symm
    have fB:𝓨 z (G.map (𝒢 ℚ))=0:=by
      rw [𝓚,←𝓎,𝔙]
      have hcomp: (algebraMap ℚ ℂ).comp (𝒢 ℚ)=𝒢 ℂ:=by
        ext;simp
      rw [hcomp];exact fO
    have fw:Polynomial.cyclotomic m0 ℚ∣G.map (𝒢 ℚ):=by
      rw [←fK];exact minpoly.dvd ℚ z fB
    have fN:m0.totient≤D:=by
      have fJ:G.map (𝒢 ℚ)≠0:=(fx.map _).ne_zero
      have h1:=𝕦 fw fJ
      rw [𝕧,fx.natDegree_map] at h1
      exact h1.trans fU
    have fR:m0≤2*D^2:=
      (du m0 a0.1).trans (𝔲 2 (𝓓 fN 2))
    have fH:IsPrimitiveRoot (ζ m0) m0:=𝔈 m0 (by omega)
    have fP:𝓨 (ζ m0) (Polynomial.cyclotomic m0 ℚ)=0:=by
      have h1: (Polynomial.cyclotomic m0 ℂ).IsRoot (ζ m0):=fH.isRoot_cyclotomic a0.1
      have eS: (Polynomial.cyclotomic m0 ℚ).map (algebraMap ℚ ℂ)=Polynomial.cyclotomic m0 ℂ:=
        𝔃 m0 (algebraMap ℚ ℂ)
      rw [𝓚,←𝓎,eS]
      exact h1
    have fX: (G.map (𝒢 ℂ)).eval (ζ m0)=0:=by
      obtain ⟨Q,hQ⟩:=fw
      have h1:=congrArg (𝓨 (ζ m0)) hQ
      rw [map_mul,fP,zero_mul] at h1
      rw [𝓚,←𝓎,𝔙] at h1
      have hcomp: (algebraMap ℚ ℂ).comp (𝒢 ℚ)=𝒢 ℂ:=by
        ext;simp
      rwa [hcomp] at h1
    obtain ⟨Q,hQ⟩:=fQ
    rw [𝓦]
    refine ⟨m0,𝓍.mpr ⟨a0.1,fR⟩,𝒜.mpr ⟨𝒥 a, ?_⟩⟩
    rw [hQ,𝓶,𝓳,fX,zero_mul]
  let I:Finset ℕ:=𝓜 1 (2*D^2)
  have fy: (cyc.card:ℝ)≤
      ∑m∈I,(2*𝒩 ((m:ℝ)/ (n:ℝ)))* ((M+1:ℝ)^n):=by
    calc (cyc.card:ℝ)
        ≤ (I.biUnion fun m=>
            (𝒞:Finset (Fin n→Fin (M+1))).filter fun a=>
              ((Green93.monicPoly fun j=> (a j:ℕ)).map (𝒢 ℂ)).eval (ζ m)=0).card:=by
            exact_mod_cast 𝓣 g2
      _≤∑m∈I,
            (((𝒞:Finset (Fin n→Fin (M+1))).filter fun a=>
              ((Green93.monicPoly fun j=> (a j:ℕ)).map (𝒢 ℂ)).eval (ζ m)=0).card:ℝ):=by
            have g0:=𝓱 (s:=I)
              (t:=fun m=> (𝒞:Finset (Fin n→Fin (M+1))).filter fun a=>
                ((Green93.monicPoly fun j=> (a j:ℕ)).map (𝒢 ℂ)).eval (ζ m)=0)
            have hR: ((I.biUnion fun m=>
                (𝒞:Finset (Fin n→Fin (M+1))).filter fun a=>
                  ((Green93.monicPoly fun j=> (a j:ℕ)).map (𝒢 ℂ)).eval (ζ m)=0).card:ℝ)≤
                ((∑m∈I,
                  ((𝒞:Finset (Fin n→Fin (M+1))).filter fun a=>
                    ((Green93.monicPoly fun j=> (a j:ℕ)).map (𝒢 ℂ)).eval (ζ m)=0).card:ℕ):ℝ):=by
              exact_mod_cast g0
            simpa using hR
      _≤∑m∈I,(2*𝒩 ((m:ℝ)/ (n:ℝ)))* ((M+1:ℝ)^n):=by
            refine 𝒵 fun m hm=> ?_
            have bs:1≤ m:=(𝓍.mp hm).1
            have g4:m≤n:=(𝓍.mp hm).2.trans fI
            have g3: (ζ m)^m=1:=(𝔈 m (by omega)).pow_eq_one
            exact e9 (by omega) bs g4 (ζ m) g3
  have fM:∑m∈I,(2*𝒩 ((m:ℝ)/ (n:ℝ)))≤
      6* (n:ℝ)^ (-1/5:ℝ):=by
    calc ∑m∈I,(2*𝒩 ((m:ℝ)/ (n:ℝ)))
        ≤∑_m∈I,(2*𝒩 ((2* (D:ℝ)^2)/ (n:ℝ))):=by
          refine 𝒵 fun m hm=> ?_
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply 𝓙
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact_mod_cast (𝓍.mp hm).2
      _=(2* (D:ℝ)^2)* (2*𝒩 ((2* (D:ℝ)^2)/ (n:ℝ))):=by
          dsimp [I]
          rw [𝒽,Nat.card_Icc,𝔳,nsmul_eq_mul];push_cast;rfl
      _≤ (2* (n:ℝ)^ (1/5:ℝ))* (2*𝒩 ((2* (n:ℝ)^ (1/5:ℝ))/ (n:ℝ))):=by
          have g7: (D:ℝ)^2≤ (n:ℝ)^ (1/5:ℝ):=by
            calc (D:ℝ)^2≤ ((n:ℝ)^ (1/10:ℝ))^2:=pow_le_pow_left₀ (by positivity) fA 2
              _=(n:ℝ)^ (1/5:ℝ):=by rw [←𝒰,←𝒶 (by positivity)];norm_num
          apply mul_le_mul (by linarith) _ (by positivity) (by positivity)
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply 𝓙
          exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      _=(4*𝒩 2)* (n:ℝ)^ (-1/5:ℝ):=by
          have cp: (0:ℝ)< (n:ℝ):=by positivity
          have g1: (2* (n:ℝ)^ (1/5:ℝ))/ (n:ℝ)=2* (n:ℝ)^ (-4/5:ℝ):=by
            rw [mul_div_assoc,←Đ cp.ne'];norm_num
          rw [g1,𝕂 (by norm_num),ď ((n:ℝ)^ (-4/5:ℝ)),
            ←𝒶 cp.le]
          have fD: (n:ℝ)^ (1/5:ℝ)* (n:ℝ)^ ((-4/5:ℝ)* (1/2:ℝ))=
              (n:ℝ)^ (-1/5:ℝ):=by
            rw [←𝓔 cp];norm_num
          calc (2* (n:ℝ)^ (1/5:ℝ))* (2* (𝒩 2* (n:ℝ)^ ((-4/5:ℝ)* (1/2:ℝ))))
              =(4*𝒩 2)* ((n:ℝ)^ (1/5:ℝ)* (n:ℝ)^ ((-4/5:ℝ)* (1/2:ℝ))):=by ring
            _=(4*𝒩 2)* (n:ℝ)^ (-1/5:ℝ):=by rw [fD]
      _≤6* (n:ℝ)^ (-1/5:ℝ):=by
          have fZ:4*𝒩 2≤6:=by
            have :𝒩 2≤3/2:=by
              rw [Ď (by norm_num)];norm_num
            linarith
          exact mul_le_mul_of_nonneg_right fZ (by positivity)
  rw [←𝖇] at fy
  exact fy.trans (mul_le_mul_of_nonneg_right fM (by positivity))
private lemma eW {M n:ℕ} (hn:1≤n):
    ((𝒞:Finset (Fin n→Fin (M+1))).filter fun a=>
      (Green93.monicPoly fun j=> (a j:ℕ)).coeff 0≠0).card=
      M* (M+1)^ (n-1):=by
  let i0:Fin n:=⟨0,hn⟩
  have eS:∀a:Fin n→Fin (M+1),
      (Green93.monicPoly fun j=> (a j:ℕ)).coeff 0≠0↔ (a i0).val≠0:=fun a=>by
    have hc:=OMA.aU.c2 (fun j=> (a j:ℕ)) i0
    change (Green93.monicPoly fun j=> (a j:ℕ)).coeff 0=((a i0).val:ℤ) at hc
    rw [hc]
    exact 𝕀
  have bs: ((𝒞:Finset (Fin n→Fin (M+1))).filter fun a=>
      (Green93.monicPoly fun j=> (a j:ℕ)).coeff 0≠0)=
      𝒞.filter fun a:Fin n→Fin (M+1)=> (a i0).val≠0:=by
    ext a;simp [eS]
  rw [bs]
  have fv: (𝒞.filter fun a:Fin n→Fin (M+1)=> (a i0).val≠0)=
      𝔁 fun j:Fin n=>
        if j=i0 then (𝒞:Finset (Fin (M+1))).filter (fun x=>x.val≠0)
        else 𝒞:=by
    ext a
    simp only [𝒜,𝒥,true_and,𝔞]
    constructor
    · intro h j;split_ifs with hj
      · subst hj;exact 𝒜.mpr ⟨𝒥 _,h⟩
      · exact 𝒥 _
    · intro h
      have :=h i0
      simp only [↓reduceIte,𝒜,𝒥,true_and] at this
      exact this
  rw [fv,𝔚]
  rw [←𝖚 𝒞 _ (𝒥 i0)]
  simp only [↓reduceIte]
  have a0: ((𝒞:Finset (Fin (M+1))).filter fun x:Fin (M+1)=>x.val≠0).card=M:=by
    have hcomp: ((𝒞:Finset (Fin (M+1))).filter fun x:Fin (M+1)=>x.val≠0)=
        𝒞.erase (0:Fin (M+1)):=by
      ext x
      simp only [𝒜,𝒥,true_and,𝖞,and_true]
      exact ⟨fun h heq=>h (congrArg Fin.val heq),fun h hv=>h (Fin.ext hv)⟩
    rw [hcomp,𝔓 (𝒥 _),𝒳,𝒯]
    omega
  rw [a0]
  congr 1
  have cp:∏j∈𝒞.erase i0,
      (if j=i0 then (𝒞:Finset (Fin (M+1))).filter (fun x=>x.val≠0) else 𝒞).card=
      ∏_j∈𝒞.erase i0,(M+1):=by
    refine 𝖗 rfl fun j hj=> ?_
    rw [if_neg (𝔛 hj),𝒳,𝒯]
  rw [cp,𝓾,𝔓 (𝒥 _),𝒳,𝒯]
end OMA.b2
open Polynomial in
theorem eI:OMA.b3.H1:=by
  classical
  refine ⟨(1:ℝ)/20,by norm_num,10^12, ?_⟩
  intro M n hM hn fJ _
  dsimp only
  set eligible:=(𝒞:Finset (Fin n→Fin (M+1))).filter fun a=>
    (Green93.monicPoly fun j=> (a j:ℕ)).coeff 0≠0
  set fv:=eligible.filter fun a=>
    ∃g:ℤ[X],g∣Green93.monicPoly (fun j=> (a j:ℕ))∧
      0<g.natDegree∧ (g.natDegree:ℝ)≤ (n:ℝ)^ (1/10:ℝ)
  set D:=𝔸 ((n:ℝ)^ (1/10:ℝ))
  set a0:=(𝒞:Finset (Fin n→Fin (M+1))).filter fun a=>
    ∃G:ℤ[X],G.Monic∧G∣Green93.monicPoly (fun j=> (a j:ℕ))∧
      1≤G.natDegree∧G.natDegree≤D∧
      ∃z:ℂ,(G.map (𝒢 ℂ)).eval z=0∧
        (2:ℝ)^ ((1:ℝ)/ (8* (G.natDegree:ℝ)^2))< ‖z‖
  set cyc:=(𝒞:Finset (Fin n→Fin (M+1))).filter fun a=>
    ∃G:ℤ[X],G.Monic∧G∣Green93.monicPoly (fun j=> (a j:ℕ))∧
      1≤G.natDegree∧G.natDegree≤D∧
      ∃z:ℂ,(G.map (𝒢 ℂ)).eval z=0∧∃m:ℕ,1≤ m∧z^m=1
  have fK:fv⊆a0∪cyc:=by
    intro a ha
    obtain ⟨fG,g,fE,fP,fQ⟩:=𝒜.mp ha
    have fA: (Green93.monicPoly fun j=> (a j:ℕ)).Monic:=
      (OMA.aU.bo _).monic
    obtain ⟨G,bs,cp,fD⟩:=
      OMA.b2.di fA fE
    have eS:1≤G.natDegree:=by omega
    have fx:G.natDegree≤D:=𝕒 (by rwa [fD])
    have fF:G.coeff 0≠0:=by
      obtain ⟨Q,hQ⟩:=cp
      have fN: (Green93.monicPoly fun j=> (a j:ℕ)).coeff 0≠0:=(𝒜.mp fG).2
      intro h0
      apply fN
      rw [hQ,𝕨,h0,zero_mul]
    rcases OMA.b2.eH bs eS fF with
      ⟨z,hz_root,hz_norm⟩ | ⟨z,hz_root,m,hm1,hzm⟩
    · exact 𝖜 _ (𝒜.mpr ⟨𝒥 a,G,bs,cp,eS,fx,z,hz_root,hz_norm⟩)
    · exact 𝖛 _ (𝒜.mpr ⟨𝒥 a,G,bs,cp,eS,fx,z,hz_root,m,hm1,hzm⟩)
  have fB: (fv.card:ℝ)≤ (a0.card:ℝ)+ (cyc.card:ℝ):=by
    exact_mod_cast (𝓣 fK).trans (Ć a0 cyc)
  have fW:=OMA.b2.e8 hM hn fJ
  have fU:=OMA.b2.eu hM hn
  have fH: (M+1:ℝ)^n≤2* (eligible.card:ℝ):=by
    have fM: (eligible.card:ℝ)=(M:ℝ)* (M+1:ℝ)^ (n-1):=by
      exact_mod_cast OMA.b2.eW (M:=M) (by omega :1≤n)
    rw [fM]
    have hpow: (M+1:ℝ)^n=(M+1:ℝ)* (M+1:ℝ)^ (n-1):=by
      rw [←pow_succ',𝒿 (by omega :1≤n)]
    rw [hpow]
    have fT: (1:ℝ)≤ (M:ℝ):=by exact_mod_cast hM
    have fS: (M+1:ℝ)≤2* (M:ℝ):=by linarith
    nlinarith [show (0:ℝ)≤ (M+1:ℝ)^ (n-1) by positivity]
  have fw: (0:ℝ)< (n:ℝ):=by positivity
  have fO:1/ (n:ℝ)≤ (n:ℝ)^ (-1/5:ℝ):=by
    rw [one_div,←đ]
    exact 𝒸 (by exact_mod_cast (show 1≤n by omega)) (by norm_num)
  have fy: (1/ (n:ℝ)+6* (n:ℝ)^ (-1/5:ℝ))*2≤
      (n:ℝ)^ (-(1/20:ℝ))/2:=by
    have fL: (28:ℝ)≤ (n:ℝ)^ (3/20:ℝ):=by
      have fC: (28:ℝ)^ (20:ℕ)≤ (n:ℝ)^ (3:ℕ):=by
        have h1: (28:ℕ)^20≤ (10^12:ℕ)^3:=by norm_num
        have h2: (10^12:ℕ)^3≤n^3:=𝓓 hn 3
        exact_mod_cast h1.trans h2
      calc (28:ℝ)=((28:ℝ)^ (20:ℕ))^ (1/20:ℝ):=by
            rw [←𝒰,←𝒶 (by norm_num)];norm_num
        _≤ ((n:ℝ)^ (3:ℕ))^ (1/20:ℝ):=𝓋 (by positivity) fC (by norm_num)
        _=(n:ℝ)^ (3/20:ℝ):=by rw [←𝒰,←𝒶 fw.le];norm_num
    have fI: (n:ℝ)^ (-1/5:ℝ)* (n:ℝ)^ (3/20:ℝ)=(n:ℝ)^ (-(1/20:ℝ)):=by
      rw [←𝓔 fw];norm_num
    have fR:28* (n:ℝ)^ (-1/5:ℝ)≤ (n:ℝ)^ (-(1/20:ℝ)):=by
      rw [←fI,mul_comm]
      exact mul_le_mul_of_nonneg_left fL (by positivity)
    linarith [show (0:ℝ)≤ (n:ℝ)^ (-1/5:ℝ) by positivity]
  calc (fv.card:ℝ)
      ≤ (a0.card:ℝ)+ (cyc.card:ℝ):=fB
    _≤ (1/ (n:ℝ)+6* (n:ℝ)^ (-1/5:ℝ))* (M+1:ℝ)^n:=by linarith
    _≤ (1/ (n:ℝ)+6* (n:ℝ)^ (-1/5:ℝ))* (2* (eligible.card:ℝ)):=
        mul_le_mul_of_nonneg_left fH (by positivity)
    _=((1/ (n:ℝ)+6* (n:ℝ)^ (-1/5:ℝ))*2)* (eligible.card:ℝ):=by ring
    _≤ ((n:ℝ)^ (-(1/20:ℝ))/2)* (eligible.card:ℝ):=
        mul_le_mul_of_nonneg_right fy (by positivity)
end
section
open Complex renaming norm_natCast→𝔖,ofReal_natCast→𝔸,I→𝕏,normSq_apply→𝕲,sq_norm→𝖊,normSq→𝖔,ofReal_ne_zero→ą,exp→Ď,exp_nat_mul→ė,ofReal_sum→Ğ,ofReal_div→ğ,ofReal_add→Ġ,norm_real→ġ,exp_sum→ĩ
open Filter renaming eventually_ge_atTop→𝓥,atTop→𝓺,Tendsto→𝕵
open Finset renaming mem_filter→𝒜,sum_congr→𝒠,mem_univ→𝒡,univ→𝒤,sum_le_sum→𝒥,range→𝒦,mem_powerset→𝒧,mul_sum→𝒪,sum_le_sum_of_subset_of_nonneg→𝒭,prod_congr→𝒰,mem_product→𝒱,mem_image→𝒳,Icc→𝒵,sum_eq_single→𝒶,mem_range→𝒸,sum_const→𝒼,sum_nonneg→𝒿,mem_Icc→𝓂,prod_le_prod→𝓃,prod_nonneg→𝓄,card_univ→𝓅,sum_add_distrib→𝓇,mem_insert→𝓎,Ico→𝓏,prod_const→𝓑,disjoint_left→𝓖,mem_erase→𝓗,mem_Ico→𝓙,mem_powersetCard→𝓛,mem_sigma→𝓜,mem_biUnion→𝓠,card_erase_of_mem→𝓡,card_le_card→𝓣,filter_subset→𝓦,sum_eq_zero→𝓧,prod_insert→𝓨,dvd_prod_of_mem→𝓩,mem_sdiff→𝓭,prod_mul_distrib→𝓰,sum_bij→𝓱,mem_singleton→𝓲,sum_comm→𝓳,card_image_of_injective→𝓵,sum_biUnion→𝓽,sum_image→𝓾,prod_ne_zero_iff→𝓿,prod_inv_distrib→𝔀,sum_insert→𝔁,sum_product'→𝔄,prod_filter_mul_prod_filter_not→𝔇,prod_div_distrib→𝔎,prod_cons→𝔒,sum_div→𝔔,prod_eq_multiset_prod→𝔞,prod_const_one→𝔟,sum_filter→𝔢,prod_univ_sum→𝔥,prod_coe_sort→𝔦,filter_eq_empty_iff→𝔧,notMem_empty→𝔫,prod_bij→𝔭,mem_image_of_mem→𝔱,sum_fiberwise_of_maps_to→𝔺,cons_induction→𝔿,Ioc→𝕀,mem_pi→𝕁,prod_pos→𝕉,card_le_card_of_injOn→𝕌,card_insert_of_notMem→𝕍,sum_mul→𝕓,prod_eq_one→𝕕,prod_pow_eq_pow_sum→𝕗,card_range→𝕞,mem_insert_of_mem→𝕠,sum_sigma→𝕣,sum_boole→𝕤,mem_union→𝕥,mem_insert_self→𝕩,prod_ite→𝕪,card_bij→𝕫,sum_range_succ→𝕭,mul_prod_erase→𝕮,disjoint_sdiff→𝕯,add_sum_erase→𝕶,card_filter_add_card_filter_not→𝕷,prod_eq_zero→𝕺,induction_on→𝕻,subset_univ→𝕽,prod_le_one→𝕾,prod_attach→𝕿,subset_iff→𝖁,sum_empty→𝖆,prod_sum→𝖌,card_pos→𝖍,sum_range_add_sum_Ico→𝖑,nonempty_iff_ne_empty→𝖒,mem_coe→𝖖,prod_dvd_of_coprime→𝖚,subset_union_left→ā,filter_singleton→Ą,mem_cons_of_mem→Ċ,sum_const_zero→ď,sum_range_one→Ĕ,card_union_le→ĕ,card_powerset→Ė,insert_erase→Ĝ,erase_subset→ĝ,sup_lt_iff→Ĥ,sum_sigma'→ĥ,prod_sdiff→Ħ,prod_pow→ī,mem_Ioc→Ĳ,dvd_sum→ĳ,le_sup→ķ
open Finset.HasAntidiagonal renaming mem_antidiagonal→𝕇
open Finset.Subset renaming rfl→𝕱,trans→Ń
open Fintype renaming piFinset→𝒢,mem_piFinset→𝒣,card_fin→𝓈,card_piFinset→𝓸,card_pi→Ĩ
open Function renaming update→𝓫,Injective→𝔓
open Int renaming castRingHom→𝒬,ofNat_dvd→𝕈,cast_natCast→Ķ
open Multiset renaming count_replicate→𝒴,mem_toFinset→𝒹,replicate→𝒽,mem_filter→𝓔,count_sum'→𝓶,le_iff_count→𝓷,prod_sum→𝔈,eq_of_mem_replicate→𝔊,count_filter_of_pos→𝔋,count_eq_zero→𝔏,mem_of_mem_filter→𝔣,mem_sum→𝔤,prod_add→𝔴,count_ne_zero→𝔵,mem_add→𝔹,prod_dvd_prod_of_le→𝕃,filter_add→𝕆,count→𝕐,prod_zero→𝕑,toFinset_card_le→𝕖,map_id'→𝕟,filter_eq_nil→𝕦,toFinset_add→𝕨,count_replicate_self→𝖄,filter_eq_self→𝖞,count_add→ē
open Nat renaming cast_nonneg→𝒨,cast_pos→𝒾,one_le_iff_ne_zero→𝓁,ceil_lt_add_one→𝓮,lt_succ_iff→𝓴,le_ceil→𝔘,mul_le_mul_right→𝔙,lt_floor_add_one→𝔚,cast_zero→𝔛,floor_le→𝔬,mul_le_mul_left→𝔮,div_le_self→𝔲,pos_of_ne_zero→𝔷,cast_mul→𝔾,mod_eq_of_lt→𝕄,cast_ne_zero→𝕅,div_le_div_right→𝕎,div_mul_le_self→𝕔,cast_sub→𝕘,cast_pow→𝕙,cast_ofNat→𝕝,zero_le→𝕢,cast_prod→𝕧,cast_add→𝕰,mod_add_div→𝕳,div_add_mod→𝕴,pow_log_le_self→𝖀,div_mul_cancel→𝖂,add_sub_cancel→𝖃,le_floor→𝖉,div_eq_of_lt→𝖓,Coprime→𝖕,mul_add_div→𝖛,mod_lt→Ă,floor_mono→ă,le_of_dvd→Č,ceil_mono→č,succ_pos→Ę,cast_one→ę,card_Icc→Ě,eq_zero_of_le_zero→ě,div_pos→Ģ,cast_le→ģ,pos_iff_ne_zero→ħ,sub_add_cancel→Ī,succ_le_of_lt→ı,cast_eq_zero→ĵ,mul_le_mul→ļ,mul_div_le→Ľ,cast_sum→ł
open Polynomial renaming natDegree_mul→𝒲,natDegree_le_of_dvd→𝒷,modByMonic_add_div→𝓆,mul_coeff_zero→𝓊,leadingCoeff_mul→𝓍,modByMonic_eq_zero_iff_dvd→𝓐,degree_eq_natDegree→𝓢,eq_one_of_monic_natDegree_zero→𝓪,leadingCoeff_ne_zero→𝓯,natDegree_prod→𝔅,isUnit_iff_degree_eq_zero→𝔌,eq_of_monic_of_associated→𝔍,natDegree_X_pow→𝔑,natDegree→𝔕,degree_X_pow→𝔗,coeff_eq_zero_of_natDegree_lt→𝔜,finsetSum_coeff→𝔡,natDegree_pow→𝔨,monic_X→𝔪,coeff_X_pow→𝔯,coeff_C_mul→𝔰,degree_modByMonic_lt→𝔶,natDegree_sub_le→𝕂,map_pow→𝕊,add_modByMonic→𝕒,natDegree_add_eq_left_of_degree_lt→𝕚,map_X→𝕜,natDegree_lt_natDegree→𝕸,modByMonic_eq_self_iff→𝕹,zero_divByMonic→𝖇,modByMonic_one→𝖋,degree_sum_le→𝖎,degree_ne_bot→𝖏,degree_mul_le→𝖐,natDegree_X→𝖗,degree_zero→𝖘,degree_C_le→𝖙,degree_mul→𝖜,coeff_zero→𝖝,coeff_add→𝖟,X_dvd_iff→Ā,map_sum→ć,map_mul→Ĉ,map_add→ĉ,map_C→Ē,smul_modByMonic→Ņ,smul_eq_C_mul→ņ,not_isUnit_X→Ň,normalize_eq_self_iff_monic→ň
open Real renaming log→𝒝,exp→𝒞,rpow_nonneg→𝒩,exp_nat_mul→𝒯,exp_pos→𝒺,rpow_le_rpow_of_exponent_le→𝒻,log_le_log→𝓀,exp_log→𝓉,exp_le_exp→𝓋,rpow_pos_of_pos→𝓌,exp_add→𝓒,rpow_add→𝓓,rpow_natCast→𝓘,log_le_sub_one_of_pos→𝓚,exp_one_lt_d9→𝓬,rpow_le_rpow→𝓹,rpow_mul→𝓻,log_nonneg→𝓼,rpow_one→𝔂,rpow_neg→𝔃,mul_rpow→𝔆,rpow_def_of_pos→𝔉,add_one_le_exp→𝔐,log_pos→𝔝,log_exp→𝔩,log_two_lt_d9→𝔳,exp_one_gt_d9→𝕛,exp_sum→𝕬,rpow_neg_one→𝖅,log_inv→Đ,sqrt→ĭ,norm_eq_abs→İ,rpow_sub→ĺ,exp_zero→Ļ,log_pow→Ŀ,log_div→ŀ,exp_neg→Ł
open Set renaming InjOn→𝕼,mem_univ→𝖈,finite_range→Ĵ
open ZMod renaming val_lt→𝕡,natCast_eq_zero_iff→Ć,val_natCast_of_lt→đ,card→Ĭ,val_natCast→Į,val_eq_zero→į,val→ĸ,val_zero→Ĺ,val_add→ľ
open scoped BigOperators Classical
open Polynomial
namespace ct
def p4:Fin 4→ℕ:= ![2,3,5,7]
lemma aW (i:Fin 4): (p4 i).Prime:=by
  fin_cases i<;>decide
instance fu (i:Fin 4):Fact (p4 i).Prime:=⟨aW i⟩
lemma b0 (i:Fin 4):0<p4 i:=(aW i).pos
lemma cr: (∏i:Fin 4,p4 i)=210:=by decide
lemma ck (i:Fin 4):p4 i∣210:=by
  fin_cases i<;>decide
lemma fe {i j:Fin 4} (hij:i≠j):𝖕 (p4 i) (p4 j):=by
  fin_cases i<;>fin_cases j<;>simp_all [p4]<;>decide
noncomputable def e (x:ℝ):ℂ:=Ď (2*Real.pi*𝕏* (x:ℂ))
lemma bm:e 0=1:=by
  simp [e]
lemma bI (x y:ℝ):e (x+y)=e x*e y:=by
  simp only [e,Ġ,mul_add,Complex.exp_add]
lemma d3 (k:ℕ) (x:ℝ):e (k*x)=(e x)^k:=by
  simp only [e,Complex.ofReal_mul,𝔸,←ė]
  congr 1;ring
lemma ft (k:ℤ):e (k:ℝ)=1:=by
  have h:2*Real.pi*𝕏* ((k:ℝ):ℂ)=(k:ℂ)* (2*Real.pi*𝕏):=by
    push_cast;ring
  simp only [e,h]
  exact Complex.exp_int_mul_two_pi_mul_I k
lemma cm (x:ℝ) (k:ℤ):e (x+k)=e x:=by
  rw [bI,ft,mul_one]
lemma aX (x:ℝ): ‖e x‖ =1:=by
  have h:2*Real.pi*𝕏* (x:ℂ)=((2*Real.pi*x:ℝ):ℂ)*𝕏:=by
    push_cast;ring
  rw [e,h,Complex.norm_exp_ofReal_mul_I]
lemma cf (x:ℝ):e x=1↔∃k:ℤ,x=k:=by
  rw [e,Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n,hn⟩
    refine ⟨n, ?_⟩
    have a0: (2*Real.pi*𝕏:ℂ)≠0:=by
      simp [Real.pi_ne_zero,Complex.I_ne_zero]
    have h1: (x:ℂ)=(n:ℂ):=by
      apply mul_left_cancel₀ a0
      rw [hn];ring
    exact_mod_cast h1
  · rintro ⟨k,rfl⟩
    refine ⟨k, ?_⟩
    push_cast;ring
lemma eR {Q R l k:ℕ} (a0:Q*R=210):
    Ď (𝕏* ((Real.pi/105:ℝ):ℂ))^ (k*R+l*Q)=
      e ((k:ℝ)/Q+ (l:ℝ)/R):=by
  have hQ: (Q:ℝ)≠0:=by
    intro h;rw [ĵ] at h;rw [h,zero_mul] at a0;omega
  have hR: (R:ℝ)≠0:=by
    intro h;rw [ĵ] at h;rw [h,mul_zero] at a0;omega
  have cp: (Q:ℂ)* (R:ℂ)=210:=by exact_mod_cast a0
  have eS: (Q:ℂ)≠0:=by exact_mod_cast hQ
  have fv: (R:ℂ)≠0:=by exact_mod_cast hR
  rw [←ė,e]
  congr 1
  have bs: (((k*R+l*Q:ℕ):ℂ)/210)=((k:ℂ)/Q+ (l:ℂ)/R):=by
    push_cast
    rw [←cp]
    field_simp
  simp only [Ġ,ğ,𝔸,Complex.ofReal_ofNat]
  rw [←bs]
  push_cast
  ring
noncomputable def aa (M:ℕ) (x:ℝ):ℂ:=
  (∑j∈𝒦 (M+1),e ((j:ℝ)*x))/ ((M+1:ℕ):ℂ)
lemma cW (M:ℕ) (x:ℝ) (k:ℤ):aa M (x+k)=aa M x:=by
  simp only [aa]
  congr 1
  apply 𝒠 rfl
  intro j _
  have h: (j:ℝ)* (x+ (k:ℝ))=(j:ℝ)*x+ ((j:ℤ)*k:ℤ):=by push_cast;ring
  rw [h,cm]
lemma c8 (M:ℕ) (x:ℝ): ‖aa M x‖ ≤1:=by
  rw [aa,norm_div]
  have a0: (0:ℝ)< ‖((M+1:ℕ):ℂ)‖ :=by rw [𝔖];positivity
  rw [div_le_one a0]
  calc ‖∑j∈𝒦 (M+1),e ((j:ℝ)*x)‖
      ≤∑j∈𝒦 (M+1), ‖e ((j:ℝ)*x)‖ :=norm_sum_le _ _
    _=∑_j∈𝒦 (M+1),(1:ℝ):=𝒠 rfl (fun j _=>aX _)
    _=((M+1:ℕ):ℝ):=by simp
    _= ‖((M+1:ℕ):ℂ)‖ :=(𝔖 (M+1)).symm
lemma dk {M:ℕ} (hM:1≤M) {x:ℝ} (hx:¬∃k:ℤ,x=k):
    ‖aa M x‖ <1:=by
  have bs:e x≠1:=fun h=>hx ((cf x).mp h)
  have fw: ‖1+e x‖ <2:=by
    have fx: (e x).re<1:=by
      have hle: (e x).re≤1:=by
        calc (e x).re≤ ‖e x‖ :=Complex.re_le_norm (e x)
          _=1:=aX x
      refine lt_of_le_of_ne hle ?_
      intro fv
      apply bs
      have fA: (e x).re^2+ (e x).im^2=1:=by
        have h1:𝖔 (e x)=1:=by
          rw [←𝖊,aX];norm_num
        simpa [𝕲,sq] using h1
      have eS: (e x).im=0:=by nlinarith
      exact Complex.ext fv eS
    have fy: ‖1+e x‖ ^2<4:=by
      have h1: ‖1+e x‖ ^2=𝖔 (1+e x):=𝖊 _
      have h2:𝖔 (e x)=1:=by rw [←𝖊,aX];norm_num
      rw [h1,𝕲]
      simp only [Complex.add_re,Complex.one_re,Complex.add_im,Complex.one_im,zero_add]
      have h3: (e x).re* (e x).re+ (e x).im* (e x).im=1:=by simpa [𝕲] using h2
      nlinarith
    nlinarith [norm_nonneg (1+e x)]
  rw [aa,norm_div]
  have cp: (0:ℝ)< ‖((M+1:ℕ):ℂ)‖ :=by rw [𝔖];positivity
  rw [div_lt_one cp]
  have a0:∑j∈𝒦 (M+1),e ((j:ℝ)*x)=
      (1+e x)+∑j∈𝓏 2 (M+1),e ((j:ℝ)*x):=by
    have h2:2≤M+1:=by omega
    rw [←𝖑 _ h2]
    simp [𝕭,bm]
  calc ‖∑j∈𝒦 (M+1),e ((j:ℝ)*x)‖
      = ‖(1+e x)+∑j∈𝓏 2 (M+1),e ((j:ℝ)*x)‖ :=by rw [a0]
    _≤ ‖1+e x‖ +‖∑j∈𝓏 2 (M+1),e ((j:ℝ)*x)‖ :=norm_add_le _ _
    _≤ ‖1+e x‖ +∑j∈𝓏 2 (M+1), ‖e ((j:ℝ)*x)‖ :=
        add_le_add le_rfl (norm_sum_le _ _)
    _= ‖1+e x‖ + ((M+1-2:ℕ):ℝ):=by
        congr 1
        calc ∑j∈𝓏 2 (M+1), ‖e ((j:ℝ)*x)‖
            =∑_j∈𝓏 2 (M+1),(1:ℝ):=𝒠 rfl (fun j _=>aX _)
          _=((M+1-2:ℕ):ℝ):=by simp
    _<2+ ((M+1-2:ℕ):ℝ):=by linarith
    _=((M+1:ℕ):ℝ):=by
        have : (M+1-2:ℕ)+2=M+1:=by omega
        have : ((M+1-2:ℕ):ℝ)+2=((M+1:ℕ):ℝ):=by exact_mod_cast this
        linarith
    _= ‖((M+1:ℕ):ℂ)‖ :=(𝔖 (M+1)).symm
noncomputable def V {p:ℕ} [Fact p.Prime] (A D: (ZMod p)[X]):ZMod p:=
  if D.natDegree=0 then 0 else (A%ₘ D).coeff (D.natDegree-1)
lemma cL {p:ℕ} [Fact p.Prime] (D: (ZMod p)[X]):V 0 D=0:=by
  simp [V]
lemma bc {p:ℕ} [Fact p.Prime] (A B D: (ZMod p)[X]) (_hD:D.Monic):
    V (A+B) D=V A D+V B D:=by
  unfold V
  split_ifs
  · simp
  · rw [𝕒,𝖟]
lemma ch {p:ℕ} [Fact p.Prime] (c:ZMod p) (A D: (ZMod p)[X]):
    V (C c*A) D=c*V A D:=by
  unfold V
  split_ifs
  · simp
  · rw [←ņ,Ņ,Polynomial.coeff_smul,smul_eq_mul]
lemma ff {p:ℕ} [Fact p.Prime] {ι:Type*} (S:Finset ι) (f:ι→ (ZMod p)[X])
    (D: (ZMod p)[X]) (hD:D.Monic):
    V (∑i∈S,f i) D=∑i∈S,V (f i) D:=by
  induction S using 𝕻 with
  | empty=>simp [cL]
  | insert a s ha ih=>
    rw [𝔁 ha,bc _ _ _ hD,ih,𝔁 ha]
lemma c0 {p:ℕ} [Fact p.Prime] {A D: (ZMod p)[X]} (hD:D.Monic) (a0:D∣A):
    V A D=0:=by
  unfold V
  split_ifs
  · rfl
  · rw [(𝓐 hD).mpr a0,𝖝]
lemma bZ {p:ℕ} [Fact p.Prime] {K A H: (ZMod p)[X]}
    (hK:K.Monic) (hH:H.Monic):
    V (K*A) (K*H)=V A H:=by
  have cp: (K*H).Monic:=hK.mul hH
  have fw: (K*H).natDegree=K.natDegree+H.natDegree:=𝒲 hK.ne_zero hH.ne_zero
  set Q:=A/ₘ H
  set R:=A%ₘ H
  have hdiv:R+H*Q=A:=𝓆 A H
  have eS: (K*A)%ₘ (K*H)=K*R:=by
    have heq:K*A=K*R+ (K*H)*Q:=by rw [←hdiv];ring
    have fv: ((K*H)*Q)%ₘ (K*H)=0:=
      (𝓐 cp).mpr (dvd_mul_right _ _)
    rw [heq,𝕒,fv,add_zero]
    rw [𝕹 cp]
    by_cases bs:R=0
    · rw [bs,mul_zero,𝖘]
      exact bot_lt_iff_ne_bot.mpr (𝖏.mpr cp.ne_zero)
    · have fA:R.degree<H.degree:=𝔶 A hH
      rw [𝖜,𝖜]
      exact WithBot.add_lt_add_left (𝖏.mpr hK.ne_zero) fA
  by_cases a0:H.natDegree=0
  · have fC:H=1:=𝓪 hH a0
    have bs:R=0:=by
      rw [show R=A%ₘ H from rfl,fC,𝖋]
    simp only [V,a0,↓reduceIte,eS,bs,mul_zero,𝖝,ite_self]
  · have fy:K.natDegree+H.natDegree≠0:=by omega
    simp only [V,a0,fw,fy,↓reduceIte,eS]
    have fB:K.natDegree+H.natDegree-1=K.natDegree+ (H.natDegree-1):=by omega
    rw [fB,Polynomial.coeff_mul]
    have fx:∀j,H.natDegree-1<j→R.coeff j=0:=by
      intro j hj
      by_cases bs:R=0
      · simp [bs]
      · apply 𝔜
        have fE:R.natDegree<H.natDegree:=Polynomial.natDegree_modByMonic_lt A hH (by
          intro h1;rw [h1,Polynomial.natDegree_one] at a0;exact a0 rfl)
        omega
    rw [𝒶 (K.natDegree,H.natDegree-1)]
    · rw [hK.coeff_natDegree,one_mul]
    · intro ⟨a,b⟩ hab fD
      rw [𝕇] at hab
      by_cases ha:K.natDegree<a
      · rw [𝔜 ha,zero_mul]
      · have hb:H.natDegree-1<b:=by
          have :a≠K.natDegree∨b≠H.natDegree-1:=by
            by_contra h;push Not at h;exact fD (Prod.ext h.1 h.2)
          omega
        rw [fx b hb,mul_zero]
    · intro hnot
      exfalso
      exact hnot (𝕇.mpr rfl)
lemma bP {p:ℕ} [Fact p.Prime] {A D: (ZMod p)[X]} (hD:D.Monic):
    (∀j<D.natDegree,V (X^j*A) D=0)↔D∣A:=by
  constructor
  · intro h
    rw [←𝓐 hD]
    by_contra a0
    set R:=A%ₘ D
    have fy:R.natDegree<D.natDegree:=by
      have fw:=𝔶 A hD
      exact 𝕸 a0 fw
    have bs:D.natDegree≠0:=by omega
    let j:=D.natDegree-1-R.natDegree
    have hj:j<D.natDegree:=by omega
    have h0:=h j hj
    have eS: (X^j*A)%ₘ D=X^j*R:=by
      have hdiv:R+D* (A/ₘ D)=A:=𝓆 A D
      have h1: (X^j*A)%ₘ D=(X^j*R)%ₘ D:=by
        have heq:X^j*A=X^j*R+D* (X^j* (A/ₘ D)):=by
          calc X^j*A=X^j* (R+D* (A/ₘ D)):=by rw [hdiv]
            _=X^j*R+D* (X^j* (A/ₘ D)):=by ring
        have hzero: (D* (X^j* (A/ₘ D)))%ₘ D=0:=
          (𝓐 hD).mpr (dvd_mul_right _ _)
        rw [heq,𝕒,hzero,add_zero]
      rw [h1,𝕹 hD]
      have cp: (X^j*R).natDegree=D.natDegree-1:=by
        rw [𝒲 (pow_ne_zero j 𝔪.ne_zero) a0,𝔑]
        omega
      rw [𝓢 (mul_ne_zero (pow_ne_zero j 𝔪.ne_zero) a0),𝓢 hD.ne_zero,cp]
      exact WithBot.coe_lt_coe.mpr (Nat.sub_lt (𝔷 bs) zero_lt_one)
    simp only [V,bs,↓reduceIte,eS] at h0
    have fv: (X^j*R).coeff (D.natDegree-1)=R.leadingCoeff:=by
      have h1:D.natDegree-1=R.natDegree+j:=by omega
      rw [h1,Polynomial.coeff_X_pow_mul]
      rfl
    rw [fv] at h0
    exact 𝓯.mpr a0 h0
  · intro fx j _
    exact c0 hD (dvd_mul_of_dvd_right fx _)
noncomputable def ao (p d:ℕ) [Fact p.Prime]:Finset (ZMod p)[X]:=
  (𝒤:Finset (Fin d→Fin p)).image fun c=>
    ∑j:Fin d,C ((c j:ℕ):ZMod p)*X^ (j:ℕ)
noncomputable def av (p d:ℕ) [Fact p.Prime]:Finset (ZMod p)[X]:=
  (ao p d).image fun r=>X^d+r
lemma aG {p d:ℕ} [Fact p.Prime] {f: (ZMod p)[X]}:
    f∈ao p d↔ (f=0∨f.natDegree<d)∧ (d=0→f=0):=by
  constructor
  · intro hf
    rcases 𝒳.mp hf with ⟨c,_,rfl⟩
    constructor
    · by_cases hd:d=0
      · subst hd;left;simp
      · right
        have hle: (∑j:Fin d,C ((c j:ℕ):ZMod p)*X^ (j:ℕ)).natDegree≤d-1:=
          Polynomial.natDegree_sum_le_of_forall_le _ _ (fun j _=>by
            have :=Polynomial.natDegree_C_mul_X_pow_le ((c j:ℕ):ZMod p) (j:ℕ)
            omega)
        omega
    · intro hd;subst hd;simp
  · rintro ⟨a0,h0⟩
    refine 𝒳.mpr ⟨fun j:Fin d=> ⟨(f.coeff j.1).val,𝕡 _⟩,𝒡 _, ?_⟩
    ext k
    simp only [𝔡,𝔰,𝔯,mul_ite,mul_one,mul_zero]
    by_cases hk:k<d
    · rw [𝒶 (⟨k,hk⟩:Fin d)]
      · simp
      · intro j _ hj;simp [show k≠j.1 from fun h=>hj (Fin.ext h.symm)]
      · intro h;exact absurd (𝒡 _) h
    · rw [𝓧 (fun j _=>by simp [show k≠j.1 by omega])]
      rcases a0 with rfl | bs
      · simp
      · exact (𝔜 (by omega)).symm
lemma cj {p d:ℕ} [Fact p.Prime]: (ao p d).card=p^d:=by
  rw [ao,𝓵]
  · simp
  · intro c₁ c₂ h
    ext j
    have a0:=congr_arg (fun f=>f.coeff j.1) h
    simp only [𝔡,𝔰,𝔯,mul_ite,mul_one,mul_zero] at a0
    rw [𝒶 j,𝒶 j] at a0
    · simp only [↓reduceIte] at a0
      have bs:=congr_arg ĸ a0
      simp only [Į,𝕄 (c₁ j).2,𝕄 (c₂ j).2] at bs
      exact bs
    · intro i _ hi;simp [show j.1≠i.1 from fun h=>hi (Fin.ext h.symm)]
    · intro h';exact absurd (𝒡 j) h'
    · intro i _ hi;simp [show j.1≠i.1 from fun h=>hi (Fin.ext h.symm)]
    · intro h';exact absurd (𝒡 j) h'
lemma cQ {p d:ℕ} [Fact p.Prime] {f g: (ZMod p)[X]}
    (hf:f∈ao p d) (hg:g∈ao p d):f+g∈ao p d:=by
  rw [aG] at hf hg⊢
  constructor
  · by_cases hd:d=0
    · left;rw [hf.2 hd,hg.2 hd,add_zero]
    · right
      have hf':f.natDegree<d:=by rcases hf.1 with rfl | h;simp;omega;exact h
      have hg':g.natDegree<d:=by rcases hg.1 with rfl | h;simp;omega;exact h
      exact lt_of_le_of_lt (Polynomial.natDegree_add_le f g) (max_lt hf' hg')
  · intro hd;rw [hf.2 hd,hg.2 hd,add_zero]
lemma eh {p:ℕ} [Fact p.Prime] (A D: (ZMod p)[X]) (hD:D.Monic):
    A%ₘ D∈ao p D.natDegree:=by
  rw [aG]
  constructor
  · by_cases h0:A%ₘ D=0
    · exact Or.inl h0
    · right
      exact 𝕸 h0 (𝔶 A hD)
  · intro hd
    have a0:D=1:=𝓪 hD hd
    rw [a0,𝖋]
lemma es {p:ℕ} [Fact p.Prime] {A D: (ZMod p)[X]} (hD:D.Monic):
    (∑B∈ao p D.natDegree,e (((V (A*B) D).val:ℝ)/ (p:ℝ)))=
      if D∣A then ((p^D.natDegree:ℕ):ℂ) else 0:=by
  have fA: (0:ℝ)<p:=𝒾.mpr (Fact.out:p.Prime).pos
  split_ifs with eS
  · calc ∑B∈ao p D.natDegree,e (((V (A*B) D).val:ℝ)/ (p:ℝ))
        =∑_B∈ao p D.natDegree,(1:ℂ):=by
          apply 𝒠 rfl
          intro B _
          rw [c0 hD (dvd_mul_of_dvd_left eS B),Ĺ,𝔛,zero_div,bm]
      _=((p^D.natDegree:ℕ):ℂ):=by simp [cj]
  · have hex:∃j<D.natDegree,V (X^j*A) D≠0:=by
      by_contra cp;push Not at cp
      exact eS ((bP hD).mp cp)
    obtain ⟨j,hj,fI⟩:=hex
    let a0: (ZMod p)[X]:=X^j
    have bs:a0∈ao p D.natDegree:=by
      rw [aG]
      refine ⟨Or.inr (by simp [a0,hj]),fun hd=>by omega⟩
    have fx:V (A*a0) D≠0:=by rwa [mul_comm]
    have fC:e (((V (A*a0) D).val:ℝ)/ (p:ℝ))≠1:=by
      intro h1
      obtain ⟨k,hk⟩:=(cf _).mp h1
      have fw:0< (V (A*a0) D).val:=𝔷 (fun h=>fx ((į _).mp h))
      have fy: (V (A*a0) D).val<p:=𝕡 _
      have h2: ((V (A*a0) D).val:ℝ)=(k:ℝ)* (p:ℝ):=by
        have :=(div_eq_iff fA.ne').mp hk;linarith
      have h3: ((V (A*a0) D).val:ℤ)=k* (p:ℤ):=by exact_mod_cast h2
      have h4: (p:ℤ)∣ ((V (A*a0) D).val:ℤ):=⟨k,by linarith⟩
      have h5:p∣ (V (A*a0) D).val:=𝕈.mp h4
      exact absurd (Č fw h5) (not_le.mpr fy)
    set S:=∑B∈ao p D.natDegree,e (((V (A*B) D).val:ℝ)/ (p:ℝ))
    have fB:e (((V (A*a0) D).val:ℝ)/ (p:ℝ))*S=S:=by
      rw [𝒪]
      refine 𝓱 (fun B _=>B+a0) ?_ ?_ ?_ ?_
      · intro B hB;exact cQ hB bs
      · intro fF _ fG _ h;exact add_right_cancel h
      · intro B hB
        refine ⟨B-a0, ?_,sub_add_cancel B a0⟩
        have fD:-a0∈ao p D.natDegree:=by
          rw [aG] at bs⊢
          refine ⟨?_,fun hd=>by rw [bs.2 hd,neg_zero]⟩
          rcases bs.1 with h0 | fH
          · left;simp [h0]
          · right;rwa [Polynomial.natDegree_neg]
        simpa [sub_eq_add_neg] using cQ hB fD
      · intro B _
        rw [mul_add,bc _ _ _ hD,mul_comm (e _),←bI]
        have fE: (((V (A*B) D+V (A*a0) D).val:ℝ)/ (p:ℝ))=
            ((V (A*B) D).val:ℝ)/ (p:ℝ)+ ((V (A*a0) D).val:ℝ)/ (p:ℝ)-
            ((((V (A*B) D).val+ (V (A*a0) D).val)/p:ℕ):ℝ):=by
          have h1: (V (A*B) D+V (A*a0) D).val=
              ((V (A*B) D).val+ (V (A*a0) D).val)%p:=ľ _ _
          have h2: ((V (A*B) D).val+ (V (A*a0) D).val)=
              ((V (A*B) D).val+ (V (A*a0) D).val)%p+
              p* (((V (A*B) D).val+ (V (A*a0) D).val)/p):=(𝕳 _ _).symm
          have h3: ((V (A*B) D).val:ℝ)+ ((V (A*a0) D).val:ℝ)=
              ((V (A*B) D+V (A*a0) D).val:ℝ)+
              (p:ℝ)* ((((V (A*B) D).val+ (V (A*a0) D).val)/p:ℕ):ℝ):=by
            rw [h1];exact_mod_cast h2
          field_simp;linarith
        rw [fE,sub_eq_add_neg]
        let q:ℕ:=((V (A*B) D).val+ (V (A*a0) D).val)/p
        have fv:-(q:ℝ)=((-(q:ℤ):ℤ):ℝ):=by simp
        rw [fv,cm]
    have hzero: (e (((V (A*a0) D).val:ℝ)/ (p:ℝ))-1)*S=0:=by
      rw [sub_mul,one_mul,fB,sub_self]
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr fC)
noncomputable def a4 (v: (i:Fin 4)→ZMod (p4 i)):ℝ:=
  ∑i:Fin 4,((v i).val:ℝ)/ (p4 i:ℝ)
lemma bF (v w: (i:Fin 4)→ZMod (p4 i)):
    e (a4 (fun i=>v i+w i))=e (a4 v)*e (a4 w):=by
  simp only [a4]
  have a0:∀u: (i:Fin 4)→ZMod (p4 i),
      e (∑i:Fin 4,((u i).val:ℝ)/ (p4 i:ℝ))=∏i:Fin 4,e (((u i).val:ℝ)/ (p4 i:ℝ)):=by
    intro u
    rw [e,Ğ,𝒪,ĩ]
    rfl
  rw [a0,a0,a0,←𝓰]
  apply 𝒰 rfl
  intro i _
  rw [←bI]
  have eS: (0:ℝ)<p4 i:=𝒾.mpr (b0 i)
  have cp: (((v i+w i).val:ℝ)/ (p4 i:ℝ))=
      ((v i).val:ℝ)/ (p4 i:ℝ)+ ((w i).val:ℝ)/ (p4 i:ℝ)-
      ((((v i).val+ (w i).val)/p4 i:ℕ):ℝ):=by
    have h1: (v i+w i).val=((v i).val+ (w i).val)%p4 i:=ľ _ _
    have h2: (v i).val+ (w i).val=((v i).val+ (w i).val)%p4 i+p4 i* (((v i).val+ (w i).val)/p4 i):=
      (𝕳 _ _).symm
    have h3: ((v i).val:ℝ)+ ((w i).val:ℝ)=
        ((v i+w i).val:ℝ)+ (p4 i:ℝ)* ((((v i).val+ (w i).val)/p4 i:ℕ):ℝ):=by
      rw [h1];exact_mod_cast h2
    field_simp;linarith
  rw [cp,sub_eq_add_neg]
  let q:ℕ:=((v i).val+ (w i).val)/p4 i
  have bs:-(q:ℝ)=((-(q:ℤ):ℤ):ℝ):=by simp
  rw [bs,cm]
lemma f9 {ι:Type*} (S:Finset ι) (f:ι→ (i:Fin 4)→ZMod (p4 i)):
    e (a4 (fun i=>∑a∈S,f a i))=∏a∈S,e (a4 (f a)):=by
  induction S using 𝕻 with
  | empty=>simp [a4,bm]
  | insert a s ha ih=>
    simp_rw [𝔁 ha]
    rw [bF,ih,𝓨 ha]
lemma eQ (k:ℕ) (v: (i:Fin 4)→ZMod (p4 i)):
    e (a4 (fun i=> (k:ZMod (p4 i))*v i))=e ((k:ℝ)*a4 v):=by
  induction k with
  | zero=>simp [a4,bm]
  | succ m ih=>
    have h1: (fun i:Fin 4=> (((m+1:ℕ):ZMod (p4 i))*v i))=
        fun i=> ((m:ZMod (p4 i))*v i)+v i:=by
      ext i;push_cast;ring
    rw [h1,bF,ih]
    have h2: ((m+1:ℕ):ℝ)*a4 v=(m:ℝ)*a4 v+a4 v:=by push_cast;ring
    rw [h2,bI]
noncomputable def ah (M n:ℕ) (G H: (i:Fin 4)→ (ZMod (p4 i))[X]):ℝ:=
  ∏j∈𝒦 (n-1), ‖aa M (a4 (fun i=>V (X^ (j+1)*G i) (H i)))‖
lemma cX (M n:ℕ) (G H: (i:Fin 4)→ (ZMod (p4 i))[X]):
    0≤ah M n G H:=𝓄 (fun _ _=>norm_nonneg _)
lemma e5 (M n:ℕ) {K G H: (i:Fin 4)→ (ZMod (p4 i))[X]}
    (hK:∀i,(K i).Monic) (hH:∀i,(H i).Monic):
    ah M n (fun i=>K i*G i) (fun i=>K i*H i)=ah M n G H:=by
  simp only [ah]
  apply 𝒰 rfl
  intro j _
  congr 3
  ext i
  rw [←mul_assoc,mul_comm (X^ (j+1)) (K i),mul_assoc,bZ (hK i) (hH i)]
noncomputable def a5 (M n:ℕ):Finset (Fin n→Fin (M+1)):=
  𝒤.filter fun a=> (Green93.monicPoly fun j=> (a j:ℕ)).coeff 0≠0
lemma ei {M n:ℕ} (hn:1≤n) (a:Fin n→Fin (M+1)):
    (Green93.monicPoly fun j=> (a j:ℕ)).coeff 0=(a ⟨0,hn⟩:ℕ):=by
  unfold Green93.monicPoly
  simp only [𝖟,𝔯,show (0:ℕ)≠n by omega,↓reduceIte,𝔡,𝔰,mul_ite,mul_one,mul_zero,zero_add]
  rw [𝒶 (⟨0,hn⟩:Fin n)]
  · simp
  · intro j _ hj
    have : (0:ℕ)≠j.1:=fun h=>hj (Fin.ext h.symm)
    simp [this]
  · intro h;exact absurd (𝒡 _) h
lemma er {M n:ℕ} (hn:1≤n) (a:Fin n→Fin (M+1)):
    a∈a5 M n↔ (a ⟨0,hn⟩:ℕ)≠0:=by
  simp [a5,ei hn]
lemma cE {M n:ℕ} (hn:1≤n) (f:Fin n→Fin (M+1)→ℂ):
    ∑a∈a5 M n,∏j:Fin n,f j (a j)=
      (∑y∈𝒤.filter (fun y:Fin (M+1)=> (y:ℕ)≠0),f ⟨0,hn⟩ y)*
        ∏j∈𝒤.erase (⟨0,hn⟩:Fin n),∑y:Fin (M+1),f j y:=by
  let S:Fin n→Finset (Fin (M+1)):=fun j=>
    if j=⟨0,hn⟩ then 𝒤.filter (fun y:Fin (M+1)=> (y:ℕ)≠0) else 𝒤
  have cp:a5 M n=𝒢 S:=by
    ext a
    simp only [er hn,𝒣,S]
    constructor
    · intro h j
      split_ifs with hj
      · subst hj;simpa using h
      · exact 𝒡 _
    · intro h
      have h0:=h ⟨0,hn⟩
      simp only [↓reduceIte,𝒜,𝒡,true_and] at h0
      exact h0
  have a0:∑a∈𝒢 S,∏j:Fin n,f j (a j)=∏j:Fin n,∑y∈S j,f j y:=by
    rw [𝖌]
    refine (𝓱 (fun p _ j=>p j (𝒡 j)) ?_ ?_ ?_ ?_).symm
    · intro p hp
      rw [𝒣]
      intro j
      exact (𝕁.mp hp) j (𝒡 j)
    · intro p₁ _ p₂ _ h
      funext j hj
      exact congr_fun h j
    · intro a ha
      refine ⟨fun j _=>a j,𝕁.mpr (fun j _=>𝒣.mp ha j),rfl⟩
    · intro p _
      exact 𝕿 𝒤 (fun j=>f j (p j (𝒡 j)))
  rw [cp,a0,←𝕮 𝒤 _ (𝒡 (⟨0,hn⟩:Fin n))]
  simp only [S,↓reduceIte]
  congr 1
  apply 𝒰 rfl
  intro j hj
  have bs:j≠ ⟨0,hn⟩:=(𝓗.mp hj).1
  simp [bs]
lemma cA (M:ℕ):
    (𝒤.filter (fun y:Fin (M+1)=> (y:ℕ)≠0)).card=M:=by
  have h:𝒤.filter (fun y:Fin (M+1)=> (y:ℕ)≠0)=
      𝒤.erase (0:Fin (M+1)):=by
    ext y;simp only [𝒜,𝒡,true_and,𝓗,ne_eq,Fin.ext_iff,Fin.val_zero,and_true]
  rw [h,𝓡 (𝒡 _),𝓅,𝓈]
  omega
lemma e6 (M:ℕ) (x:ℝ):
    (∑y:Fin (M+1),e (((y:ℕ):ℝ)*x))/ ((M+1:ℕ):ℂ)=aa M x:=by
  unfold aa
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun y:ℕ=>e ((y:ℝ)*x)) (M+1)
lemma dc {M n:ℕ} (hM:1≤M) (hn:1≤n)
    (B D: (i:Fin 4)→ (ZMod (p4 i))[X]) (hD:∀i,(D i).Monic):
    ‖(∑a∈a5 M n,
        e (a4 (fun i=>V ((Green93.monicPoly fun j=> (a j:ℕ)).map (𝒬 (ZMod (p4 i)))*B i) (D i))))/
      ((M* (M+1)^ (n-1):ℕ):ℂ)‖ ≤ah M n B D:=by
  have fy:∀a:Fin n→Fin (M+1),
      e (a4 (fun i=>V ((Green93.monicPoly fun j=> (a j:ℕ)).map (𝒬 (ZMod (p4 i)))*B i) (D i)))=
      e (a4 (fun i=>V (X^n*B i) (D i)))*
        ∏j:Fin n,e (((a j:ℕ):ℝ)*a4 (fun i=>V (X^ (j:ℕ)*B i) (D i))):=by
    intro a
    have fB:∀i:Fin 4,
        (Green93.monicPoly fun j=> (a j:ℕ)).map (𝒬 (ZMod (p4 i)))*B i=
        X^n*B i+∑j:Fin n,C (((a j:ℕ):ZMod (p4 i)))* (X^ (j:ℕ)*B i):=by
      intro i
      unfold Green93.monicPoly
      rw [ĉ,𝕊,𝕜,ć,add_mul,𝕓]
      congr 1
      apply 𝒠 rfl
      intro j _
      rw [Ĉ,Ē,𝕊,𝕜]
      simp [mul_assoc]
    have fC: (fun i:Fin 4=>
        V ((Green93.monicPoly fun j=> (a j:ℕ)).map (𝒬 (ZMod (p4 i)))*B i) (D i))=
        fun i=>V (X^n*B i) (D i)+∑j:Fin n,((a j:ℕ):ZMod (p4 i))*V (X^ (j:ℕ)*B i) (D i):=by
      ext i
      rw [fB i,bc _ _ _ (hD i),ff _ _ _ (hD i)]
      congr 1
      apply 𝒠 rfl
      intro j _
      exact ch _ _ _
    rw [fC,bF,f9]
    congr 1
    apply 𝒰 rfl
    intro j _
    exact eQ (a j:ℕ) _
  simp_rw [fy]
  rw [←𝒪]
  have a0:=cE (M:=M) hn (fun j y=>e (((y:ℕ):ℝ)*a4 (fun i=>V (X^ (j:ℕ)*B i) (D i))))
  dsimp only at a0
  rw [a0]
  have fA: ((M* (M+1)^ (n-1):ℕ):ℂ)=
      ((M:ℕ):ℂ)*∏_j∈𝒤.erase (⟨0,hn⟩:Fin n),((M+1:ℕ):ℂ):=by
    rw [𝓑,𝓡 (𝒡 _),𝓅,𝓈]
    push_cast;rfl
  rw [fA,mul_div_assoc,norm_mul,aX,one_mul,mul_div_mul_comm,norm_mul,←𝔎,norm_prod]
  have cp: ‖(∑y∈𝒤.filter (fun y:Fin (M+1)=> (y:ℕ)≠0),
      e (((y:ℕ):ℝ)*a4 (fun i=>V (X^ (0:ℕ)*B i) (D i))))/ ((M:ℕ):ℂ)‖ ≤1:=by
    rw [norm_div]
    have eS: (0:ℝ)< ‖((M:ℕ):ℂ)‖ :=by simp;positivity
    rw [div_le_one eS]
    calc ‖∑y∈𝒤.filter (fun y:Fin (M+1)=> (y:ℕ)≠0),
            e (((y:ℕ):ℝ)*a4 (fun i=>V (X^ (0:ℕ)*B i) (D i)))‖
        ≤∑y∈𝒤.filter (fun y:Fin (M+1)=> (y:ℕ)≠0),
            ‖e (((y:ℕ):ℝ)*a4 (fun i=>V (X^ (0:ℕ)*B i) (D i)))‖ :=norm_sum_le _ _
      _=∑_y∈𝒤.filter (fun y:Fin (M+1)=> (y:ℕ)≠0),(1:ℝ):=𝒠 rfl (fun _ _=>aX _)
      _=((M:ℕ):ℝ):=by rw [𝒼,cA];simp
      _= ‖((M:ℕ):ℂ)‖ :=(𝔖 M).symm
  have bs: (∏j∈𝒤.erase (⟨0,hn⟩:Fin n),
      ‖(∑y:Fin (M+1),e (((y:ℕ):ℝ)*a4 (fun i=>V (X^ (j:ℕ)*B i) (D i))))/ ((M+1:ℕ):ℂ)‖)=
      ah M n B D:=by
    unfold ah
    refine 𝔭 (fun j hj=> (j:ℕ)-1) ?_ ?_ ?_ ?_
    · intro j hj
      have fF: (j:ℕ)≠0:=fun h=> (𝓗.mp hj).1 (Fin.ext h)
      rw [𝒸];omega
    · intro fD fv fE fw h
      have h1: (fD:ℕ)≠0:=fun h0=> (𝓗.mp fv).1 (Fin.ext h0)
      have h2: (fE:ℕ)≠0:=fun h0=> (𝓗.mp fw).1 (Fin.ext h0)
      exact Fin.ext (by omega)
    · intro k hk
      rw [𝒸] at hk
      refine ⟨⟨k+1,by omega⟩,𝓗.mpr ⟨by intro h;simp [Fin.ext_iff] at h,𝒡 _⟩,rfl⟩
    · intro j hj
      have fF: (j:ℕ)≠0:=fun h=> (𝓗.mp hj).1 (Fin.ext h)
      have fx: (j:ℕ)-1+1=(j:ℕ):=by omega
      rw [fx,e6]
  rw [bs]
  calc _≤1*ah M n B D:=mul_le_mul_of_nonneg_right cp (cX M n B D)
    _=ah M n B D:=one_mul _
lemma d9 {M n:ℕ} (hM:1≤M) (hn:1≤n)
    (d:Fin 4→ℕ) (D C: (i:Fin 4)→ (ZMod (p4 i))[X])
    (fx:∀i,(D i).Monic) (fM:∀i,(D i).natDegree=d i):
    |((((a5 M n).filter fun a=>
        ∀i:Fin 4,D i∣ (Green93.monicPoly fun j=> (a j:ℕ)).map (𝒬 (ZMod (p4 i)))-C i).card:ℝ)/
        ((M* (M+1)^ (n-1):ℕ):ℝ))-
      1/∏i:Fin 4,((p4 i:ℝ)^ (d i))| ≤
    (1/∏i:Fin 4,((p4 i:ℝ)^ (d i)))*
      ∑B∈ (𝒢 (fun i:Fin 4=>ao (p4 i) (d i))).filter (fun B=>∃i,B i≠0),
        ah M n B D:=by
  let cp:Finset ((i:Fin 4)→ (ZMod (p4 i))[X]):=𝒢 (fun i=>ao (p4 i) (d i))
  let a0:ℕ:=M* (M+1)^ (n-1)
  have fK: (0:ℝ)< (a0:ℝ):=by positivity
  let bs:ℝ:=∏i:Fin 4,((p4 i:ℝ)^ (d i))
  have fy:0<bs:=𝕉 (fun i _=>pow_pos (𝒾.mpr (b0 i)) _)
  have fQ:∀a:Fin n→Fin (M+1),
      (if ∀i:Fin 4,D i∣ (Green93.monicPoly fun j=> (a j:ℕ)).map (𝒬 (ZMod (p4 i)))-C i
       then (1:ℂ) else 0)=
      (1/ (bs:ℂ))*∑B∈cp,
        e (a4 (fun i=>V (((Green93.monicPoly fun j=> (a j:ℕ)).map (𝒬 (ZMod (p4 i)))-C i)*B i) (D i))):=by
    intro a
    have fE:∑B∈cp,
        e (a4 (fun i=>V (((Green93.monicPoly fun j=> (a j:ℕ)).map (𝒬 (ZMod (p4 i)))-C i)*B i) (D i)))=
        ∏i:Fin 4,∑Bi∈ao (p4 i) (d i),
          e (((V (((Green93.monicPoly fun j=> (a j:ℕ)).map (𝒬 (ZMod (p4 i)))-C i)*Bi) (D i)).val:ℝ)/ (p4 i:ℝ)):=by
      have fJ:∀B: (i:Fin 4)→ (ZMod (p4 i))[X],
          e (a4 (fun i=>V (((Green93.monicPoly fun j=> (a j:ℕ)).map (𝒬 (ZMod (p4 i)))-C i)*B i) (D i)))=
          ∏i:Fin 4,e (((V (((Green93.monicPoly fun j=> (a j:ℕ)).map (𝒬 (ZMod (p4 i)))-C i)*B i) (D i)).val:ℝ)/ (p4 i:ℝ)):=by
        intro B
        simp only [a4,e,Ğ,𝒪,ĩ]
      simp_rw [fJ]
      rw [𝖌]
      refine (𝓱 (fun p _ i=>p i (𝒡 i)) ?_ ?_ ?_ ?_).symm
      · intro p hp;rw [𝒣];intro i;exact (𝕁.mp hp) i (𝒡 i)
      · intro p₁ _ p₂ _ h;funext i hi;exact congr_fun h i
      · intro B hB;refine ⟨fun i _=>B i,𝕁.mpr (fun i _=>𝒣.mp hB i),rfl⟩
      · intro p _
        exact 𝕿 𝒤 (fun i=>e (((V (((Green93.monicPoly fun j=> (a j:ℕ)).map (𝒬 (ZMod (p4 i)))-C i)*p i (𝒡 i)) (D i)).val:ℝ)/ (p4 i:ℝ)))
    rw [fE]
    have fP:∀i:Fin 4,
        (∑Bi∈ao (p4 i) (d i),
          e (((V (((Green93.monicPoly fun j=> (a j:ℕ)).map (𝒬 (ZMod (p4 i)))-C i)*Bi) (D i)).val:ℝ)/ (p4 i:ℝ)))=
        if D i∣ (Green93.monicPoly fun j=> (a j:ℕ)).map (𝒬 (ZMod (p4 i)))-C i
        then ((p4 i^d i:ℕ):ℂ) else 0:=by
      intro i
      rw [←fM i]
      exact es (fx i)
    simp_rw [fP]
    split_ifs with fv
    · have fH: (∏i:Fin 4,if D i∣ (Green93.monicPoly fun j=> (a j:ℕ)).map (𝒬 (ZMod (p4 i)))-C i
          then ((p4 i^d i:ℕ):ℂ) else 0)=(bs:ℂ):=by
        simp only [fv,↓reduceIte,bs,Complex.ofReal_prod,Complex.ofReal_pow,𝔸,𝕙]
      rw [fH,one_div_mul_cancel (ą.mpr fy.ne')]
    · push Not at fv
      obtain ⟨i₀,fN⟩:=fv
      rw [𝕺 (𝒡 i₀) (by simp [fN]),mul_zero]
  have fO: ((((a5 M n).filter fun a=>
      ∀i:Fin 4,D i∣ (Green93.monicPoly fun j=> (a j:ℕ)).map (𝒬 (ZMod (p4 i)))-C i).card:ℂ)/ (a0:ℂ))=
      (1/ (bs:ℂ))*∑B∈cp,
        (e (a4 (fun i=>-V (C i*B i) (D i)))*
          ((∑a∈a5 M n,
            e (a4 (fun i=>V ((Green93.monicPoly fun j=> (a j:ℕ)).map (𝒬 (ZMod (p4 i)))*B i) (D i))))/ (a0:ℂ))):=by
    have fF: ((((a5 M n).filter fun a=>
        ∀i:Fin 4,D i∣ (Green93.monicPoly fun j=> (a j:ℕ)).map (𝒬 (ZMod (p4 i)))-C i).card:ℂ))=
        ∑a∈a5 M n,
          (if ∀i:Fin 4,D i∣ (Green93.monicPoly fun j=> (a j:ℕ)).map (𝒬 (ZMod (p4 i)))-C i
           then (1:ℂ) else 0):=by
      rw [Finset.sum_ite,𝒼,ď,add_zero,nsmul_eq_mul,mul_one]
    rw [fF]
    simp_rw [fQ]
    rw [←𝒪,𝓳,mul_div_assoc,𝔔]
    congr 1
    apply 𝒠 rfl
    intro B _
    rw [←mul_div_assoc,𝒪]
    congr 1
    apply 𝒠 rfl
    intro a _
    have fI: (fun i:Fin 4=>
        V (((Green93.monicPoly fun j=> (a j:ℕ)).map (𝒬 (ZMod (p4 i)))-C i)*B i) (D i))=
        fun i=> (-V (C i*B i) (D i))+
          V ((Green93.monicPoly fun j=> (a j:ℕ)).map (𝒬 (ZMod (p4 i)))*B i) (D i):=by
      ext i
      rw [sub_mul,sub_eq_add_neg,bc _ _ _ (fx i),add_comm]
      congr 1
      have fR:-(C i*B i)=Polynomial.C (-1:ZMod (p4 i))* (C i*B i):=by simp
      rw [fR,ch];ring
    rw [fI,bF]
  have fG: (a5 M n).card=a0:=by
    have h1:=cE (M:=M) hn (fun _ _=> (1:ℂ))
    simp only [𝔟,𝒼,nsmul_eq_mul,mul_one,
      cA,𝓅,𝓈,𝓑,𝓡 (𝒡 _)] at h1
    have h2: ((a5 M n).card:ℂ)=((M* (M+1)^ (n-1):ℕ):ℂ):=by
      simpa [𝔾,𝕙] using h1
    exact_mod_cast h2
  let eS: (i:Fin 4)→ (ZMod (p4 i))[X]:=fun _=>0
  have fC:eS∈cp:=by
    rw [𝒣]
    intro i;rw [aG];exact ⟨Or.inl rfl,fun _=>rfl⟩
  have fB:
      e (a4 (fun i=>-V (C i*eS i) (D i)))*
        ((∑a∈a5 M n,
          e (a4 (fun i=>V ((Green93.monicPoly fun j=> (a j:ℕ)).map (𝒬 (ZMod (p4 i)))*eS i) (D i))))/ (a0:ℂ))=1:=by
    simp only [eS,mul_zero,cL,neg_zero,a4,Ĺ,𝔛,
      zero_div,ď,bm,one_mul,𝒼,nsmul_eq_mul,mul_one,fG]
    exact div_self (ą.mpr fK.ne')
  have fA:cp.erase eS=cp.filter (fun B=>∃i,B i≠0):=by
    ext B
    simp only [𝓗,𝒜,eS]
    constructor
    · rintro ⟨fS,fw⟩
      refine ⟨fw, ?_⟩
      by_contra fv;push Not at fv
      exact fS (funext fv)
    · rintro ⟨fw,⟨i,hi⟩⟩
      exact ⟨fun h=>hi (congr_fun h i),fw⟩
  have fL: ((((a5 M n).filter fun a=>
      ∀i:Fin 4,D i∣ (Green93.monicPoly fun j=> (a j:ℕ)).map (𝒬 (ZMod (p4 i)))-C i).card:ℂ)/ (a0:ℂ))-
      (1/ (bs:ℂ))=
      (1/ (bs:ℂ))*∑B∈cp.filter (fun B=>∃i,B i≠0),
        (e (a4 (fun i=>-V (C i*B i) (D i)))*
          ((∑a∈a5 M n,
            e (a4 (fun i=>V ((Green93.monicPoly fun j=> (a j:ℕ)).map (𝒬 (ZMod (p4 i)))*B i) (D i))))/ (a0:ℂ))):=by
    rw [fO,←𝕶 _ _ fC,fB,fA]
    ring
  have fD: ‖((((a5 M n).filter fun a=>
      ∀i:Fin 4,D i∣ (Green93.monicPoly fun j=> (a j:ℕ)).map (𝒬 (ZMod (p4 i)))-C i).card:ℂ)/ (a0:ℂ))-
      (1/ (bs:ℂ))‖ =
      |((((a5 M n).filter fun a=>
        ∀i:Fin 4,D i∣ (Green93.monicPoly fun j=> (a j:ℕ)).map (𝒬 (ZMod (p4 i)))-C i).card:ℝ)/ (a0:ℝ))-
        1/bs| :=by
    have hcast: ((((a5 M n).filter fun a=>
        ∀i:Fin 4,D i∣ (Green93.monicPoly fun j=> (a j:ℕ)).map (𝒬 (ZMod (p4 i)))-C i).card:ℂ)/ (a0:ℂ))-
        (1/ (bs:ℂ))=
        ((((((a5 M n).filter fun a=>
          ∀i:Fin 4,D i∣ (Green93.monicPoly fun j=> (a j:ℕ)).map (𝒬 (ZMod (p4 i)))-C i).card:ℝ)/ (a0:ℝ))-
          1/bs:ℝ):ℂ):=by
      simp only [Complex.ofReal_sub,ğ,𝔸,Complex.ofReal_one]
    rw [hcast,ġ,İ]
  rw [←fD,fL,norm_mul,norm_div,norm_one,ġ,İ,abs_of_pos fy]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc ‖∑B∈cp.filter (fun B=>∃i,B i≠0),_‖
      ≤∑B∈cp.filter (fun B=>∃i,B i≠0),
          ‖e (a4 (fun i=>-V (C i*B i) (D i)))*
            ((∑a∈a5 M n,
              e (a4 (fun i=>V ((Green93.monicPoly fun j=> (a j:ℕ)).map (𝒬 (ZMod (p4 i)))*B i) (D i))))/ (a0:ℂ))‖ :=
        norm_sum_le _ _
    _≤∑B∈cp.filter (fun B=>∃i,B i≠0),ah M n B D:=by
        apply 𝒥
        intro B _
        rw [norm_mul,aX,one_mul]
        exact dc hM hn B D fx
noncomputable def a6 (p d:ℕ) [Fact p.Prime]:Finset (ZMod p)[X]:=
  (av p d).filter (fun D=>D.coeff 0≠0)
noncomputable def a3 (p:ℕ) [Fact p.Prime] (H: (ZMod p)[X]):Finset (ZMod p)[X]:=
  (ao p H.natDegree).filter (fun G=>IsCoprime G H)
lemma al {p d:ℕ} [Fact p.Prime] {f: (ZMod p)[X]}:
    f∈av p d↔f.Monic∧f.natDegree=d:=by
  constructor
  · intro hf
    rcases 𝒳.mp hf with ⟨r,hr,rfl⟩
    rw [aG] at hr
    have a0:r.degree< (d:WithBot ℕ):=by
      by_cases cp:r=0
      · rw [cp,𝖘];exact WithBot.bot_lt_coe d
      · rcases hr.1 with h0 | bs
        · exact absurd h0 cp
        · rw [𝓢 cp]
          exact WithBot.coe_lt_coe.mpr bs
    have fv:r.degree< (X^d: (ZMod p)[X]).degree:=by
      rwa [𝔗]
    constructor
    · exact Polynomial.monic_X_pow_add a0
    · rw [𝕚 fv,𝔑]
  · rintro ⟨hm,a0⟩
    refine 𝒳.mpr ⟨f-X^d, ?_,add_sub_cancel _ _⟩
    rw [aG]
    constructor
    · by_cases h0:f-X^d=0
      · exact Or.inl h0
      · right
        have bs: (f-X^d).natDegree<d:=by
          apply lt_of_le_of_ne
          · exact le_trans (𝕂 f (X^d)) (by simp [a0])
          · intro heq
            have eS:=𝓯.mpr h0
            rw [Polynomial.leadingCoeff,heq,Polynomial.coeff_sub,←a0,hm.coeff_natDegree,
              a0,Polynomial.coeff_X_pow_self,sub_self] at eS
            exact eS rfl
        exact bs
    · intro hd
      subst hd
      have fw:f=1:=𝓪 hm a0
      simp [fw]
lemma d0 {p d:ℕ} [Fact p.Prime]: (av p d).card=p^d:=by
  rw [av,𝓵 _ (add_right_injective _),cj]
noncomputable def a7 {p:ℕ} [Fact p.Prime] (B D: (ZMod p)[X]): (ZMod p)[X]:=
  C (EuclideanDomain.gcd B D).leadingCoeff⁻¹*EuclideanDomain.gcd B D
lemma bC {p:ℕ} [Fact p.Prime] (B: (ZMod p)[X]) {D: (ZMod p)[X]} (hD:D.Monic):
    (a7 B D).Monic:=by
  have cp:EuclideanDomain.gcd B D≠0:=by
    intro h0
    have a0:EuclideanDomain.gcd B D∣D:=EuclideanDomain.gcd_dvd_right B D
    rw [h0,zero_dvd_iff] at a0
    exact hD.ne_zero a0
  have bs: (EuclideanDomain.gcd B D).leadingCoeff≠0:=𝓯.mpr cp
  unfold a7
  rw [Polynomial.Monic,𝓍,Polynomial.leadingCoeff_C,inv_mul_cancel₀ bs]
lemma b9 {p:ℕ} [Fact p.Prime] (B D: (ZMod p)[X]):a7 B D∣B:=by
  have h1:EuclideanDomain.gcd B D∣B:=EuclideanDomain.gcd_dvd_left B D
  rcases h1 with ⟨q,hq⟩
  by_cases a0:EuclideanDomain.gcd B D=0
  · simp [a7,a0] at hq⊢;exact hq
  · have bs: (EuclideanDomain.gcd B D).leadingCoeff≠0:=𝓯.mpr a0
    refine ⟨C (EuclideanDomain.gcd B D).leadingCoeff*q, ?_⟩
    unfold a7
    calc B=EuclideanDomain.gcd B D*q:=hq
      _=(C (EuclideanDomain.gcd B D).leadingCoeff⁻¹*EuclideanDomain.gcd B D)*
            (C (EuclideanDomain.gcd B D).leadingCoeff*q):=by
          rw [←mul_assoc,mul_assoc (C _),mul_comm (EuclideanDomain.gcd B D) (C _),←mul_assoc,←map_mul,
            inv_mul_cancel₀ bs,map_one,one_mul]
lemma bx {p:ℕ} [Fact p.Prime] (B D: (ZMod p)[X]):a7 B D∣D:=by
  have h1:EuclideanDomain.gcd B D∣D:=EuclideanDomain.gcd_dvd_right B D
  rcases h1 with ⟨q,hq⟩
  by_cases a0:EuclideanDomain.gcd B D=0
  · simp [a7,a0] at hq⊢;exact hq
  · have bs: (EuclideanDomain.gcd B D).leadingCoeff≠0:=𝓯.mpr a0
    refine ⟨C (EuclideanDomain.gcd B D).leadingCoeff*q, ?_⟩
    unfold a7
    calc D=EuclideanDomain.gcd B D*q:=hq
      _=(C (EuclideanDomain.gcd B D).leadingCoeff⁻¹*EuclideanDomain.gcd B D)*
            (C (EuclideanDomain.gcd B D).leadingCoeff*q):=by
          rw [←mul_assoc,mul_assoc (C _),mul_comm (EuclideanDomain.gcd B D) (C _),←mul_assoc,←map_mul,
            inv_mul_cancel₀ bs,map_one,one_mul]
lemma dX {p:ℕ} [Fact p.Prime] (B: (ZMod p)[X]) {D: (ZMod p)[X]} (hD:D.Monic):
    IsCoprime (B/ₘ a7 B D) (D/ₘ a7 B D):=by
  set K:=a7 B D
  have bs:K.Monic:=bC B hD
  have fv:K* (B/ₘ K)=B:=by
    have a0:B%ₘ K=0:=(𝓐 bs).mpr (b9 B D)
    have h:=𝓆 B K
    rwa [a0,zero_add] at h
  have fw:K* (D/ₘ K)=D:=by
    have a0:D%ₘ K=0:=(𝓐 bs).mpr (bx B D)
    have h:=𝓆 D K
    rwa [a0,zero_add] at h
  have cp:EuclideanDomain.gcd B D≠0:=by
    intro h0;have :=EuclideanDomain.gcd_dvd_right B D;rw [h0,zero_dvd_iff] at this;exact hD.ne_zero this
  have fx: (EuclideanDomain.gcd B D).leadingCoeff≠0:=𝓯.mpr cp
  have eS:=EuclideanDomain.gcd_eq_gcd_ab B D
  refine ⟨C (EuclideanDomain.gcd B D).leadingCoeff⁻¹*EuclideanDomain.gcdA B D,
    C (EuclideanDomain.gcd B D).leadingCoeff⁻¹*EuclideanDomain.gcdB B D, ?_⟩
  apply mul_left_cancel₀ bs.ne_zero
  rw [mul_one,mul_add]
  have h1:K* (C (EuclideanDomain.gcd B D).leadingCoeff⁻¹*EuclideanDomain.gcdA B D* (B/ₘ K))=
      C (EuclideanDomain.gcd B D).leadingCoeff⁻¹* (B*EuclideanDomain.gcdA B D):=by
    calc K* (C (EuclideanDomain.gcd B D).leadingCoeff⁻¹*EuclideanDomain.gcdA B D* (B/ₘ K))
        =C (EuclideanDomain.gcd B D).leadingCoeff⁻¹* ((K* (B/ₘ K))*EuclideanDomain.gcdA B D):=by ring
      _=C (EuclideanDomain.gcd B D).leadingCoeff⁻¹* (B*EuclideanDomain.gcdA B D):=by rw [fv]
  have h2:K* (C (EuclideanDomain.gcd B D).leadingCoeff⁻¹*EuclideanDomain.gcdB B D* (D/ₘ K))=
      C (EuclideanDomain.gcd B D).leadingCoeff⁻¹* (D*EuclideanDomain.gcdB B D):=by
    calc K* (C (EuclideanDomain.gcd B D).leadingCoeff⁻¹*EuclideanDomain.gcdB B D* (D/ₘ K))
        =C (EuclideanDomain.gcd B D).leadingCoeff⁻¹* ((K* (D/ₘ K))*EuclideanDomain.gcdB B D):=by ring
      _=C (EuclideanDomain.gcd B D).leadingCoeff⁻¹* (D*EuclideanDomain.gcdB B D):=by rw [fw]
  rw [h1,h2,←mul_add,←eS]
  rfl
noncomputable def aK (M n:ℕ) (ℓ:Fin 4→ℕ):ℝ:=
  (1/∏i:Fin 4,((p4 i:ℝ)^ (ℓ i)))*
    ∑H∈𝒢 (fun i:Fin 4=>a6 (p4 i) (ℓ i)),
      ∑G∈𝒢 (fun i:Fin 4=>a3 (p4 i) (H i)),
        ah M n G H
lemma b4 {p:ℕ} [Fact p.Prime] {K A: (ZMod p)[X]}
    (hK:K.Monic) (a0:K∣A):K* (A/ₘ K)=A:=by
  have bs:A%ₘ K=0:=(𝓐 hK).mpr a0
  have h:=𝓆 A K
  rwa [bs,zero_add] at h
private lemma eX {M n:ℕ} (hM:1≤M) (hn:1≤n) (m:ℕ):
    (∑d:Fin 4→Fin (m+1),∑c: (i:Fin 4)→Fin (d i:ℕ)→Fin (p4 i),
      let D: (i:Fin 4)→ (ZMod (p4 i))[X]:=fun i=>
        (X: (ZMod (p4 i))[X])^ (d i:ℕ)+
          ∑j:Fin (d i:ℕ),C ((c i j:ℕ):ZMod (p4 i))* (X: (ZMod (p4 i))[X])^ (j:ℕ)
      if ∀i,(D i).coeff 0≠0 then
        ⨆e: (i:Fin 4)→Fin (d i:ℕ)→Fin (p4 i),
          |(((𝒤:Finset (Fin n→Fin (M+1))).filter fun a=>
              (Green93.monicPoly fun j=> (a j:ℕ)).coeff 0≠0∧
              ∀i,D i∣ (Green93.monicPoly fun j=> (a j:ℕ)).map (𝒬 (ZMod (p4 i)))-
                ∑j:Fin (d i:ℕ),C ((e i j:ℕ):ZMod (p4 i))*X^ (j:ℕ)).card:ℝ)/
              ((M* (M+1)^ (n-1):ℕ):ℝ)-
            1/∏i,((p4 i:ℝ)^ (d i:ℕ))|
      else 0)≤
    ∑d∈𝒢 (fun _:Fin 4=>𝒦 (m+1)),
      (1/∏i:Fin 4,((p4 i:ℝ)^ (d i)))*
        ∑D∈𝒢 (fun i:Fin 4=>a6 (p4 i) (d i)),
          ∑B∈ (𝒢 (fun i:Fin 4=>ao (p4 i) (d i))).filter (fun B=>∃i,B i≠0),
            ah M n B D:=by
  have eS:∀f: (Fin 4→ℕ)→ℝ,
      (∑d:Fin 4→Fin (m+1),f (fun i=> (d i:ℕ)))=
      ∑d∈𝒢 (fun _:Fin 4=>𝒦 (m+1)),f d:=by
    intro f
    refine 𝓱 (fun d _ i=> (d i:ℕ)) ?_ ?_ ?_ ?_
    · intro d _;rw [𝒣];intro i;exact 𝒸.mpr (d i).2
    · intro d₁ _ d₂ _ h;ext i;exact congr_fun h i
    · intro d hd
      refine ⟨fun i=> ⟨d i,𝒸.mp (𝒣.mp hd i)⟩,𝒡 _,rfl⟩
    · intro d _;rfl
  rw [←eS]
  apply 𝒥
  intro d _
  have fv:∀c: (i:Fin 4)→Fin (d i:ℕ)→Fin (p4 i),
      let D: (i:Fin 4)→ (ZMod (p4 i))[X]:=fun i=>
        (X: (ZMod (p4 i))[X])^ (d i:ℕ)+
          ∑j:Fin (d i:ℕ),C ((c i j:ℕ):ZMod (p4 i))* (X: (ZMod (p4 i))[X])^ (j:ℕ)
      (if ∀i,(D i).coeff 0≠0 then
        ⨆e: (i:Fin 4)→Fin (d i:ℕ)→Fin (p4 i),
          |(((𝒤:Finset (Fin n→Fin (M+1))).filter fun a=>
              (Green93.monicPoly fun j=> (a j:ℕ)).coeff 0≠0∧
              ∀i,D i∣ (Green93.monicPoly fun j=> (a j:ℕ)).map (𝒬 (ZMod (p4 i)))-
                ∑j:Fin (d i:ℕ),C ((e i j:ℕ):ZMod (p4 i))*X^ (j:ℕ)).card:ℝ)/
              ((M* (M+1)^ (n-1):ℕ):ℝ)-
            1/∏i,((p4 i:ℝ)^ (d i:ℕ))|
      else 0)≤
      if ∀i,(D i).coeff 0≠0 then
        (1/∏i:Fin 4,((p4 i:ℝ)^ (d i:ℕ)))*
          ∑B∈ (𝒢 (fun i:Fin 4=>ao (p4 i) (d i:ℕ))).filter (fun B=>∃i,B i≠0),
            ah M n B D
      else 0:=by
    intro c
    dsimp only
    split_ifs with fC
    · apply ciSup_le
      intro e
      have bs:∀i:Fin 4,
          ((X: (ZMod (p4 i))[X])^ (d i:ℕ)+
            ∑j:Fin (d i:ℕ),C ((c i j:ℕ):ZMod (p4 i))*X^ (j:ℕ))∈av (p4 i) (d i:ℕ):=by
        intro i
        refine 𝒳.mpr ⟨_,𝒳.mpr ⟨c i,𝒡 _,rfl⟩,rfl⟩
      have fB:∀i,((X: (ZMod (p4 i))[X])^ (d i:ℕ)+
          ∑j:Fin (d i:ℕ),C ((c i j:ℕ):ZMod (p4 i))*X^ (j:ℕ)).Monic:=
        fun i=> (al.mp (bs i)).1
      have fw:∀i,((X: (ZMod (p4 i))[X])^ (d i:ℕ)+
          ∑j:Fin (d i:ℕ),C ((c i j:ℕ):ZMod (p4 i))*X^ (j:ℕ)).natDegree=(d i:ℕ):=
        fun i=> (al.mp (bs i)).2
      have fx: (𝒤.filter fun a:Fin n→Fin (M+1)=>
          (Green93.monicPoly fun j=> (a j:ℕ)).coeff 0≠0∧
          ∀i:Fin 4,((X: (ZMod (p4 i))[X])^ (d i:ℕ)+
              ∑j:Fin (d i:ℕ),C ((c i j:ℕ):ZMod (p4 i))*X^ (j:ℕ))∣
            (Green93.monicPoly fun j=> (a j:ℕ)).map (𝒬 (ZMod (p4 i)))-
              ∑j:Fin (d i:ℕ),C ((e i j:ℕ):ZMod (p4 i))*X^ (j:ℕ))=
          (a5 M n).filter fun a=>
            ∀i:Fin 4,((X: (ZMod (p4 i))[X])^ (d i:ℕ)+
              ∑j:Fin (d i:ℕ),C ((c i j:ℕ):ZMod (p4 i))*X^ (j:ℕ))∣
            (Green93.monicPoly fun j=> (a j:ℕ)).map (𝒬 (ZMod (p4 i)))-
              ∑j:Fin (d i:ℕ),C ((e i j:ℕ):ZMod (p4 i))*X^ (j:ℕ):=by
        ext a;simp [a5]
      rw [fx]
      exact d9 hM hn (fun i=> (d i:ℕ)) _ _ fB fw
    · exact le_rfl
  calc _≤∑c: (i:Fin 4)→Fin (d i:ℕ)→Fin (p4 i),
            let D: (i:Fin 4)→ (ZMod (p4 i))[X]:=fun i=>
              (X: (ZMod (p4 i))[X])^ (d i:ℕ)+
                ∑j:Fin (d i:ℕ),C ((c i j:ℕ):ZMod (p4 i))* (X: (ZMod (p4 i))[X])^ (j:ℕ)
            if ∀i,(D i).coeff 0≠0 then
              (1/∏i:Fin 4,((p4 i:ℝ)^ (d i:ℕ)))*
                ∑B∈ (𝒢 (fun i:Fin 4=>ao (p4 i) (d i:ℕ))).filter (fun B=>∃i,B i≠0),
                  ah M n B D
            else 0:=𝒥 (fun c _=>fv c)
    _=(1/∏i:Fin 4,((p4 i:ℝ)^ (d i:ℕ)))*
          ∑D∈𝒢 (fun i:Fin 4=>a6 (p4 i) (d i:ℕ)),
            ∑B∈ (𝒢 (fun i:Fin 4=>ao (p4 i) (d i:ℕ))).filter (fun B=>∃i,B i≠0),
              ah M n B D:=by
        rw [𝒪,←𝔢]
        refine 𝓱 (fun c _ i=>
            (X: (ZMod (p4 i))[X])^ (d i:ℕ)+
              ∑j:Fin (d i:ℕ),C ((c i j:ℕ):ZMod (p4 i))*X^ (j:ℕ)) ?_ ?_ ?_ ?_
        · intro c hc
          rw [𝒜] at hc
          rw [𝒣]
          intro i
          rw [a6,𝒜]
          exact ⟨𝒳.mpr ⟨_,𝒳.mpr ⟨c i,𝒡 _,rfl⟩,rfl⟩,hc.2 i⟩
        · intro c₁ _ c₂ _ h
          ext i j
          have hi:=congr_fun h i
          have fA:=add_left_cancel hi
          have a0:=congr_arg (fun f=>f.coeff j.1) fA
          simp only [𝔡,𝔰,𝔯,mul_ite,mul_one,mul_zero] at a0
          rw [𝒶 j,𝒶 j] at a0
          · simp only [↓reduceIte] at a0
            have cp:=congr_arg ĸ a0
            simp only [Į,𝕄 (c₁ i j).2,𝕄 (c₂ i j).2] at cp
            exact cp
          · intro k _ hk;simp [show j.1≠k.1 from fun h'=>hk (Fin.ext h'.symm)]
          · intro h';exact absurd (𝒡 j) h'
          · intro k _ hk;simp [show j.1≠k.1 from fun h'=>hk (Fin.ext h'.symm)]
          · intro h';exact absurd (𝒡 j) h'
        · intro D hD
          rw [𝒣] at hD
          have hex:∀i:Fin 4,∃ci:Fin (d i:ℕ)→Fin (p4 i),
              (X: (ZMod (p4 i))[X])^ (d i:ℕ)+
                ∑j:Fin (d i:ℕ),C ((ci j:ℕ):ZMod (p4 i))*X^ (j:ℕ)=D i:=by
            intro i
            have hm:=(𝒜.mp (hD i)).1
            rcases 𝒳.mp hm with ⟨r,hr,fy⟩
            rcases 𝒳.mp hr with ⟨ci,_,rfl⟩
            exact ⟨ci,fy⟩
          choose c hc using hex
          refine ⟨c,𝒜.mpr ⟨𝒡 _,fun i=> ?_⟩,funext hc⟩
          dsimp only
          rw [hc i]
          exact (𝒜.mp (hD i)).2
        · intro c _;rfl
private noncomputable def bk (m:ℕ):Finset ((i:Fin 4)→ (ZMod (p4 i))[X]):=𝒢 (fun i:Fin 4=> (𝒦 (m+1)).biUnion (fun k=>av (p4 i) k))
private noncomputable def bj (m:ℕ):Finset ((i:Fin 4)→ (ZMod (p4 i))[X]):=
  (𝒢 (fun i:Fin 4=> (𝒦 (m+1)).biUnion (fun ℓ=>a6 (p4 i) ℓ))).filter
    (fun H=>∃i,1≤ (H i).natDegree)
private noncomputable def aQ (m:ℕ):
    Finset (((i:Fin 4)→ (ZMod (p4 i))[X])× ((i:Fin 4)→ (ZMod (p4 i))[X])):=
  ((𝒢 (fun i:Fin 4=> (𝒦 (m+1)).biUnion (fun d=>a6 (p4 i) d))).sigma
    (fun D=> (𝒢 (fun i:Fin 4=>ao (p4 i) (D i).natDegree)).filter (fun B=>∃i,B i≠0))).image
    (fun p=> (p.1,p.2))
private noncomputable def bl (m:ℕ):
    Finset (((i:Fin 4)→ (ZMod (p4 i))[X])× ((i:Fin 4)→ (ZMod (p4 i))[X])× ((i:Fin 4)→ (ZMod (p4 i))[X])):=
  bk m×ˢ ((bj m).sigma (fun H=>𝒢 (fun i=>a3 (p4 i) (H i)))).image (fun p=> (p.1,p.2))
private lemma eO (M n m:ℕ):
    (∑d∈𝒢 (fun _:Fin 4=>𝒦 (m+1)),
      (1/∏i:Fin 4,((p4 i:ℝ)^ (d i)))*
        ∑D∈𝒢 (fun i:Fin 4=>a6 (p4 i) (d i)),
          ∑B∈ (𝒢 (fun i:Fin 4=>ao (p4 i) (d i))).filter (fun B=>∃i,B i≠0),
            ah M n B D)=
    ∑p∈aQ m,(1/∏i:Fin 4,((p4 i:ℝ)^ (p.1 i).natDegree))*ah M n p.2 p.1:=by
  unfold aQ
  rw [𝓾 (by intro a _ b _ h;exact Sigma.ext (congr_arg Prod.fst h) (heq_of_eq (congr_arg Prod.snd h))),𝕣]
  have fw:𝒢 (fun i:Fin 4=> (𝒦 (m+1)).biUnion (fun d=>a6 (p4 i) d))=
      (𝒢 (fun _:Fin 4=>𝒦 (m+1))).biUnion
        (fun d=>𝒢 (fun i:Fin 4=>a6 (p4 i) (d i))):=by
    ext D
    simp only [𝒣,𝓠]
    constructor
    · intro h
      refine ⟨fun i=> (D i).natDegree, ?_, ?_⟩
      · intro i
        dsimp only
        obtain ⟨d,hd,a0⟩:=h i
        have bs:=(al.mp (𝒜.mp a0).1).2
        rw [bs];exact hd
      · intro i
        dsimp only
        obtain ⟨d,_,a0⟩:=h i
        have bs:=(al.mp (𝒜.mp a0).1).2
        rw [bs];exact a0
    · rintro ⟨d,hd,a0⟩ i
      exact ⟨d i,hd i,a0 i⟩
  rw [fw,𝓽]
  · apply 𝒠 rfl
    intro d _
    rw [𝒪]
    apply 𝒠 rfl
    intro D hD
    have cp:∀i,(D i).natDegree=d i:=fun i=>
      (al.mp (𝒜.mp (𝒣.mp hD i)).1).2
    rw [𝒪]
    simp_rw [cp]
  · intro d₁ _ d₂ _ fx
    change Disjoint _ _
    rw [𝓖]
    intro D eS fv
    apply fx;ext i
    have h1:=(al.mp (𝒜.mp (𝒣.mp eS i)).1).2
    have h2:=(al.mp (𝒜.mp (𝒣.mp fv i)).1).2
    exact h1.symm.trans h2
private lemma eP (M n m:ℕ):
    ((m+1:ℝ)^4)*
      ∑ℓ∈ (𝒢 (fun _:Fin 4=>𝒦 (m+1))).filter (fun ℓ=>∃i,1≤ℓ i),
        aK M n ℓ=
    ∑t∈bl m,
      (1/∏i:Fin 4,((p4 i:ℝ)^ (t.1 i).natDegree))*
        ((1/∏i:Fin 4,((p4 i:ℝ)^ (t.2.1 i).natDegree))*ah M n t.2.2 t.2.1):=by
  unfold bl
  rw [Finset.sum_product]
  have fA:∑K∈bk m,(1/∏i:Fin 4,((p4 i:ℝ)^ (K i).natDegree))=((m+1:ℝ)^4):=by
    have fD:∑K∈bk m,(1/∏i:Fin 4,((p4 i:ℝ)^ (K i).natDegree))=
        ∏i:Fin 4,∑Ki∈ (𝒦 (m+1)).biUnion (fun k=>av (p4 i) k),
          (1/ ((p4 i:ℝ)^Ki.natDegree)):=by
      have h1:∀K: (i:Fin 4)→ (ZMod (p4 i))[X],
          (1/∏i:Fin 4,((p4 i:ℝ)^ (K i).natDegree))=
          ∏i:Fin 4,(1/ ((p4 i:ℝ)^ (K i).natDegree)):=fun K=>by
        rw [one_div,←𝔀];simp only [one_div]
      simp_rw [h1]
      rw [𝖌]
      refine (𝓱 (fun p _ i=>p i (𝒡 i)) ?_ ?_ ?_ ?_).symm
      · intro p hp;rw [bk,𝒣];intro i;exact (𝕁.mp hp) i (𝒡 i)
      · intro p₁ _ p₂ _ h;funext i hi;exact congr_fun h i
      · intro K hK;refine ⟨fun i _=>K i,𝕁.mpr (fun i _=>𝒣.mp hK i),rfl⟩
      · intro p _
        exact 𝕿 𝒤 (fun i=> (1/ ((p4 i:ℝ)^ (p i (𝒡 i)).natDegree)))
    rw [fD]
    have cp:∀i:Fin 4,
        (∑Ki∈ (𝒦 (m+1)).biUnion (fun k=>av (p4 i) k),(1/ ((p4 i:ℝ)^Ki.natDegree)))=(m+1:ℝ):=by
      intro i
      rw [𝓽]
      · calc ∑k∈𝒦 (m+1),∑Ki∈av (p4 i) k,(1/ ((p4 i:ℝ)^Ki.natDegree))
            =∑k∈𝒦 (m+1),∑_Ki∈av (p4 i) k,(1/ ((p4 i:ℝ)^k)):=by
              apply 𝒠 rfl;intro k _
              apply 𝒠 rfl;intro Ki fF
              rw [(al.mp fF).2]
          _=∑k∈𝒦 (m+1),(1:ℝ):=by
              apply 𝒠 rfl;intro k _
              have fE: ((p4 i:ℝ)^k)≠0:=pow_ne_zero k (𝕅.mpr (b0 i).ne')
              rw [𝒼,d0,nsmul_eq_mul,𝕙,mul_one_div_cancel fE]
          _=(m+1:ℝ):=by simp
      · intro k₁ _ k₂ _ bs
        change Disjoint _ _
        rw [𝓖]
        intro f fB fC
        exact bs ((al.mp fB).2.symm.trans (al.mp fC).2)
    simp only [cp,𝓑,𝓅,𝓈]
  have eS:∑p∈ ((bj m).sigma (fun H=>𝒢 (fun i=>a3 (p4 i) (H i)))).image (fun p=> (p.1,p.2)),
        ((1/∏i:Fin 4,((p4 i:ℝ)^ (p.1 i).natDegree))*ah M n p.2 p.1)=
      ∑ℓ∈ (𝒢 (fun _:Fin 4=>𝒦 (m+1))).filter (fun ℓ=>∃i,1≤ℓ i),
        aK M n ℓ:=by
    rw [𝓾 (by intro a _ b _ h;exact Sigma.ext (congr_arg Prod.fst h) (heq_of_eq (congr_arg Prod.snd h))),𝕣]
    have fv:bj m=
        ((𝒢 (fun _:Fin 4=>𝒦 (m+1))).filter (fun ℓ=>∃i,1≤ℓ i)).biUnion
          (fun ℓ=>𝒢 (fun i:Fin 4=>a6 (p4 i) (ℓ i))):=by
      ext H
      simp only [bj,𝒜,𝒣,𝓠]
      constructor
      · rintro ⟨hH,a0⟩
        refine ⟨fun i=> (H i).natDegree,⟨?_,a0⟩, ?_⟩
        · intro i;dsimp only;obtain ⟨ℓ,hℓ,hHℓ⟩:=hH i;rw [(al.mp (𝒜.mp hHℓ).1).2];exact hℓ
        · intro i;dsimp only;obtain ⟨ℓ,_,hHℓ⟩:=hH i;rw [(al.mp (𝒜.mp hHℓ).1).2];exact hHℓ
      · rintro ⟨ℓ,⟨hℓ,a0⟩,hHℓ⟩
        refine ⟨fun i=> ⟨ℓ i,hℓ i,hHℓ i⟩, ?_⟩
        obtain ⟨i,hi⟩:=a0
        exact ⟨i,by rw [(al.mp (𝒜.mp (hHℓ i)).1).2];exact hi⟩
    rw [fv,𝓽]
    · apply 𝒠 rfl
      intro ℓ _
      unfold aK
      rw [𝒪]
      apply 𝒠 rfl
      intro H hH
      have fw:∀i,(H i).natDegree=ℓ i:=fun i=>
        (al.mp (𝒜.mp (𝒣.mp hH i)).1).2
      rw [𝒪]
      simp_rw [fw]
    · intro ℓ₁ _ ℓ₂ _ bs
      change Disjoint _ _
      rw [𝓖]
      intro H fx fy
      apply bs;ext i
      have h1:=(al.mp (𝒜.mp (𝒣.mp fx i)).1).2
      have h2:=(al.mp (𝒜.mp (𝒣.mp fy i)).1).2
      exact h1.symm.trans h2
  simp_rw [←𝒪]
  rw [eS,←𝕓,fA]
private noncomputable def aB
    (p: (((i:Fin 4)→ (ZMod (p4 i))[X])× ((i:Fin 4)→ (ZMod (p4 i))[X]))):
    (((i:Fin 4)→ (ZMod (p4 i))[X])× ((i:Fin 4)→ (ZMod (p4 i))[X])× ((i:Fin 4)→ (ZMod (p4 i))[X])):=
  (fun i=>a7 (p.2 i) (p.1 i),
   fun i=>p.1 i/ₘ a7 (p.2 i) (p.1 i),
   fun i=>p.2 i/ₘ a7 (p.2 i) (p.1 i))
private lemma eZ (m:ℕ):∀p∈aQ m,aB p∈bl m:=by
  intro p hp
  rcases 𝒳.mp hp with ⟨⟨D,B⟩,fH,rfl⟩
  dsimp only at *
  rw [𝓜] at fH
  obtain ⟨hD,hB⟩:=fH
  rw [𝒣] at hD
  rw [𝒜,𝒣] at hB
  obtain ⟨fD,⟨i₀,fE⟩⟩:=hB
  have a0:∀i,(D i).Monic∧ (D i).natDegree≤ m∧ (D i).coeff 0≠0:=by
    intro i
    obtain ⟨d,hd,fy⟩:=𝓠.mp (hD i)
    rw [a6,𝒜] at fy
    have hm:=al.mp fy.1
    exact ⟨hm.1,by rw [hm.2];exact 𝓴.mp (𝒸.mp hd),fy.2⟩
  have bs:∀i,(a7 (B i) (D i)).Monic:=fun i=>bC (B i) (a0 i).1
  have cp:∀i,a7 (B i) (D i)* (D i/ₘ a7 (B i) (D i))=D i:=
    fun i=>b4 (bs i) (bx (B i) (D i))
  have fN:∀i,a7 (B i) (D i)* (B i/ₘ a7 (B i) (D i))=B i:=
    fun i=>b4 (bs i) (b9 (B i) (D i))
  have eS:∀i,(D i/ₘ a7 (B i) (D i)).Monic:=by
    intro i
    have fI:=(a0 i).1.leadingCoeff
    rw [←cp i,𝓍,(bs i).leadingCoeff,one_mul] at fI
    exact fI
  have fv:∀i,(a7 (B i) (D i)).natDegree+ (D i/ₘ a7 (B i) (D i)).natDegree=(D i).natDegree:=by
    intro i
    rw [←𝒲 (bs i).ne_zero (eS i).ne_zero,cp i]
  rw [bl,𝒱]
  refine ⟨?_, ?_⟩
  · rw [bk,𝒣]
    intro i
    rw [𝓠]
    refine ⟨(a7 (B i) (D i)).natDegree,𝒸.mpr (by have :=fv i;have :=(a0 i).2.1;omega), ?_⟩
    exact al.mpr ⟨bs i,rfl⟩
  · refine 𝒳.mpr ⟨⟨fun i=>D i/ₘ a7 (B i) (D i),fun i=>B i/ₘ a7 (B i) (D i)⟩, ?_,rfl⟩
    rw [𝓜]
    dsimp only
    refine ⟨?_, ?_⟩
    · rw [bj,𝒜,𝒣]
      refine ⟨fun i=> ?_, ?_⟩
      · rw [𝓠]
        refine ⟨(D i/ₘ a7 (B i) (D i)).natDegree,
          𝒸.mpr (by have :=fv i;have :=(a0 i).2.1;omega), ?_⟩
        rw [a6,𝒜]
        refine ⟨al.mpr ⟨eS i,rfl⟩, ?_⟩
        intro fO
        apply (a0 i).2.2
        rw [←cp i,𝓊,fO,mul_zero]
      · refine ⟨i₀, ?_⟩
        by_contra h0;push Not at h0
        have fK: (D i₀/ₘ a7 (B i₀) (D i₀)).natDegree=0:=by omega
        have fB:D i₀/ₘ a7 (B i₀) (D i₀)=1:=𝓪 (eS i₀) fK
        have fC:a7 (B i₀) (D i₀)=D i₀:=by simpa [fB] using cp i₀
        have fw:D i₀∣B i₀:=fC▸b9 (B i₀) (D i₀)
        have fF: (B i₀).natDegree< (D i₀).natDegree:=(aG.mp (fD i₀)).1.resolve_left fE
        have fJ: (D i₀).natDegree≤ (B i₀).natDegree:=𝒷 fw fE
        omega
    · rw [𝒣]
      intro i
      rw [a3,𝒜]
      refine ⟨?_,dX (B i) (a0 i).1⟩
      rw [aG]
      have fG:=aG.mp (fD i)
      constructor
      · by_cases fA:B i/ₘ a7 (B i) (D i)=0
        · exact Or.inl fA
        · right
          have fL:B i≠0:=by intro h0;apply fA;rw [h0,𝖇]
          have fF: (B i).natDegree< (D i).natDegree:=fG.1.resolve_left fL
          have fP: (a7 (B i) (D i)).natDegree+ (B i/ₘ a7 (B i) (D i)).natDegree=(B i).natDegree:=by
            rw [←𝒲 (bs i).ne_zero fA,fN i]
          have fQ:=fv i
          omega
      · intro fM
        have fB:D i/ₘ a7 (B i) (D i)=1:=𝓪 (eS i) fM
        have fC:a7 (B i) (D i)=D i:=by simpa [fB] using cp i
        have fw:D i∣B i:=fC▸b9 (B i) (D i)
        by_cases fx:B i=0
        · rw [fx,𝖇]
        · exfalso
          have fF: (B i).natDegree< (D i).natDegree:=fG.1.resolve_left fx
          have fJ: (D i).natDegree≤ (B i).natDegree:=𝒷 fw fx
          omega
private lemma eY (m:ℕ):𝕼 aB (aQ m):=by
  intro p₁ hp₁ p₂ hp₂ bs
  have hrec:∀p∈aQ m,∀i,(aB p).1 i* (aB p).2.1 i=p.1 i∧ (aB p).1 i* (aB p).2.2 i=p.2 i:=by
    intro p hp i
    rcases 𝒳.mp hp with ⟨⟨D,B⟩,a0,rfl⟩
    rw [𝓜,𝒣] at a0
    obtain ⟨d,_,eS⟩:=𝓠.mp (a0.1 i)
    have fv:=(al.mp (𝒜.mp eS).1).1
    have cp:=bC (B i) fv
    exact ⟨b4 cp (bx (B i) (D i)),
           b4 cp (b9 (B i) (D i))⟩
  ext i
  · rw [← (hrec p₁ hp₁ i).1,← (hrec p₂ hp₂ i).1,bs]
  · rw [← (hrec p₁ hp₁ i).2,← (hrec p₂ hp₂ i).2,bs]
private lemma f0 (M n m:ℕ):∀p∈aQ m,
  (1/∏i:Fin 4,((p4 i:ℝ)^ (p.1 i).natDegree))*ah M n p.2 p.1=
  (1/∏i:Fin 4,((p4 i:ℝ)^ ((aB p).1 i).natDegree))*
    ((1/∏i:Fin 4,((p4 i:ℝ)^ ((aB p).2.1 i).natDegree))*ah M n (aB p).2.2 (aB p).2.1):=by
  intro p hp
  rcases 𝒳.mp hp with ⟨⟨D,B⟩,cp,rfl⟩
  rw [𝓜,𝒣] at cp
  have eS:∀i,(D i).Monic:=fun i=>by
    obtain ⟨d,_,fA⟩:=𝓠.mp (cp.1 i)
    exact (al.mp (𝒜.mp fA).1).1
  have a0:∀i,(a7 (B i) (D i)).Monic:=fun i=>bC (B i) (eS i)
  have bs:∀i,a7 (B i) (D i)* (D i/ₘ a7 (B i) (D i))=D i:=
    fun i=>b4 (a0 i) (bx (B i) (D i))
  have fB:∀i,a7 (B i) (D i)* (B i/ₘ a7 (B i) (D i))=B i:=
    fun i=>b4 (a0 i) (b9 (B i) (D i))
  have fv:∀i,(D i/ₘ a7 (B i) (D i)).Monic:=fun i=>by
    have fw:=(eS i).leadingCoeff
    rw [←bs i,𝓍,(a0 i).leadingCoeff,one_mul] at fw
    exact fw
  have fy:ah M n B D=ah M n (fun i=>B i/ₘ a7 (B i) (D i)) (fun i=>D i/ₘ a7 (B i) (D i)):=by
    have h:=e5 M n (K:=fun i=>a7 (B i) (D i))
      (G:=fun i=>B i/ₘ a7 (B i) (D i)) (H:=fun i=>D i/ₘ a7 (B i) (D i)) a0 fv
    have h1: (fun i=>a7 (B i) (D i)* (B i/ₘ a7 (B i) (D i)))=B:=funext fB
    have h2: (fun i=>a7 (B i) (D i)* (D i/ₘ a7 (B i) (D i)))=D:=funext bs
    rwa [h1,h2] at h
  have fx: (∏i:Fin 4,((p4 i:ℝ)^ (D i).natDegree))=
      (∏i:Fin 4,((p4 i:ℝ)^ (a7 (B i) (D i)).natDegree))*
      (∏i:Fin 4,((p4 i:ℝ)^ (D i/ₘ a7 (B i) (D i)).natDegree)):=by
    rw [←𝓰]
    apply 𝒰 rfl
    intro i _
    rw [←pow_add,←𝒲 (a0 i).ne_zero (fv i).ne_zero,bs i]
  simp only [aB]
  rw [fy,fx,←one_div_mul_one_div,mul_assoc]
lemma eb {M n:ℕ} (hM:1≤M) (hn:1≤n) (m:ℕ):
    (∑d:Fin 4→Fin (m+1),∑c: (i:Fin 4)→Fin (d i:ℕ)→Fin (p4 i),
      let D: (i:Fin 4)→ (ZMod (p4 i))[X]:=fun i=>
        (X: (ZMod (p4 i))[X])^ (d i:ℕ)+
          ∑j:Fin (d i:ℕ),C ((c i j:ℕ):ZMod (p4 i))* (X: (ZMod (p4 i))[X])^ (j:ℕ)
      if ∀i,(D i).coeff 0≠0 then
        ⨆e: (i:Fin 4)→Fin (d i:ℕ)→Fin (p4 i),
          |(((𝒤:Finset (Fin n→Fin (M+1))).filter fun a=>
              (Green93.monicPoly fun j=> (a j:ℕ)).coeff 0≠0∧
              ∀i,D i∣ (Green93.monicPoly fun j=> (a j:ℕ)).map (𝒬 (ZMod (p4 i)))-
                ∑j:Fin (d i:ℕ),C ((e i j:ℕ):ZMod (p4 i))*X^ (j:ℕ)).card:ℝ)/
              ((M* (M+1)^ (n-1):ℕ):ℝ)-
            1/∏i,((p4 i:ℝ)^ (d i:ℕ))|
      else 0)≤
    ((m+1:ℝ)^4)*
      ∑ℓ∈ (𝒢 (fun _:Fin 4=>𝒦 (m+1))).filter (fun ℓ=>∃i,1≤ℓ i),
        aK M n ℓ:=by
  refine (eX hM hn m).trans ?_
  rw [eO M n m,eP M n m]
  let g: (((i:Fin 4)→ (ZMod (p4 i))[X])× ((i:Fin 4)→ (ZMod (p4 i))[X])× ((i:Fin 4)→ (ZMod (p4 i))[X]))→ℝ:=
    fun t=> (1/∏i:Fin 4,((p4 i:ℝ)^ (t.1 i).natDegree))*
      ((1/∏i:Fin 4,((p4 i:ℝ)^ (t.2.1 i).natDegree))*ah M n t.2.2 t.2.1)
  have h1:∑p∈aQ m,(1/∏i:Fin 4,((p4 i:ℝ)^ (p.1 i).natDegree))*ah M n p.2 p.1=
      ∑p∈aQ m,g (aB p):=𝒠 rfl (f0 M n m)
  have h2:∑p∈aQ m,g (aB p)=∑t∈ (aQ m).image aB,g t:=
    (𝓾 (f:=g) (eY m)).symm
  have h3:∑t∈ (aQ m).image aB,g t≤∑t∈bl m,g t:=𝒭 (Finset.image_subset_iff.mpr (eZ m))
      (fun t _ _=>mul_nonneg (by positivity) (mul_nonneg (by positivity) (cX M n _ _)))
  exact h1.trans_le (h2.trans_le h3)
lemma cx {p:ℕ} [Fact p.Prime] {H: (ZMod p)[X]}
    (h0:H.coeff 0≠0):IsCoprime (X: (ZMod p)[X]) H:=by
  have hdiv:H=C (H.coeff 0)+X* (H/ₘ X):=by
    have h1:=𝓆 H X
    have a0:H%ₘ X=C (H.coeff 0):=by
      rw [Polynomial.modByMonic_X,←Polynomial.coeff_zero_eq_eval_zero]
    rw [a0] at h1
    exact h1.symm
  refine ⟨-(C (H.coeff 0)⁻¹* (H/ₘ X)),C (H.coeff 0)⁻¹, ?_⟩
  calc -(C (H.coeff 0)⁻¹* (H/ₘ X))*X+C (H.coeff 0)⁻¹*H
      =-(C (H.coeff 0)⁻¹* (H/ₘ X))*X+C (H.coeff 0)⁻¹* (C (H.coeff 0)+X* (H/ₘ X)):=by
          congr 2
    _=C (H.coeff 0)⁻¹*C (H.coeff 0):=by ring
    _=C ((H.coeff 0)⁻¹*H.coeff 0):=(map_mul C _ _).symm
    _=1:=by rw [inv_mul_cancel₀ h0,map_one]
lemma dK {p:ℕ} [Fact p.Prime] {H G: (ZMod p)[X]}
    (fw:H.coeff 0≠0) (fx:1≤H.natDegree) (eS:IsCoprime G H) (t:ℕ):
    ¬ (H∣X^t*G):=by
  have a0:IsCoprime (X^t: (ZMod p)[X]) H:=(cx fw).pow_left
  have bs:IsCoprime (X^t*G) H:=a0.mul_left eS
  intro fv
  have cp:IsUnit H:=bs.isUnit_of_dvd' fv (dvd_refl H)
  have fy:H.natDegree=0:=Polynomial.natDegree_eq_zero_of_isUnit cp
  omega
lemma ep (v: (i:Fin 4)→ZMod (p4 i)):
    ∃k:ℤ,a4 v=(k:ℝ)/210∧ ((210:ℤ)∣k↔∀i,v i=0):=by
  let k:ℤ:=∑i:Fin 4,((210/p4 i:ℕ):ℤ)* ((v i).val:ℤ)
  refine ⟨k, ?_, ?_⟩
  · unfold a4
    have hdiv:∀i:Fin 4,(((210/p4 i:ℕ):ℤ):ℝ)* ((v i).val:ℝ)/210=((v i).val:ℝ)/ (p4 i:ℝ):=by
      intro i
      have hmul: (210/p4 i)*p4 i=210:=𝖂 (ck i)
      have a0: ((210/p4 i:ℕ):ℝ)* (p4 i:ℝ)=210:=by exact_mod_cast hmul
      have fE: ((210/p4 i:ℕ):ℝ)≠0:=by
        intro h0;rw [h0,zero_mul] at a0;norm_num at a0
      simp only [Ķ]
      rw [←a0,mul_div_mul_left _ _ fE]
    calc ∑i:Fin 4,((v i).val:ℝ)/ (p4 i:ℝ)
        =∑i:Fin 4,(((210/p4 i:ℕ):ℤ):ℝ)* ((v i).val:ℝ)/210:=𝒠 rfl (fun i _=> (hdiv i).symm)
      _=(∑i:Fin 4,(((210/p4 i:ℕ):ℤ):ℝ)* ((v i).val:ℝ))/210:=(𝔔 _ _ _).symm
      _=(k:ℝ)/210:=by simp [k]
  · constructor
    · intro fB i
      have cp: (p4 i:ℤ)∣k:=dvd_trans (𝕈.mpr (ck i)) fB
      have fv:∀j:Fin 4,j≠i→ (p4 i:ℤ)∣ ((210/p4 j:ℕ):ℤ)* ((v j).val:ℤ):=by
        intro j fH
        apply dvd_mul_of_dvd_left
        apply 𝕈.mpr
        have h1:p4 i∣210/p4 j:=by
          fin_cases i<;>fin_cases j<;>simp_all [p4]
        exact h1
      have bs: (p4 i:ℤ)∣∑j∈𝒤.erase i,((210/p4 j:ℕ):ℤ)* ((v j).val:ℤ):=ĳ (fun j hj=>fv j (𝓗.mp hj).1)
      have fw:k=((210/p4 i:ℕ):ℤ)* ((v i).val:ℤ)+
          ∑j∈𝒤.erase i,((210/p4 j:ℕ):ℤ)* ((v j).val:ℤ):=
        (𝕶 _ _ (𝒡 i)).symm
      have fy: (p4 i:ℤ)∣ ((210/p4 i:ℕ):ℤ)* ((v i).val:ℤ):=by
        have :=dvd_sub cp bs
        rwa [fw,add_sub_cancel_right] at this
      have fx:p4 i∣ (210/p4 i)* (v i).val:=by
        exact 𝕈.mp (by simpa using fy)
      have fD:𝖕 (p4 i) (210/p4 i):=by fin_cases i<;>decide
      have eS:p4 i∣ (v i).val:=fD.dvd_of_dvd_mul_left fx
      have fA: (v i).val=0:=by
        by_contra fG
        have hle:=Č (𝔷 fG) eS
        exact absurd hle (not_le.mpr (𝕡 (v i)))
      exact (į (v i)).mp fA
    · intro fC
      have fF:k=0:=by
        simp only [k]
        apply 𝓧
        intro i _
        simp [fC i]
      rw [fF];exact dvd_zero _
lemma ez {M n L:ℕ} {β:ℝ} (_hβ0:0≤β)
    (fO:∀k:ℤ,¬((210:ℤ)∣k)→ ‖aa M ((k:ℝ)/210)‖ ≤β)
    {ℓ:Fin 4→ℕ} (fB:∀i,ℓ i≤L) (fP:1≤L)
    {i₀:Fin 4} (fR:1≤ℓ i₀)
    {H G: (i:Fin 4)→ (ZMod (p4 i))[X]}
    (hH:∀i,H i∈a6 (p4 i) (ℓ i))
    (hG:∀i,G i∈a3 (p4 i) (H i)):
    ah M n G H≤β^ ((n-1)/L):=by
  have fN: (H i₀).Monic:=(al.mp (𝒜.mp (hH i₀)).1).1
  have fQ: (H i₀).natDegree=ℓ i₀:=(al.mp (𝒜.mp (hH i₀)).1).2
  have fM: (H i₀).coeff 0≠0:=(𝒜.mp (hH i₀)).2
  have fA:IsCoprime (G i₀) (H i₀):=(𝒜.mp (hG i₀)).2
  have hex:∀b:ℕ,∃r<L,V (X^ (b*L+r+1)*G i₀) (H i₀)≠0:=by
    intro b
    have fG:¬ (H i₀∣X^ (b*L+1)*G i₀):=
      dK fM (by omega) fA (b*L+1)
    have cp:¬ (∀r< (H i₀).natDegree,V (X^r* (X^ (b*L+1)*G i₀)) (H i₀)=0):=
      fun fJ=>fG ((bP fN).mp fJ)
    push Not at cp
    obtain ⟨r,hr,fS⟩:=cp
    refine ⟨r,by have :=fB i₀;omega, ?_⟩
    have fL:X^ (b*L+r+1)*G i₀=X^r* (X^ (b*L+1)*G i₀):=by
      rw [←mul_assoc,←pow_add];congr 2;omega
    rwa [fL]
  choose r bs fH using hex
  let idx:ℕ→ℕ:=fun b=>b*L+r b
  let S:Finset ℕ:=(𝒦 ((n-1)/L)).image idx
  have fw:S⊆𝒦 (n-1):=by
    intro j hj
    rcases 𝒳.mp hj with ⟨b,hb,rfl⟩
    rw [𝒸] at hb⊢
    have h1: (b+1)*L≤ ((n-1)/L)*L:=𝔙 L (ı hb)
    have h2: ((n-1)/L)*L≤n-1:=𝕔 (n-1) L
    have h3:r b<L:=bs b
    simp only [idx]
    nlinarith
  have eS:𝕼 idx (𝒦 ((n-1)/L)):=by
    intro a0 _ b₂ _ h
    simp only [idx] at h
    have h1:=bs a0
    have h2:=bs b₂
    have fD: (a0*L+r a0)/L=a0:=by
      rw [mul_comm a0 L,𝖛 (by omega),𝖓 h1,add_zero]
    have fE: (b₂*L+r b₂)/L=b₂:=by
      rw [mul_comm b₂ L,𝖛 (by omega),𝖓 h2,add_zero]
    rw [←fD,h,fE]
  have fv:S.card=(n-1)/L:=by
    rw [Finset.card_image_of_injOn eS,𝕞]
  have fC:∀j∈S, ‖aa M (a4 (fun i=>V (X^ (j+1)*G i) (H i)))‖ ≤β:=by
    intro j hj
    rcases 𝒳.mp hj with ⟨b,_,rfl⟩
    obtain ⟨k,fF,fy⟩:=ep (fun i=>V (X^ (idx b+1)*G i) (H i))
    rw [fF]
    apply fO k
    intro fK
    exact fH b (fy.mp fK i₀)
  unfold ah
  rw [←Ħ fw]
  have fI:∏j∈𝒦 (n-1)\S, ‖aa M (a4 (fun i=>V (X^ (j+1)*G i) (H i)))‖ ≤1:=𝕾 (fun _ _=>norm_nonneg _) (fun _ _=>c8 M _)
  have fx:∏j∈S, ‖aa M (a4 (fun i=>V (X^ (j+1)*G i) (H i)))‖ ≤β^ ((n-1)/L):=by
    calc ∏j∈S, ‖aa M (a4 (fun i=>V (X^ (j+1)*G i) (H i)))‖
        ≤∏_j∈S,β:=𝓃 (fun _ _=>norm_nonneg _) fC
      _=β^S.card:=𝓑 β
      _=β^ ((n-1)/L):=by rw [fv]
  calc (∏j∈𝒦 (n-1)\S, ‖aa M (a4 (fun i=>V (X^ (j+1)*G i) (H i)))‖)*
        (∏j∈S, ‖aa M (a4 (fun i=>V (X^ (j+1)*G i) (H i)))‖)
      ≤1*β^ ((n-1)/L):=
        mul_le_mul fI fx (𝓄 (fun _ _=>norm_nonneg _)) zero_le_one
    _=β^ ((n-1)/L):=one_mul _
lemma eB {M n L:ℕ} {β:ℝ} (a0:0≤β)
    (fE:∀k:ℤ,¬((210:ℤ)∣k)→ ‖aa M ((k:ℝ)/210)‖ ≤β)
    {ℓ:Fin 4→ℕ} (cp:∀i,ℓ i≤L) (fy:1≤L) (hℓ_pos:∃i,1≤ℓ i):
    aK M n ℓ≤ (210:ℝ)^L*β^ ((n-1)/L):=by
  obtain ⟨i₀,fB⟩:=hℓ_pos
  unfold aK
  have fA:∀H∈𝒢 (fun i:Fin 4=>a6 (p4 i) (ℓ i)),
      ∑G∈𝒢 (fun i:Fin 4=>a3 (p4 i) (H i)),ah M n G H≤
        (∏i:Fin 4,((p4 i:ℝ)^ (ℓ i)))*β^ ((n-1)/L):=by
    intro H hH
    have eS:=𝒣.mp hH
    calc ∑G∈𝒢 (fun i:Fin 4=>a3 (p4 i) (H i)),ah M n G H
        ≤∑_G∈𝒢 (fun i:Fin 4=>a3 (p4 i) (H i)),β^ ((n-1)/L):=𝒥 (fun G hG=>ez a0 fE cp fy fB eS (𝒣.mp hG))
      _=((𝒢 (fun i:Fin 4=>a3 (p4 i) (H i))).card:ℝ)*β^ ((n-1)/L):=by
          rw [𝒼,nsmul_eq_mul]
      _≤ (∏i:Fin 4,((p4 i:ℝ)^ (ℓ i)))*β^ ((n-1)/L):=by
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg a0 _)
          rw [𝓸,𝕧]
          apply 𝓃 (fun _ _=>𝒨 _)
          intro i _
          have fD:a3 (p4 i) (H i)⊆ao (p4 i) (H i).natDegree:=𝓦 _ _
          have fC: (H i).natDegree=ℓ i:=(al.mp (𝒜.mp (eS i)).1).2
          have bs: (a3 (p4 i) (H i)).card≤p4 i^ℓ i:=by
            calc (a3 (p4 i) (H i)).card≤ (ao (p4 i) (H i).natDegree).card:=𝓣 fD
              _=p4 i^ (H i).natDegree:=cj
              _=p4 i^ℓ i:=by rw [fC]
          exact_mod_cast bs
  have fx: ((𝒢 (fun i:Fin 4=>a6 (p4 i) (ℓ i))).card:ℝ)≤
      ∏i:Fin 4,((p4 i:ℝ)^ (ℓ i)):=by
    rw [𝓸,𝕧]
    apply 𝓃 (fun _ _=>𝒨 _)
    intro i _
    have bs: (a6 (p4 i) (ℓ i)).card≤p4 i^ℓ i:=by
      calc (a6 (p4 i) (ℓ i)).card≤ (av (p4 i) (ℓ i)).card:=𝓣 (𝓦 _ _)
        _=p4 i^ℓ i:=d0
    exact_mod_cast bs
  have fw: (0:ℝ)<∏i:Fin 4,((p4 i:ℝ)^ (ℓ i)):=𝕉 (fun i _=>pow_pos (𝒾.mpr (b0 i)) _)
  have fv: (∏i:Fin 4,((p4 i:ℝ)^ (ℓ i)))≤ (210:ℝ)^L:=by
    calc ∏i:Fin 4,((p4 i:ℝ)^ (ℓ i))
        ≤∏i:Fin 4,((p4 i:ℝ)^L):=𝓃 (fun i _=>by positivity)
            (fun i _=>pow_le_pow_right₀ (by exact_mod_cast (aW i).one_le) (cp i))
      _=(∏i:Fin 4,(p4 i:ℝ))^L:=ī _ _ _
      _=(210:ℝ)^L:=by
          congr 1
          have : (∏i:Fin 4,p4 i:ℕ)=210:=cr
          exact_mod_cast this
  calc (1/∏i:Fin 4,((p4 i:ℝ)^ (ℓ i)))*
        ∑H∈𝒢 (fun i:Fin 4=>a6 (p4 i) (ℓ i)),
          ∑G∈𝒢 (fun i:Fin 4=>a3 (p4 i) (H i)),ah M n G H
      ≤ (1/∏i:Fin 4,((p4 i:ℝ)^ (ℓ i)))*
        ∑_H∈𝒢 (fun i:Fin 4=>a6 (p4 i) (ℓ i)),
          ((∏i:Fin 4,((p4 i:ℝ)^ (ℓ i)))*β^ ((n-1)/L)):=
        mul_le_mul_of_nonneg_left (𝒥 fA) (by positivity)
    _=((𝒢 (fun i:Fin 4=>a6 (p4 i) (ℓ i))).card:ℝ)*β^ ((n-1)/L):=by
        rw [𝒼,nsmul_eq_mul]
        field_simp [fw.ne']
    _≤ (∏i:Fin 4,((p4 i:ℝ)^ (ℓ i)))*β^ ((n-1)/L):=
        mul_le_mul_of_nonneg_right fx (pow_nonneg a0 _)
    _≤ (210:ℝ)^L*β^ ((n-1)/L):=
        mul_le_mul_of_nonneg_right fv (pow_nonneg a0 _)
lemma dO {p:ℕ} [Fact p.Prime] {ℓ m:ℕ} (hm:m≤2*ℓ)
    (f:Fin m→ZMod p→ℝ) (hf:∀j ξ,0≤f j ξ):
    ∑H∈av p ℓ,∑G∈a3 p H,∏j:Fin m,f j (V (X^ (j:ℕ)*G) H)≤
      (p:ℝ)^ (2*ℓ-m)*∏j:Fin m,∑ξ:ZMod p,f j ξ:=by
  let S:Finset ((H: (ZMod p)[X])× (ZMod p)[X]):=(av p ℓ).sigma (fun H=>a3 p H)
  let Φ: ((H: (ZMod p)[X])× (ZMod p)[X])→ (Fin (2*ℓ)→ZMod p):=
    fun x j=>V (X^ (j:ℕ)*x.2) x.1
  have fN:𝕼 Φ S:=by
    rintro ⟨a0,cp⟩ h1 ⟨bs,G₂⟩ h2 g5
    rw [𝖖,𝓜] at h1 h2
    dsimp only at h1 h2
    obtain ⟨eS,fB⟩:=al.mp h1.1
    obtain ⟨fv,fC⟩:=al.mp h2.1
    have fy:=aG.mp (𝒜.mp h1.2).1
    have fG:=(𝒜.mp h1.2).2
    have fA:=aG.mp (𝒜.mp h2.2).1
    have fH:=(𝒜.mp h2.2).2
    have g9: (a0*bs).natDegree=2*ℓ:=by
      rw [𝒲 eS.ne_zero fv.ne_zero,fB,fC];omega
    have fJ:∀j< (a0*bs).natDegree,V (X^j* (cp*bs-G₂*a0)) (a0*bs)=0:=by
      intro j hj
      have g7:j<2*ℓ:=by omega
      have g4:V (X^j*cp) a0=V (X^j*G₂) bs:=congr_fun g5 ⟨j,g7⟩
      have fx:X^j* (cp*bs-G₂*a0)=bs* (X^j*cp)+C (-1:ZMod p)* (a0* (X^j*G₂)):=by
        simp only [map_neg,map_one];ring
      rw [fx,bc _ _ _ (eS.mul fv),ch]
      have fO:V (bs* (X^j*cp)) (a0*bs)=V (X^j*cp) a0:=by
        rw [mul_comm a0 bs];exact bZ fv eS
      have fP:V (a0* (X^j*G₂)) (a0*bs)=V (X^j*G₂) bs:=
        bZ eS fv
      rw [fO,fP,g4];ring
    have g2:a0*bs∣cp*bs-G₂*a0:=
      (bP (eS.mul fv)).mp fJ
    have fQ:cp*bs-G₂*a0=0:=by
      by_contra fD
      have hle: (a0*bs).natDegree≤ (cp*bs-G₂*a0).natDegree:=𝒷 g2 fD
      have ga: (cp*bs-G₂*a0).natDegree<2*ℓ:=by
        by_cases hℓ0:ℓ=0
        · exfalso
          have fZ:cp=0:=fy.2 (by omega)
          have g0:G₂=0:=fA.2 (by omega)
          exact fD (by simp [fZ,g0])
        · have fX: (cp*bs).natDegree<2*ℓ:=by
            by_cases h0:cp=0
            · simp [h0];omega
            · rw [𝒲 h0 fv.ne_zero,fC]
              have :=fy.1.resolve_left h0;omega
          have fY: (G₂*a0).natDegree<2*ℓ:=by
            by_cases h0:G₂=0
            · simp [h0];omega
            · rw [𝒲 h0 eS.ne_zero,fB]
              have :=fA.1.resolve_left h0;omega
          exact lt_of_le_of_lt (𝕂 _ _) (max_lt fX fY)
      omega
    have fw:cp*bs=G₂*a0:=sub_eq_zero.mp fQ
    have fE:a0∣bs:=by
      have :a0∣cp*bs:=⟨G₂,by rw [fw,mul_comm]⟩
      exact fG.symm.dvd_of_dvd_mul_left this
    have fF:bs∣a0:=by
      have :bs∣G₂*a0:=⟨cp,by rw [←fw,mul_comm]⟩
      exact fH.symm.dvd_of_dvd_mul_left this
    have fU:a0=bs:=𝔍 eS fv (associated_of_dvd_dvd fE fF)
    subst fU
    have fT:cp=G₂:=mul_right_cancel₀ eS.ne_zero fw
    subst fT
    rfl
  let F: (Fin (2*ℓ)→ZMod p)→ℝ:=fun v=>∏j:Fin m,f j (v ⟨j.1,by omega⟩)
  have fS:∀v,0≤F v:=fun v=>𝓄 (fun j _=>hf j _)
  have fR:∑H∈av p ℓ,∑G∈a3 p H,∏j:Fin m,f j (V (X^ (j:ℕ)*G) H)=
      ∑x∈S,F (Φ x):=
    (𝕣 (av p ℓ) (fun H=>a3 p H) (fun x=>F (Φ x))).symm
  have fK:∑v:Fin (2*ℓ)→ZMod p,F v=
      (p:ℝ)^ (2*ℓ-m)*∏j:Fin m,∑ξ:ZMod p,f j ξ:=by
    let g:Fin (2*ℓ)→ZMod p→ℝ:=fun k ξ=>if hk:k.1< m then f ⟨k.1,hk⟩ ξ else 1
    have g6:∀v:Fin (2*ℓ)→ZMod p,F v=∏k:Fin (2*ℓ),g k (v k):=by
      intro v
      have fx: (∏k:Fin (2*ℓ),g k (v k))=
          (∏k∈𝒤.filter (fun k:Fin (2*ℓ)=>k.1< m),g k (v k))*
          (∏k∈𝒤.filter (fun k:Fin (2*ℓ)=>¬k.1< m),g k (v k)):=
        (𝔇 𝒤 (fun k:Fin (2*ℓ)=>k.1< m) _).symm
      rw [fx]
      have fW: (∏k∈𝒤.filter (fun k:Fin (2*ℓ)=>¬k.1< m),g k (v k))=1:=by
        apply 𝕕
        intro k hk
        have g8:¬k.1< m:=(𝒜.mp hk).2
        simp [g,g8]
      rw [fW,mul_one]
      symm
      refine 𝔭 (fun k hk=> ⟨k.1,(𝒜.mp hk).2⟩) ?_ ?_ ?_ ?_
      · intro k _;exact 𝒡 _
      · intro k₁ _ k₂ _ h;exact Fin.ext (by simpa using congr_arg Fin.val h)
      · intro j _;exact ⟨⟨j.1,by omega⟩,𝒜.mpr ⟨𝒡 _,j.2⟩,rfl⟩
      · intro k hk;simp [g,(𝒜.mp hk).2]
    simp_rw [g6]
    rw [←Fintype.prod_sum]
    have fM: (∏k:Fin (2*ℓ),∑ξ:ZMod p,g k ξ)=
        (∏k∈𝒤.filter (fun k:Fin (2*ℓ)=>k.1< m),∑ξ:ZMod p,g k ξ)*
        (∏k∈𝒤.filter (fun k:Fin (2*ℓ)=>¬k.1< m),∑ξ:ZMod p,g k ξ):=
      (𝔇 𝒤 (fun k:Fin (2*ℓ)=>k.1< m) _).symm
    rw [fM,mul_comm]
    congr 1
    · have fI: (𝒤.filter (fun k:Fin (2*ℓ)=>¬k.1< m)).card=2*ℓ-m:=by
        have fL: (𝒤.filter (fun k:Fin (2*ℓ)=>k.1< m)).card=m:=by
          have g1: (𝒤.filter (fun k:Fin (2*ℓ)=>k.1< m)).card=(𝒤:Finset (Fin m)).card:=by
            refine 𝕫 (fun k hk=> ⟨k.1,(𝒜.mp hk).2⟩) ?_ ?_ ?_
            · intro _ _;exact 𝒡 _
            · intro k₁ _ k₂ _ h;exact Fin.ext (by simpa using congr_arg Fin.val h)
            · intro j _;exact ⟨⟨j.1,by omega⟩,𝒜.mpr ⟨𝒡 _,j.2⟩,rfl⟩
          simpa using g1
        have g3:=𝕷 (s:=(𝒤:Finset (Fin (2*ℓ))))
          (p:=fun k:Fin (2*ℓ)=>k.1< m)
        simp only [𝓅,𝓈,fL] at g3
        omega
      calc ∏k∈𝒤.filter (fun k:Fin (2*ℓ)=>¬k.1< m),∑ξ:ZMod p,g k ξ
          =∏_k∈𝒤.filter (fun k:Fin (2*ℓ)=>¬k.1< m),(p:ℝ):=by
            apply 𝒰 rfl
            intro k hk
            simp [g,(𝒜.mp hk).2,Ĭ]
        _=(p:ℝ)^ (2*ℓ-m):=by rw [𝓑,fI]
    · refine 𝔭 (fun k hk=> ⟨k.1,(𝒜.mp hk).2⟩) ?_ ?_ ?_ ?_
      · intro _ _;exact 𝒡 _
      · intro k₁ _ k₂ _ h;exact Fin.ext (by simpa using congr_arg Fin.val h)
      · intro j _;exact ⟨⟨j.1,by omega⟩,𝒜.mpr ⟨𝒡 _,j.2⟩,rfl⟩
      · intro k hk;simp [g,(𝒜.mp hk).2]
  calc ∑H∈av p ℓ,∑G∈a3 p H,∏j:Fin m,f j (V (X^ (j:ℕ)*G) H)
      =∑x∈S,F (Φ x):=fR
    _=∑v∈S.image Φ,F v:=(𝓾 (f:=F) fN).symm
    _≤∑v:Fin (2*ℓ)→ZMod p,F v:=𝒭 (𝕽 _) (fun v _ _=>fS v)
    _=(p:ℝ)^ (2*ℓ-m)*∏j:Fin m,∑ξ:ZMod p,f j ξ:=fK
lemma dz {M s:ℕ} {γ α:ℝ}
    (g9:∀Q R l:ℕ,Q*R=210→1<Q→l<R→
      ∑k∈𝒦 Q, ‖aa M ((k:ℝ)/Q+ (l:ℝ)/R)‖ ^s≤α* (Q:ℝ)^ (1-γ))
    (I:Finset (Fin 4)) (hI:I.Nonempty) (w: (i:Fin 4)→ZMod (p4 i)):
    ∑u: (i:I)→ZMod (p4 i.1),
      ‖aa M (a4 (fun i=>if hi:i∈I then u ⟨i,hi⟩ else w i))‖ ^s≤
      α* ((∏i∈I,p4 i:ℕ):ℝ)^ (1-γ):=by
  let Q:ℕ:=∏i∈I,p4 i
  let R:ℕ:=∏i∈Iᶜ,p4 i
  have g5:Q*R=210:=by
    rw [show Q*R=(∏i∈I,p4 i)* (∏i∈Iᶜ,p4 i) from rfl,Finset.prod_mul_prod_compl]
    exact cr
  have fv:0<Q:=𝕉 (fun i _=>b0 i)
  have fx:0<R:=𝕉 (fun i _=>b0 i)
  have fP:1<Q:=by
    obtain ⟨i₀,a0⟩:=hI
    have g0:p4 i₀∣Q:=𝓩 p4 a0
    have hle:p4 i₀≤Q:=Č fv g0
    have h2:2≤p4 i₀:=(aW i₀).two_le
    omega
  let l:ℕ:=(∑i∈Iᶜ,(R/p4 i)* (w i).val)%R
  have hl:l<R:=Ă _ fx
  let K: ((i:I)→ZMod (p4 i.1))→ℕ:=fun u=> (∑i:I,(Q/p4 i.1)* (u i).val)%Q
  have fU:∀u,K u<Q:=fun u=>Ă _ fv
  have fC:𝔓 K:=by
    intro u₁ u₂ g4
    have fO: (Q:ℤ)∣∑i:I,((Q/p4 i.1:ℕ):ℤ)* (((u₁ i).val:ℤ)- ((u₂ i).val:ℤ)):=by
      have h1: (∑i:I,(Q/p4 i.1)* (u₁ i).val)%Q=(∑i:I,(Q/p4 i.1)* (u₂ i).val)%Q:=g4
      have h2: ((∑i:I,(Q/p4 i.1)* (u₁ i).val:ℕ):ℤ)% (Q:ℤ)=
          ((∑i:I,(Q/p4 i.1)* (u₂ i).val:ℕ):ℤ)% (Q:ℤ):=by exact_mod_cast h1
      have h3: (Q:ℤ)∣ ((∑i:I,(Q/p4 i.1)* (u₁ i).val:ℕ):ℤ)-
          ((∑i:I,(Q/p4 i.1)* (u₂ i).val:ℕ):ℤ):=
        Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h2)
      convert h3 using 1
      push_cast
      rw [←Finset.sum_sub_distrib]
      apply 𝒠 rfl
      intro i _;ring
    ext ⟨i₀,a0⟩
    have fH:p4 i₀∣Q:=𝓩 p4 a0
    have fE: (p4 i₀:ℤ)∣∑i:I,((Q/p4 i.1:ℕ):ℤ)* (((u₁ i).val:ℤ)- ((u₂ i).val:ℤ)):=
      dvd_trans (𝕈.mpr fH) fO
    have fQ:∀i:I,i≠ ⟨i₀,a0⟩→ (p4 i₀:ℤ)∣ ((Q/p4 i.1:ℕ):ℤ)* (((u₁ i).val:ℤ)- ((u₂ i).val:ℤ)):=by
      intro i hi
      apply dvd_mul_of_dvd_left
      apply 𝕈.mpr
      have g6:i₀≠i.1:=fun h=>hi (Subtype.ext h.symm)
      have ga:p4 i₀*p4 i.1∣Q:=by
        have g1:i₀∈I.erase i.1:=𝓗.mpr ⟨g6,a0⟩
        have fA:p4 i.1* (∏j∈I.erase i.1,p4 j)=Q:=𝕮 I p4 i.2
        rw [←fA,mul_comm (p4 i₀)]
        exact mul_dvd_mul_left (p4 i.1) (𝓩 p4 g1)
      exact (Nat.dvd_div_iff_mul_dvd (𝓩 p4 i.2)).mpr (by rwa [mul_comm])
    have fM: (p4 i₀:ℤ)∣∑i∈𝒤.erase (⟨i₀,a0⟩:I),
        ((Q/p4 i.1:ℕ):ℤ)* (((u₁ i).val:ℤ)- ((u₂ i).val:ℤ)):=ĳ (fun i hi=>fQ i (𝓗.mp hi).1)
    have fX: (p4 i₀:ℤ)∣ ((Q/p4 i₀:ℕ):ℤ)* (((u₁ ⟨i₀,a0⟩).val:ℤ)- ((u₂ ⟨i₀,a0⟩).val:ℤ)):=by
      have fT:=𝕶 𝒤
        (fun i:I=> ((Q/p4 i.1:ℕ):ℤ)* (((u₁ i).val:ℤ)- ((u₂ i).val:ℤ))) (𝒡 (⟨i₀,a0⟩:I))
      have :=dvd_sub fE fM
      rwa [←fT,add_sub_cancel_right] at this
    have fZ:𝖕 (p4 i₀) (Q/p4 i₀):=by
      have fA:Q/p4 i₀=∏j∈I.erase i₀,p4 j:=by
        have h1:=𝕮 I p4 a0
        exact Nat.div_eq_of_eq_mul_left (b0 i₀) (by rw [mul_comm];exact h1.symm)
      rw [fA]
      exact 𝖕.prod_right (fun j hj=>fe (𝓗.mp hj).1.symm)
    have fW:IsCoprime (p4 i₀:ℤ) ((Q/p4 i₀:ℕ):ℤ):=Nat.isCoprime_iff_coprime.mpr fZ
    have fG: (p4 i₀:ℤ)∣ ((u₁ ⟨i₀,a0⟩).val:ℤ)- ((u₂ ⟨i₀,a0⟩).val:ℤ):=
      fW.dvd_of_dvd_mul_left fX
    have gf: (u₁ ⟨i₀,a0⟩).val<p4 i₀:=𝕡 _
    have gg: (u₂ ⟨i₀,a0⟩).val<p4 i₀:=𝕡 _
    obtain ⟨q,hq⟩:=fG
    have g8:q=0:=by nlinarith
    rw [g8,mul_zero] at hq
    have fN: (u₁ ⟨i₀,a0⟩).val=(u₂ ⟨i₀,a0⟩).val:=by omega
    exact (ZMod.val_injective (p4 i₀) fN)
  have fR:∀u: (i:I)→ZMod (p4 i.1),
      aa M (a4 (fun i=>if hi:i∈I then u ⟨i,hi⟩ else w i))=
        aa M ((K u:ℝ)/Q+ (l:ℝ)/R):=by
    intro u
    have fF:a4 (fun i=>if hi:i∈I then u ⟨i,hi⟩ else w i)=
        (∑i:I,((u i).val:ℝ)/ (p4 i.1:ℝ))+ (∑i∈Iᶜ,((w i).val:ℝ)/ (p4 i:ℝ)):=by
      unfold a4
      rw [←Finset.sum_add_sum_compl I]
      congr 1
      · rw [←Finset.sum_coe_sort I]
        apply 𝒠 rfl
        intro i _;simp [i.2]
      · apply 𝒠 rfl
        intro i hi
        have g7:i∉I:=Finset.mem_compl.mp hi
        simp [g7]
    have fI: (∑i:I,((u i).val:ℝ)/ (p4 i.1:ℝ))=
        (K u:ℝ)/Q+ (((∑i:I,(Q/p4 i.1)* (u i).val)/Q:ℕ):ℝ):=by
      have h1:∀i:I,((u i).val:ℝ)/ (p4 i.1:ℝ)=((Q/p4 i.1:ℕ):ℝ)* ((u i).val:ℝ)/ (Q:ℝ):=by
        intro i
        have hmul: (Q/p4 i.1)*p4 i.1=Q:=𝖂 (𝓩 p4 i.2)
        have bs: ((Q/p4 i.1:ℕ):ℝ)* (p4 i.1:ℝ)=(Q:ℝ):=by exact_mod_cast hmul
        have g2: ((Q/p4 i.1:ℕ):ℝ)≠0:=by
          intro h0;rw [h0,zero_mul] at bs;exact (𝕅.mpr fv.ne') bs.symm
        rw [←bs,mul_div_mul_left _ _ g2]
      simp_rw [h1]
      rw [←𝔔]
      set cp:=∑i:I,(Q/p4 i.1)* (u i).val
      have fB:cp=K u+Q* (cp/Q):=(𝕳 cp Q).symm
      have fy: (cp:ℝ)=(K u:ℝ)+ (Q:ℝ)* ((cp/Q:ℕ):ℝ):=by exact_mod_cast fB
      have fw: (∑i:I,((Q/p4 i.1:ℕ):ℝ)* ((u i).val:ℝ))=(cp:ℝ):=by
        simp [cp]
      have gb: (Q:ℝ)≠0:=𝕅.mpr fv.ne'
      rw [fw,fy];field_simp
    have fJ: (∑i∈Iᶜ,((w i).val:ℝ)/ (p4 i:ℝ))=
        (l:ℝ)/R+ (((∑i∈Iᶜ,(R/p4 i)* (w i).val)/R:ℕ):ℝ):=by
      have h1:∀i∈Iᶜ,((w i).val:ℝ)/ (p4 i:ℝ)=((R/p4 i:ℕ):ℝ)* ((w i).val:ℝ)/ (R:ℝ):=by
        intro i hi
        have hmul: (R/p4 i)*p4 i=R:=𝖂 (𝓩 p4 hi)
        have bs: ((R/p4 i:ℕ):ℝ)* (p4 i:ℝ)=(R:ℝ):=by exact_mod_cast hmul
        have g3: ((R/p4 i:ℕ):ℝ)≠0:=by
          intro h0;rw [h0,zero_mul] at bs;exact (𝕅.mpr fx.ne') bs.symm
        rw [←bs,mul_div_mul_left _ _ g3]
      rw [𝒠 rfl h1,←𝔔]
      set eS:=∑i∈Iᶜ,(R/p4 i)* (w i).val
      have fB:eS=l+R* (eS/R):=(𝕳 eS R).symm
      have fy: (eS:ℝ)=(l:ℝ)+ (R:ℝ)* ((eS/R:ℕ):ℝ):=by exact_mod_cast fB
      have fw: (∑i∈Iᶜ,((R/p4 i:ℕ):ℝ)* ((w i).val:ℝ))=(eS:ℝ):=by
        simp [eS]
      have gd: (R:ℝ)≠0:=𝕅.mpr fx.ne'
      rw [fw,fy];field_simp
    rw [fF,fI,fJ]
    let fD:ℤ:=(((∑i:I,(Q/p4 i.1)* (u i).val)/Q:ℕ):ℤ)+
      (((∑i∈Iᶜ,(R/p4 i)* (w i).val)/R:ℕ):ℤ)
    have fS: (K u:ℝ)/Q+ (((∑i:I,(Q/p4 i.1)* (u i).val)/Q:ℕ):ℝ)+
        ((l:ℝ)/R+ (((∑i∈Iᶜ,(R/p4 i)* (w i).val)/R:ℕ):ℝ))=
        ((K u:ℝ)/Q+ (l:ℝ)/R)+ (fD:ℝ):=by
      simp only [fD,Int.cast_add,Ķ];ring
    rw [fS,cW]
  have fL:∑u: (i:I)→ZMod (p4 i.1),
      ‖aa M (a4 (fun i=>if hi:i∈I then u ⟨i,hi⟩ else w i))‖ ^s=
      ∑k∈𝒦 Q, ‖aa M ((k:ℝ)/Q+ (l:ℝ)/R)‖ ^s:=by
    simp_rw [fR]
    have fK: (𝒤:Finset ((i:I)→ZMod (p4 i.1))).card=Q:=by
      rw [𝓅,Ĩ]
      simp only [Ĭ,Q]
      exact 𝔦 I p4
    have fY:𝒤.image K=𝒦 Q:=by
      apply Finset.eq_of_subset_of_card_le
      · intro k hk
        rcases 𝒳.mp hk with ⟨u,_,rfl⟩
        exact 𝒸.mpr (fU u)
      · rw [𝓵 _ fC,fK,𝕞]
    rw [←fY,𝓾 (fun u₁ _ u₂ _ h=>fC h)]
  rw [fL]
  exact g9 Q R l g5 fP hl
lemma dR {p:ℕ} [Fact p.Prime] {H: (ZMod p)[X]}
    (fJ:H.Monic) (fI:H.coeff 0≠0) (k:ℕ):
    Set.BijOn (fun G=> (X^k*G)%ₘ H) (a3 p H) (a3 p H):=by
  have fv:IsCoprime (X^k: (ZMod p)[X]) H:=(cx fI).pow_left
  have fw:Set.MapsTo (fun G=> (X^k*G)%ₘ H) (a3 p H) (a3 p H):=by
    intro G hG
    rw [𝖖,a3,𝒜] at hG⊢
    refine ⟨eh (X^k*G) H fJ, ?_⟩
    have fC:IsCoprime (X^k*G) H:=fv.mul_left hG.2
    have hdiv: (X^k*G)%ₘ H+H* ((X^k*G)/ₘ H)=X^k*G:=𝓆 _ _
    rcases fC with ⟨a,b,hab⟩
    refine ⟨a,b+a* ((X^k*G)/ₘ H), ?_⟩
    calc a* ((X^k*G)%ₘ H)+ (b+a* ((X^k*G)/ₘ H))*H
        =a* ((X^k*G)%ₘ H+H* ((X^k*G)/ₘ H))+b*H:=by ring
      _=a* (X^k*G)+b*H:=by rw [hdiv]
      _=1:=hab
  have hinj:𝕼 (fun G=> (X^k*G)%ₘ H) (a3 p H):=by
    intro a0 cp G₂ eS fA
    rw [𝖖,a3,𝒜] at cp eS
    have fF: (X^k*a0)%ₘ H+H* ((X^k*a0)/ₘ H)=X^k*a0:=𝓆 _ _
    have fG: (X^k*G₂)%ₘ H+H* ((X^k*G₂)/ₘ H)=X^k*G₂:=𝓆 _ _
    have fD:H∣X^k* (a0-G₂):=by
      refine ⟨(X^k*a0)/ₘ H- (X^k*G₂)/ₘ H, ?_⟩
      calc X^k* (a0-G₂)=X^k*a0-X^k*G₂:=by ring
        _=((X^k*a0)%ₘ H+H* ((X^k*a0)/ₘ H))-
            ((X^k*G₂)%ₘ H+H* ((X^k*G₂)/ₘ H)):=by rw [fF,fG]
        _=H* ((X^k*a0)/ₘ H- (X^k*G₂)/ₘ H):=by dsimp only at fA;rw [fA];ring
    have fH:H∣a0-G₂:=fv.symm.dvd_of_dvd_mul_left fD
    have fx:=aG.mp cp.1
    have fy:=aG.mp eS.1
    have fE:a0-G₂=0:=by
      by_contra fB
      have hle:H.natDegree≤ (a0-G₂).natDegree:=𝒷 fH fB
      by_cases bs:H.natDegree=0
      · exact fB (by rw [fx.2 bs,fy.2 bs,sub_self])
      · have h1:a0.natDegree<H.natDegree:=by
          rcases fx.1 with rfl | h;simp;omega;exact h
        have h2:G₂.natDegree<H.natDegree:=by
          rcases fy.1 with rfl | h;simp;omega;exact h
        have fK: (a0-G₂).natDegree<H.natDegree:=
          lt_of_le_of_lt (𝕂 a0 G₂) (max_lt h1 h2)
        omega
    exact sub_eq_zero.mp fE
  exact ⟨fw,hinj,Finset.surjOn_of_injOn_of_card_le (fun G=> (X^k*G)%ₘ H) fw hinj le_rfl⟩
lemma dU {p:ℕ} [Fact p.Prime] {A H: (ZMod p)[X]} (hH:H.Monic) (j:ℕ):
    V (X^j* (A%ₘ H)) H=V (X^j*A) H:=by
  have hdiv:A%ₘ H+H* (A/ₘ H)=A:=𝓆 A H
  have heq:X^j*A=X^j* (A%ₘ H)+H* (X^j* (A/ₘ H)):=by
    calc X^j*A=X^j* (A%ₘ H+H* (A/ₘ H)):=by rw [hdiv]
      _=X^j* (A%ₘ H)+H* (X^j* (A/ₘ H)):=by ring
  rw [heq,bc _ _ _ hH,c0 hH (dvd_mul_right _ _),add_zero]
private lemma eU {M n s:ℕ} (hs:1≤ s) (H G: (i:Fin 4)→ (ZMod (p4 i))[X]):
    let m:=(n-1)/s
    ah M n G H≤ (1/ (s:ℝ))*∑t:Fin s,
      ∏j:Fin m, ‖aa M (a4 (fun i=>V ((X: (ZMod (p4 i))[X])^ (t.1*m+j.1+1)*G i) (H i)))‖ ^s:=by
  intro m
  have eS: (0:ℝ)< (s:ℝ):=𝒾.mpr (by omega)
  let a:ℕ→ℝ:=fun r=> ‖aa M (a4 (fun i=>V ((X: (ZMod (p4 i))[X])^ (r+1)*G i) (H i)))‖
  have cp:∀r,0≤a r:=fun r=>norm_nonneg _
  have fG:∀r,a r≤1:=fun r=>c8 M _
  have fI:s*m≤n-1:=by
    rw [mul_comm];exact 𝕔 (n-1) s
  have fy:ah M n G H≤∏r∈𝒦 (s*m),a r:=by
    unfold ah
    rw [←Ħ (Finset.range_mono fI)]
    have fC:∏r∈𝒦 (n-1)\𝒦 (s*m),a r≤1:=𝕾 (fun r _=>cp r) (fun r _=>fG r)
    calc (∏r∈𝒦 (n-1)\𝒦 (s*m),a r)* (∏r∈𝒦 (s*m),a r)
        ≤1* (∏r∈𝒦 (s*m),a r):=
          mul_le_mul_of_nonneg_right fC (𝓄 (fun r _=>cp r))
      _=∏r∈𝒦 (s*m),a r:=one_mul _
  have fD:∏r∈𝒦 (s*m),a r=∏t:Fin s,∏j:Fin m,a (t.1*m+j.1):=by
    rw [←Fintype.prod_prod_type']
    refine 𝔭 (fun r hr=> (⟨r/m,by
      rw [𝒸] at hr
      exact Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hr)⟩,⟨r%m,Ă r (by
        rw [𝒸] at hr
        exact 𝔷 (fun fH=>by rw [fH,mul_zero] at hr;exact Nat.not_lt_zero r hr))⟩)) ?_ ?_ ?_ ?_
    · intro _ _;exact 𝒡 _
    · intro a0 _ bs _ h
      have hdiv:a0/m=bs/m:=congr_arg (fun x=>x.1.1) h
      have fF:a0%m=bs%m:=congr_arg (fun x=>x.2.1) h
      rw [←𝕴 a0 m,←𝕴 bs m,hdiv,fF]
    · intro ⟨t,j⟩ _
      have fx:0< m:=Nat.lt_of_le_of_lt (𝕢 j.1) j.2
      refine ⟨t.1*m+j.1,𝒸.mpr ?_, ?_⟩
      · have ht:=t.2;have hj:=j.2
        have : (t.1+1)*m≤ s*m:=𝔙 m (ı ht)
        nlinarith
      · ext
        · dsimp only
          rw [mul_comm t.1 m,𝖛 fx,𝖓 j.2,add_zero]
        · dsimp only
          rw [mul_comm t.1 m,Nat.mul_add_mod,𝕄 j.2]
    · intro r _
      dsimp only
      rw [mul_comm (r/m) m,𝕴]
  let y:Fin s→ℝ:=fun t=>∏j:Fin m,a (t.1*m+j.1)
  have fw:∀t:Fin s,0≤y t:=fun t=>𝓄 (fun j _=>cp _)
  have fB:∏t:Fin s,y t≤ (1/ (s:ℝ))*∑t:Fin s,(y t)^s:=by
    have fA:∑_t:Fin s,(1/ (s:ℝ))=1:=by
      rw [𝒼,𝓅,𝓈,nsmul_eq_mul,mul_one_div_cancel eS.ne']
    have fv:=Real.geom_mean_le_arith_mean_weighted 𝒤 (fun _:Fin s=> (1/ (s:ℝ)))
      (fun t=> (y t)^s) (fun _ _=>by positivity) fA (fun t _=>pow_nonneg (fw t) s)
    have fE:∏t:Fin s,((y t)^s)^ (1/ (s:ℝ))=∏t:Fin s,y t:=by
      apply 𝒰 rfl
      intro t _
      rw [←𝓘,←𝓻 (fw t),mul_one_div_cancel eS.ne',𝔂]
    rw [fE,←𝒪] at fv
    exact fv
  refine fy.trans (fD.trans_le (fB.trans_eq ?_))
  congr 1
  apply 𝒠 rfl
  intro t _
  exact (ī _ _ _).symm
lemma eN {M n s:ℕ} (hs:1≤ s) (ℓ:Fin 4→ℕ):
    let m:=(n-1)/s
    aK M n ℓ≤
      (1/∏i:Fin 4,((p4 i:ℝ)^ (ℓ i)))*
        ∑H∈𝒢 (fun i:Fin 4=>a6 (p4 i) (ℓ i)),
          ∑G∈𝒢 (fun i:Fin 4=>a3 (p4 i) (H i)),
            ∏j:Fin m, ‖aa M (a4 (fun i=>V ((X: (ZMod (p4 i))[X])^ (j:ℕ)*G i) (H i)))‖ ^s:=by
  intro m
  have fB: (0:ℝ)< (s:ℝ):=𝒾.mpr (by omega)
  unfold aK
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply 𝒥
  intro H hH
  have fx:=𝒣.mp hH
  have fy:∀i,(H i).Monic:=fun i=> (al.mp (𝒜.mp (fx i)).1).1
  have fH:∀i,(H i).coeff 0≠0:=fun i=> (𝒜.mp (fx i)).2
  let a0:=𝒢 (fun i:Fin 4=>a3 (p4 i) (H i))
  let term: ((i:Fin 4)→ (ZMod (p4 i))[X])→Fin s→ℝ:=fun G t=>
    ∏j:Fin m, ‖aa M (a4 (fun i=>V ((X: (ZMod (p4 i))[X])^ (t.1*m+j.1+1)*G i) (H i)))‖ ^s
  let bs: ((i:Fin 4)→ (ZMod (p4 i))[X])→ℝ:=fun G=>
    ∏j:Fin m, ‖aa M (a4 (fun i=>V ((X: (ZMod (p4 i))[X])^ (j:ℕ)*G i) (H i)))‖ ^s
  have fA:∀t:Fin s,∑G∈a0,term G t=∑G∈a0,bs G:=by
    intro t
    have cp:=fun i=>dR (fy i) (fH i) (t.1*m+1)
    refine 𝓱 (fun G _ i=> (X^ (t.1*m+1)*G i)%ₘ (H i)) ?_ ?_ ?_ ?_
    · intro G hG
      rw [𝒣] at hG⊢
      intro i
      exact (cp i).mapsTo (hG i)
    · intro fI eS G₂ fv fG
      rw [𝒣] at eS fv
      exact funext (fun i=> (cp i).injOn (eS i) (fv i) (congr_fun fG i))
    · intro G' fw
      rw [𝒣] at fw
      have hex:∀i,∃Gi∈a3 (p4 i) (H i),(X^ (t.1*m+1)*Gi)%ₘ (H i)=G' i:=
        fun i=> (cp i).surjOn (fw i)
      choose G fC fD using hex
      exact ⟨G,𝒣.mpr fC,funext fD⟩
    · intro G _
      apply 𝒰 rfl
      intro j _
      have fF: (fun i:Fin 4=>V ((X: (ZMod (p4 i))[X])^ (t.1*m+j.1+1)*G i) (H i))=
          fun i=>V ((X: (ZMod (p4 i))[X])^ (j:ℕ)* ((X^ (t.1*m+1)*G i)%ₘ (H i))) (H i):=by
        ext i
        rw [dU (fy i) j.1,←mul_assoc,←pow_add]
        have fE:t.1*m+j.1+1=j.1+ (t.1*m+1):=by omega
        rw [fE]
      rw [fF]
  calc ∑G∈a0,ah M n G H
      ≤∑G∈a0,((1/ (s:ℝ))*∑t:Fin s,term G t):=𝒥 (fun G _=>eU hs H G)
    _=(1/ (s:ℝ))*∑G∈a0,∑t:Fin s,term G t:=(𝒪 a0 _ _).symm
    _=(1/ (s:ℝ))*∑t:Fin s,∑G∈a0,term G t:=congrArg ((1/ (s:ℝ))* ·) (𝓳 (f:=term))
    _=(1/ (s:ℝ))*∑_t:Fin s,∑G∈a0,bs G:=
        congrArg ((1/ (s:ℝ))* ·) (𝒠 rfl (fun t _=>fA t))
    _=∑G∈a0,bs G:=by
        rw [𝒼,𝓅,𝓈,nsmul_eq_mul,←mul_assoc,
          one_div_mul_cancel fB.ne',one_mul]
noncomputable def aj (M s:ℕ) (I:Finset (Fin 4)) (w: (i:Fin 4)→ZMod (p4 i)):ℝ:=
  ∑u: (i:I)→ZMod (p4 i.1), ‖aa M (a4 (fun i=>if hi:i∈I then u ⟨i,hi⟩ else w i))‖ ^s
lemma bw (M s:ℕ) (I:Finset (Fin 4)) (w: (i:Fin 4)→ZMod (p4 i)):
    0≤aj M s I w:=𝒿 (fun _ _=>pow_nonneg (norm_nonneg _) s)
lemma ey (M s:ℕ) (w: (i:Fin 4)→ZMod (p4 i)):
    aj M s ∅ w= ‖aa M (a4 w)‖ ^s:=by
  unfold aj
  rw [𝒶 (fun i: (∅ :Finset (Fin 4))=>absurd i.2 (𝔫 i.1))]
  · congr 3
  · intro u _ hu;exfalso;apply hu;ext ⟨i,hi⟩;exact absurd hi (𝔫 i)
  · intro h;exact absurd (𝒡 _) h
lemma en {M s:ℕ} {I:Finset (Fin 4)} {i₀:Fin 4} (bs:i₀∉I)
    (w: (i:Fin 4)→ZMod (p4 i)):
    ∑ξ:ZMod (p4 i₀),aj M s I (𝓫 w i₀ ξ)=
      aj M s (insert i₀ I) w:=by
  unfold aj
  rw [←𝔄]
  refine 𝓱 (fun (p:ZMod (p4 i₀)× ((i:I)→ZMod (p4 i.1))) _ (k:↥(insert i₀ I))=>
      if h:k.1=i₀ then h.symm▸p.1 else p.2 ⟨k.1,(𝓎.mp k.2).resolve_left h⟩) ?_ ?_ ?_ ?_
  · intro _ _;exact 𝒡 _
  · rintro ⟨eS,u₁⟩ _ ⟨fv,u₂⟩ _ cp
    have fx:eS=fv:=by
      have h:=congr_fun cp ⟨i₀,𝕩 i₀ I⟩
      simpa using h
    have hu:u₁=u₂:=by
      ext ⟨i,hi⟩
      have a0:i≠i₀:=fun h=>bs (h▸hi)
      have h:=congr_fun cp ⟨i,𝕠 hi⟩
      simpa [a0] using h
    exact Prod.ext fx hu
  · intro u _
    refine ⟨(u ⟨i₀,𝕩 i₀ I⟩,fun k=>u ⟨k.1,𝕠 k.2⟩),𝒡 _, ?_⟩
    ext ⟨k,hk⟩
    by_cases h:k=i₀
    · subst h;simp
    · simp [h]
  · rintro ⟨ξ,u⟩ _
    have fw: (fun i:Fin 4=>if hi:i∈I then u ⟨i,hi⟩ else 𝓫 w i₀ ξ i)=
        fun i:Fin 4=>if hi:i∈insert i₀ I then
          (if h:i=i₀ then h.symm▸ξ else u ⟨i,(𝓎.mp hi).resolve_left h⟩)
        else w i:=by
      ext i
      by_cases hi:i∈I
      · have a0:i≠i₀:=fun h=>bs (h▸hi)
        simp [hi,𝕠 hi,a0]
      · by_cases h:i=i₀
        · subst h;simp [hi]
        · simp [hi,h,𝓫]
    simp only [fw]
lemma bu {M s:ℕ} {γ α:ℝ} (fB:0≤α)
    (fE:∀Q R l:ℕ,Q*R=210→1<Q→l<R→
      ∑k∈𝒦 Q, ‖aa M ((k:ℝ)/Q+ (l:ℝ)/R)‖ ^s≤α* (Q:ℝ)^ (1-γ))
    {I:Finset (Fin 4)} {i₀:Fin 4} (fv:i₀∉I)
    {ℓ₀ m_cur m_next:ℕ} (fw:m_cur≤2*ℓ₀) (fF:m_next≤ m_cur)
    (w:Fin m_cur→ (i:Fin 4)→ZMod (p4 i)):
    ∑H₀∈a6 (p4 i₀) ℓ₀,∑G₀∈a3 (p4 i₀) H₀,
      ∏j:Fin m_cur,aj M s I (𝓫 (w j) i₀ (V (X^ (j:ℕ)*G₀) H₀))≤
      (p4 i₀:ℝ)^ (2*ℓ₀-m_cur)*
        (α* ((∏i∈insert i₀ I,p4 i:ℕ):ℝ)^ (1-γ))^ (m_cur-m_next)*
        ∏j:Fin m_next,aj M s (insert i₀ I) (w ⟨j.1,by omega⟩):=by
  let I':=insert i₀ I
  have cp:I'.Nonempty:=⟨i₀,𝕩 i₀ I⟩
  have fy:a6 (p4 i₀) ℓ₀⊆av (p4 i₀) ℓ₀:=𝓦 _ _
  have eS:
      ∑H₀∈a6 (p4 i₀) ℓ₀,∑G₀∈a3 (p4 i₀) H₀,
        ∏j:Fin m_cur,aj M s I (𝓫 (w j) i₀ (V (X^ (j:ℕ)*G₀) H₀))≤
      (p4 i₀:ℝ)^ (2*ℓ₀-m_cur)*
        ∏j:Fin m_cur,aj M s I' (w j):=by
    calc ∑H₀∈a6 (p4 i₀) ℓ₀,∑G₀∈a3 (p4 i₀) H₀,
            ∏j:Fin m_cur,aj M s I (𝓫 (w j) i₀ (V (X^ (j:ℕ)*G₀) H₀))
        ≤∑H₀∈av (p4 i₀) ℓ₀,∑G₀∈a3 (p4 i₀) H₀,
            ∏j:Fin m_cur,aj M s I (𝓫 (w j) i₀ (V (X^ (j:ℕ)*G₀) H₀)):=𝒭 fy (fun _ _ _=>𝒿 (fun _ _=>𝓄 (fun _ _=>bw M s I _)))
      _≤ (p4 i₀:ℝ)^ (2*ℓ₀-m_cur)*
            ∏j:Fin m_cur,∑ξ:ZMod (p4 i₀),aj M s I (𝓫 (w j) i₀ ξ):=
          dO fw (fun j ξ=>aj M s I (𝓫 (w j) i₀ ξ))
            (fun j ξ=>bw M s I _)
      _=(p4 i₀:ℝ)^ (2*ℓ₀-m_cur)*∏j:Fin m_cur,aj M s I' (w j):=by
          congr 1;exact 𝒰 rfl (fun j _=>en fv (w j))
  refine eS.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [←𝔇 𝒤 (fun j:Fin m_cur=>j.1< m_next)]
  rw [mul_comm]
  apply mul_le_mul
  ·
    have a0: (𝒤.filter (fun j:Fin m_cur=>¬j.1< m_next)).card=m_cur-m_next:=by
      have bs: (𝒤.filter (fun j:Fin m_cur=>j.1< m_next)).card=m_next:=by
        have fx: (𝒤.filter (fun j:Fin m_cur=>j.1< m_next)).card=(𝒤:Finset (Fin m_next)).card:=by
          refine 𝕫 (fun j hj=> ⟨j.1,(𝒜.mp hj).2⟩) ?_ ?_ ?_
          · intro _ _;exact 𝒡 _
          · intro fC _ fD _ h;exact Fin.ext (by simpa using congr_arg Fin.val h)
          · intro k _;exact ⟨⟨k.1,by omega⟩,𝒜.mpr ⟨𝒡 _,k.2⟩,rfl⟩
        simpa using fx
      have fA:=𝕷 (s:=(𝒤:Finset (Fin m_cur)))
        (p:=fun j:Fin m_cur=>j.1< m_next)
      simp only [𝓅,𝓈,bs] at fA
      omega
    calc ∏j∈𝒤.filter (fun j:Fin m_cur=>¬j.1< m_next),aj M s I' (w j)
        ≤∏_j∈𝒤.filter (fun j:Fin m_cur=>¬j.1< m_next),
            (α* ((∏i∈I',p4 i:ℕ):ℝ)^ (1-γ)):=𝓃 (fun j _=>bw M s I' (w j))
            (fun j _=>dz fE I' cp (w j))
      _=(α* ((∏i∈I',p4 i:ℕ):ℝ)^ (1-γ))^ (m_cur-m_next):=by
          rw [𝓑,a0]
  ·
    apply le_of_eq
    refine 𝔭 (fun j hj=> ⟨j.1,(𝒜.mp hj).2⟩) ?_ ?_ ?_ ?_
    · intro _ _;exact 𝒡 _
    · intro fC _ fD _ h;exact Fin.ext (by simpa using congr_arg Fin.val h)
    · intro k _;exact ⟨⟨k.1,by omega⟩,𝒜.mpr ⟨𝒡 _,k.2⟩,rfl⟩
    · intro j _;rfl
  · exact 𝓄 (fun j _=>bw M s I' _)
  · exact pow_nonneg (mul_nonneg fB (𝒩 (𝒨 _) _)) _
private lemma dC {L m:ℕ} {γ α:ℝ}
    (gf: (1:ℝ)/2≤γ) (g0:0≤α)
    (ℓ:Fin 4→ℕ) (fR:∀i,ℓ i≤L)
    (σ:Equiv.Perm (Fin 4)) (hℓ3_eq:ℓ (σ 3)=L)
    (M0 M1 M2 M3:ℕ)
    (g1:M0=min (2*ℓ (σ 0)) m) (g2:M1=min (2*ℓ (σ 1)) m)
    (g3:M2=min (2*ℓ (σ 2)) m) (fF:M3=min (2*ℓ (σ 3)) m)
    (g9:M0≤M1) (ga:M1≤M2) (gb:M2≤M3)
    (I3 I2 I1 I0:Finset (Fin 4))
    (a0:I3={σ 3}) (eS:I2=insert (σ 2) I3) (fy:I1=insert (σ 1) I2)
    (fE:I0=insert (σ 0) I1) (fB:I0=𝒤)
    (cp:σ 2∉I3) (fv:σ 1∉I2) (fD:σ 0∉I1):
    (1/∏i:Fin 4,((p4 i:ℝ)^ (ℓ i)))*
      (((p4 (σ 3):ℝ)^ (2*ℓ (σ 3)-M3)* (α* ((∏i∈I3,p4 i:ℕ):ℝ)^ (1-γ))^ (M3-M2))*
       ((p4 (σ 2):ℝ)^ (2*ℓ (σ 2)-M2)* (α* ((∏i∈I2,p4 i:ℕ):ℝ)^ (1-γ))^ (M2-M1))*
       ((p4 (σ 1):ℝ)^ (2*ℓ (σ 1)-M1)* (α* ((∏i∈I1,p4 i:ℕ):ℝ)^ (1-γ))^ (M1-M0))*
       ((p4 (σ 0):ℝ)^ (2*ℓ (σ 0)-M0)* (α* ((∏i∈I0,p4 i:ℕ):ℝ)^ (1-γ))^M0))≤
      (210:ℝ)^ (max (0:ℝ) ((L:ℝ)-γ* (m:ℝ)))*α^ (min (2*L) m):=by
  let E:ℝ:=max (0:ℝ) ((L:ℝ)-γ* (m:ℝ))
  have fN:M3=min (2*L) m:=by rw [fF,hℓ3_eq]
  have bs:∀ (r:Fin 4) (Mr:ℕ),Mr=min (2*ℓ (σ r)) m→
      ((p4 (σ r):ℝ)^ (2*ℓ (σ r)-Mr)* ((p4 (σ r):ℝ)^ (1-γ))^Mr)/ ((p4 (σ r):ℝ)^ (ℓ (σ r)))≤
        (p4 (σ r):ℝ)^E:=by
    intro r Mr fA
    have fx: (0:ℝ)< (p4 (σ r):ℝ):=𝒾.mpr (b0 (σ r))
    have fP: (1:ℝ)≤ (p4 (σ r):ℝ):=by exact_mod_cast (aW (σ r)).one_le
    have fO:Mr≤2*ℓ (σ r):=by rw [fA];exact min_le_left _ _
    have fT: ((p4 (σ r):ℝ)^ (2*ℓ (σ r)-Mr)* ((p4 (σ r):ℝ)^ (1-γ))^Mr)/ ((p4 (σ r):ℝ)^ (ℓ (σ r)))=
        (p4 (σ r):ℝ)^ ((ℓ (σ r):ℝ)-γ* (Mr:ℝ)):=by
      rw [←𝓘 _ (2*ℓ (σ r)-Mr),←𝓘 _ (ℓ (σ r)),
        ←𝓘 _ Mr,←𝓻 fx.le,←𝓓 fx,
        ←ĺ fx]
      congr 1
      have fZ: ((2*ℓ (σ r)-Mr:ℕ):ℝ)=2* (ℓ (σ r):ℝ)- (Mr:ℝ):=by
        rw [𝕘 fO,𝔾,𝕝]
      rw [fZ];ring
    rw [fT]
    apply 𝒻 fP
    have g8: (ℓ (σ r):ℝ)≤ (L:ℝ):=by exact_mod_cast fR (σ r)
    by_cases fS:2*ℓ (σ r)≤ m
    · have fw:Mr=2*ℓ (σ r):=by rw [fA,min_eq_left fS]
      rw [fw,𝔾,𝕝]
      have : (ℓ (σ r):ℝ)-γ* (2* (ℓ (σ r):ℝ))≤0:=by nlinarith
      exact le_trans this (le_max_left _ _)
    · have fw:Mr=m:=by rw [fA,min_eq_right (by omega)]
      rw [fw]
      exact le_trans (by linarith) (le_max_right _ _)
  have fI: ((∏i∈I3,p4 i:ℕ):ℝ)=(p4 (σ 3):ℝ):=by simp [a0]
  have fH: ((∏i∈I2,p4 i:ℕ):ℝ)=(p4 (σ 2):ℝ)* (p4 (σ 3):ℝ):=by
    rw [eS,𝓨 cp];simp [a0]
  have fG: ((∏i∈I1,p4 i:ℕ):ℝ)=(p4 (σ 1):ℝ)* (p4 (σ 2):ℝ)* (p4 (σ 3):ℝ):=by
    rw [fy,𝓨 fv,eS,𝓨 cp];simp [a0,mul_assoc]
  have fC: ((∏i∈I0,p4 i:ℕ):ℝ)=(p4 (σ 0):ℝ)* (p4 (σ 1):ℝ)* (p4 (σ 2):ℝ)* (p4 (σ 3):ℝ):=by
    rw [fE,𝓨 fD,fy,𝓨 fv,eS,𝓨 cp];simp [a0,mul_assoc]
  have hprod_ℓ: (∏i:Fin 4,((p4 i:ℝ)^ (ℓ i)))=
      (p4 (σ 0):ℝ)^ (ℓ (σ 0))* (p4 (σ 1):ℝ)^ (ℓ (σ 1))* (p4 (σ 2):ℝ)^ (ℓ (σ 2))* (p4 (σ 3):ℝ)^ (ℓ (σ 3)):=by
    rw [←fB,fE,𝓨 fD,fy,𝓨 fv,eS,𝓨 cp,
      a0,Finset.prod_singleton]
    ring
  have fM:α^ (M3-M2)*α^ (M2-M1)*α^ (M1-M0)*α^M0=α^ (min (2*L) m):=by
    rw [←pow_add,←pow_add,←pow_add,←fN]
    congr 1;omega
  have fL: ((p4 (σ 3):ℝ)^ (1-γ))^ (M3-M2)* ((p4 (σ 3):ℝ)^ (1-γ))^ (M2-M1)*
      ((p4 (σ 3):ℝ)^ (1-γ))^ (M1-M0)* ((p4 (σ 3):ℝ)^ (1-γ))^M0=((p4 (σ 3):ℝ)^ (1-γ))^M3:=by
    rw [←pow_add,←pow_add,←pow_add];congr 1;omega
  have fK: ((p4 (σ 2):ℝ)^ (1-γ))^ (M2-M1)* ((p4 (σ 2):ℝ)^ (1-γ))^ (M1-M0)*
      ((p4 (σ 2):ℝ)^ (1-γ))^M0=((p4 (σ 2):ℝ)^ (1-γ))^M2:=by
    rw [←pow_add,←pow_add];congr 1;omega
  have fJ: ((p4 (σ 1):ℝ)^ (1-γ))^ (M1-M0)* ((p4 (σ 1):ℝ)^ (1-γ))^M0=((p4 (σ 1):ℝ)^ (1-γ))^M1:=by
    rw [←pow_add];congr 1;omega
  have fY: (1/∏i:Fin 4,((p4 i:ℝ)^ (ℓ i)))*
      (((p4 (σ 3):ℝ)^ (2*ℓ (σ 3)-M3)* (α* ((∏i∈I3,p4 i:ℕ):ℝ)^ (1-γ))^ (M3-M2))*
       ((p4 (σ 2):ℝ)^ (2*ℓ (σ 2)-M2)* (α* ((∏i∈I2,p4 i:ℕ):ℝ)^ (1-γ))^ (M2-M1))*
       ((p4 (σ 1):ℝ)^ (2*ℓ (σ 1)-M1)* (α* ((∏i∈I1,p4 i:ℕ):ℝ)^ (1-γ))^ (M1-M0))*
       ((p4 (σ 0):ℝ)^ (2*ℓ (σ 0)-M0)* (α* ((∏i∈I0,p4 i:ℕ):ℝ)^ (1-γ))^M0))=
      (((p4 (σ 0):ℝ)^ (2*ℓ (σ 0)-M0)* ((p4 (σ 0):ℝ)^ (1-γ))^M0)/ ((p4 (σ 0):ℝ)^ (ℓ (σ 0))))*
      (((p4 (σ 1):ℝ)^ (2*ℓ (σ 1)-M1)* ((p4 (σ 1):ℝ)^ (1-γ))^M1)/ ((p4 (σ 1):ℝ)^ (ℓ (σ 1))))*
      (((p4 (σ 2):ℝ)^ (2*ℓ (σ 2)-M2)* ((p4 (σ 2):ℝ)^ (1-γ))^M2)/ ((p4 (σ 2):ℝ)^ (ℓ (σ 2))))*
      (((p4 (σ 3):ℝ)^ (2*ℓ (σ 3)-M3)* ((p4 (σ 3):ℝ)^ (1-γ))^M3)/ ((p4 (σ 3):ℝ)^ (ℓ (σ 3))))*
      α^ (min (2*L) m):=by
    simp only [fI,fH,fG,fC,hprod_ℓ]
    rw [𝔆 (𝒨 _) (𝒨 _),𝔆 (mul_nonneg (𝒨 _) (𝒨 _)) (𝒨 _),𝔆 (𝒨 _) (𝒨 _),𝔆 (mul_nonneg (mul_nonneg (𝒨 _) (𝒨 _)) (𝒨 _)) (𝒨 _),𝔆 (mul_nonneg (𝒨 _) (𝒨 _)) (𝒨 _),𝔆 (𝒨 _) (𝒨 _)]
    simp only [mul_pow]
    rw [←fM,←fL,←fK,←fJ]
    ring
  rw [fY]
  have fQ: (p4 (σ 0):ℝ)^E* (p4 (σ 1):ℝ)^E* (p4 (σ 2):ℝ)^E* (p4 (σ 3):ℝ)^E=(210:ℝ)^E:=by
    rw [←𝔆 (𝒨 _) (𝒨 _),
      ←𝔆 (mul_nonneg (𝒨 _) (𝒨 _)) (𝒨 _),
      ←𝔆 (mul_nonneg (mul_nonneg (𝒨 _) (𝒨 _)) (𝒨 _)) (𝒨 _)]
    congr 1
    have : (p4 (σ 0):ℝ)* (p4 (σ 1):ℝ)* (p4 (σ 2):ℝ)* (p4 (σ 3):ℝ)=((∏i∈I0,p4 i:ℕ):ℝ):=fC.symm
    rw [this,fB,cr];norm_num
  rw [←fQ]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg g0 _)
  have g4:=bs 0 M0 g1
  have g5:=bs 1 M1 g2
  have g6:=bs 2 M2 g3
  have g7:=bs 3 M3 fF
  have gd:0≤ ((p4 (σ 0):ℝ)^ (2*ℓ (σ 0)-M0)* ((p4 (σ 0):ℝ)^ (1-γ))^M0)/ ((p4 (σ 0):ℝ)^ (ℓ (σ 0))):=by positivity
  have fU:0≤ ((p4 (σ 1):ℝ)^ (2*ℓ (σ 1)-M1)* ((p4 (σ 1):ℝ)^ (1-γ))^M1)/ ((p4 (σ 1):ℝ)^ (ℓ (σ 1))):=by positivity
  have fW:0≤ ((p4 (σ 2):ℝ)^ (2*ℓ (σ 2)-M2)* ((p4 (σ 2):ℝ)^ (1-γ))^M2)/ ((p4 (σ 2):ℝ)^ (ℓ (σ 2))):=by positivity
  have fX:0≤ ((p4 (σ 3):ℝ)^ (2*ℓ (σ 3)-M3)* ((p4 (σ 3):ℝ)^ (1-γ))^M3)/ ((p4 (σ 3):ℝ)^ (ℓ (σ 3))):=by positivity
  exact mul_le_mul (mul_le_mul (mul_le_mul g4 g5 fU (𝒩 (𝒨 _) _))
    g6 fW (mul_nonneg (𝒩 (𝒨 _) _) (𝒩 (𝒨 _) _)))
    g7 fX (mul_nonneg (mul_nonneg (𝒩 (𝒨 _) _) (𝒩 (𝒨 _) _))
      (𝒩 (𝒨 _) _))
lemma ea {M n s L:ℕ} {γ α:ℝ}
    (hs:1≤ s) (g8: (1:ℝ)/2≤γ) (fv:0≤α)
    (fI:∀Q R l:ℕ,Q*R=210→1<Q→l<R→
      ∑k∈𝒦 Q, ‖aa M ((k:ℝ)/Q+ (l:ℝ)/R)‖ ^s≤α* (Q:ℝ)^ (1-γ))
    {ℓ:Fin 4→ℕ} (fP:∀i,ℓ i≤L) (fY:∃i,ℓ i=L):
    let m:=(n-1)/s
    aK M n ℓ≤ (210:ℝ)^ (max (0:ℝ) ((L:ℝ)-γ* (m:ℝ)))*α^ (min (2*L) m):=by
  intro m
  let σ:Equiv.Perm (Fin 4):=Tuple.sort ℓ
  have fB:Monotone (ℓ∘σ):=Tuple.monotone_sort ℓ
  let i0:Fin 4:=σ 0
  let i1:Fin 4:=σ 1
  let i2:Fin 4:=σ 2
  let i3:Fin 4:=σ 3
  have hℓ01:ℓ i0≤ℓ i1:=fB (by decide : (0:Fin 4)≤1)
  have hℓ12:ℓ i1≤ℓ i2:=fB (by decide : (1:Fin 4)≤2)
  have hℓ23:ℓ i2≤ℓ i3:=fB (by decide : (2:Fin 4)≤3)
  have hℓ3_eq:ℓ i3=L:=by
    obtain ⟨i,hi⟩:=fY
    have gd:ℓ i3≤L:=fP i3
    have gf:L≤ℓ i3:=by
      have :σ.symm i≤3:=Fin.le_last _
      have :=fB this
      simpa [i3,Function.comp,hi] using this
    omega
  let M0:ℕ:=min (2*ℓ i0) m
  let M1:ℕ:=min (2*ℓ i1) m
  let M2:ℕ:=min (2*ℓ i2) m
  let M3:ℕ:=min (2*ℓ i3) m
  have fQ:M0≤M1:=min_le_min (by omega) le_rfl
  have fR:M1≤M2:=min_le_min (by omega) le_rfl
  have fS:M2≤M3:=min_le_min (by omega) le_rfl
  have gb:M3≤ m:=min_le_right _ _
  have ga:M3=min (2*L) m:=by simp [M3,hℓ3_eq]
  have fC:i0≠i1:=fun h=>by have :=σ.injective h;exact absurd this (by decide)
  have fD:i0≠i2:=fun h=>by have :=σ.injective h;exact absurd this (by decide)
  have fE:i0≠i3:=fun h=>by have :=σ.injective h;exact absurd this (by decide)
  have fF:i1≠i2:=fun h=>by have :=σ.injective h;exact absurd this (by decide)
  have fG:i1≠i3:=fun h=>by have :=σ.injective h;exact absurd this (by decide)
  have fH:i2≠i3:=fun h=>by have :=σ.injective h;exact absurd this (by decide)
  let I3:Finset (Fin 4):={i3}
  let I2:Finset (Fin 4):=insert i2 I3
  let I1:Finset (Fin 4):=insert i1 I2
  let I0:Finset (Fin 4):=insert i0 I1
  have fT:i3∉ (∅ :Finset (Fin 4)):=𝔫 i3
  have fL:i2∉I3:=by simp [I3,fH]
  have fK:i1∉I2:=by simp [I2,I3,fF,fG]
  have fJ:i0∉I1:=by simp [I1,I2,I3,fC,fD,fE]
  have eS:I0=𝒤:=by
    apply Finset.eq_univ_of_card
    have h1:I3.card=1:=Finset.card_singleton i3
    have h2:I2.card=2:=by rw [𝕍 fL,h1]
    have h3:I1.card=3:=by rw [𝕍 fK,h2]
    rw [𝕍 fJ,h3];rfl
  refine (eN hs ℓ).trans ?_
  let F: ((i:Fin 4)→ (ZMod (p4 i))[X])→ ((i:Fin 4)→ (ZMod (p4 i))[X])→ℝ:=
    fun H G=>∏j:Fin M3, ‖aa M (a4 (fun i=>V (X^ (j:ℕ)*G i) (H i)))‖ ^s
  have fX:
      ∑H∈𝒢 (fun i:Fin 4=>a6 (p4 i) (ℓ i)),
        ∑G∈𝒢 (fun i:Fin 4=>a3 (p4 i) (H i)),
          ∏j:Fin m, ‖aa M (a4 (fun i=>V (X^ (j:ℕ)*G i) (H i)))‖ ^s≤
      ∑H∈𝒢 (fun i:Fin 4=>a6 (p4 i) (ℓ i)),
        ∑G∈𝒢 (fun i:Fin 4=>a3 (p4 i) (H i)),F H G:=by
    apply 𝒥;intro H _
    apply 𝒥;intro G _
    rw [←𝔇 𝒤 (fun j:Fin m=>j.1<M3)]
    have g2:∏j∈𝒤.filter (fun j:Fin m=>¬j.1<M3),
        ‖aa M (a4 (fun i=>V (X^ (j:ℕ)*G i) (H i)))‖ ^s≤1:=𝕾 (fun _ _=>pow_nonneg (norm_nonneg _) s)
        (fun _ _=>pow_le_one₀ (norm_nonneg _) (c8 M _))
    have fZ:∏j∈𝒤.filter (fun j:Fin m=>j.1<M3),
        ‖aa M (a4 (fun i=>V (X^ (j:ℕ)*G i) (H i)))‖ ^s=F H G:=by
      refine 𝔭 (fun j hj=> ⟨j.1,(𝒜.mp hj).2⟩) ?_ ?_ ?_ ?_
      · intro _ _;exact 𝒡 _
      · intro gg _ gh _ h;exact Fin.ext (by simpa using congr_arg Fin.val h)
      · intro k _;exact ⟨⟨k.1,by omega⟩,𝒜.mpr ⟨𝒡 _,k.2⟩,rfl⟩
      · intro j _;rfl
    calc (∏j∈𝒤.filter (fun j:Fin m=>j.1<M3),_)*
          (∏j∈𝒤.filter (fun j:Fin m=>¬j.1<M3),_)
        ≤F H G*1:=by
          rw [fZ]
          exact mul_le_mul_of_nonneg_left g2 (𝓄 (fun _ _=>pow_nonneg (norm_nonneg _) s))
      _=F H G:=mul_one _
  let a0 {α:Fin 4→Type} (x0:α i0) (x1:α i1) (x2:α i2) (x3:α i3): (i:Fin 4)→α i:=
    fun i=>
      if h0:i=i0 then h0.symm▸x0
      else if h1:i=i1 then h1.symm▸x1
      else if h2:i=i2 then h2.symm▸x2
      else (show i3=i by
        have bs:i∈I0:=by rw [eS];exact 𝒡 i
        simp only [I0,I1,I2,I3,𝓎,𝓲] at bs
        rcases bs with rfl | rfl | rfl | rfl
        · contradiction
        · contradiction
        · contradiction
        · rfl)▸x3
  have fw:∀ {α:Fin 4→Type} (x0:α i0) (x1:α i1) (x2:α i2) (x3:α i3),
      a0 x0 x1 x2 x3 i0=x0:=fun _ _ _ _=>by simp [a0]
  have fx:∀ {α:Fin 4→Type} (x0:α i0) (x1:α i1) (x2:α i2) (x3:α i3),
      a0 x0 x1 x2 x3 i1=x1:=fun _ _ _ _=>by simp [a0,fC.symm]
  have fy:∀ {α:Fin 4→Type} (x0:α i0) (x1:α i1) (x2:α i2) (x3:α i3),
      a0 x0 x1 x2 x3 i2=x2:=fun _ _ _ _=>by simp [a0,fD.symm,fF.symm]
  have fA:∀ {α:Fin 4→Type} (x0:α i0) (x1:α i1) (x2:α i2) (x3:α i3),
      a0 x0 x1 x2 x3 i3=x3:=fun _ _ _ _=>by simp [a0,fE.symm,fG.symm,fH.symm]
  have fN:∀ {α:Fin 4→Type} (S:∀i,Finset (α i)) (g: ((i:Fin 4)→α i)→ℝ),
      ∑x∈𝒢 S,g x=
        ∑x0∈S i0,∑x1∈S i1,∑x2∈S i2,∑x3∈S i3,g (a0 x0 x1 x2 x3):=by
    intro α S g
    rw [←𝔄,←𝔄,←𝔄]
    refine 𝓱 (fun x _=> (((x i0,x i1),x i2),x i3)) ?_ ?_ ?_ ?_
    · intro x hx
      rw [𝒣] at hx
      simp [𝒱,hx i0,hx i1,hx i2,hx i3]
    · intro x₁ _ gj _ cp
      ext i
      have bs:i∈I0:=by rw [eS];exact 𝒡 i
      simp only [I0,I1,I2,I3,𝓎,𝓲] at bs
      rcases bs with rfl | rfl | rfl | rfl
      · exact congr_arg (fun t=>t.1.1.1) cp
      · exact congr_arg (fun t=>t.1.1.2) cp
      · exact congr_arg (fun t=>t.1.2) cp
      · exact congr_arg (fun t=>t.2) cp
    · rintro ⟨⟨⟨x0,x1⟩,x2⟩,x3⟩ bs
      simp only [𝒱] at bs
      refine ⟨a0 x0 x1 x2 x3, ?_, ?_⟩
      · rw [𝒣]
        intro i
        have hi:i∈I0:=by rw [eS];exact 𝒡 i
        simp only [I0,I1,I2,I3,𝓎,𝓲] at hi
        rcases hi with rfl | rfl | rfl | rfl
        · rw [fw];exact bs.1.1.1
        · rw [fx];exact bs.1.1.2
        · rw [fy];exact bs.1.2
        · rw [fA];exact bs.2
      · simp [fw,fx,fy,fA]
    · intro x _
      congr 1
      ext i
      have hi:i∈I0:=by rw [eS];exact 𝒡 i
      simp only [I0,I1,I2,I3,𝓎,𝓲] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact (fw _ _ _ _).symm
      · exact (fx _ _ _ _).symm
      · exact (fy _ _ _ _).symm
      · exact (fA _ _ _ _).symm
  have g1:
      ∑H∈𝒢 (fun i:Fin 4=>a6 (p4 i) (ℓ i)),
        ∑G∈𝒢 (fun i:Fin 4=>a3 (p4 i) (H i)),F H G=
      ∑H0∈a6 (p4 i0) (ℓ i0),∑G0∈a3 (p4 i0) H0,
      ∑H1∈a6 (p4 i1) (ℓ i1),∑G1∈a3 (p4 i1) H1,
      ∑H2∈a6 (p4 i2) (ℓ i2),∑G2∈a3 (p4 i2) H2,
      ∑H3∈a6 (p4 i3) (ℓ i3),∑G3∈a3 (p4 i3) H3,
        F (a0 H0 H1 H2 H3) (a0 G0 G1 G2 G3):=by
    rw [fN]
    apply 𝒠 rfl;intro H0 _
    simp_rw [fN,fw,fx,fy,fA]
    simp_rw [𝓳 (s:=a6 (p4 i3) (ℓ i3)) (t:=a3 (p4 i0) H0)]
    simp_rw [𝓳 (s:=a6 (p4 i2) (ℓ i2)) (t:=a3 (p4 i0) H0)]
    rw [𝓳 (s:=a6 (p4 i1) (ℓ i1)) (t:=a3 (p4 i0) H0)]
    apply 𝒠 rfl;intro G0 _
    apply 𝒠 rfl;intro H1 _
    simp_rw [𝓳 (s:=a6 (p4 i3) (ℓ i3)) (t:=a3 (p4 i1) H1)]
    rw [𝓳 (s:=a6 (p4 i2) (ℓ i2)) (t:=a3 (p4 i1) H1)]
    apply 𝒠 rfl;intro G1 _
    apply 𝒠 rfl;intro H2 _
    rw [𝓳 (s:=a6 (p4 i3) (ℓ i3)) (t:=a3 (p4 i2) H2)]
  let C3:ℝ:=(p4 i3:ℝ)^ (2*ℓ i3-M3)* (α* ((∏i∈I3,p4 i:ℕ):ℝ)^ (1-γ))^ (M3-M2)
  let C2:ℝ:=(p4 i2:ℝ)^ (2*ℓ i2-M2)* (α* ((∏i∈I2,p4 i:ℕ):ℝ)^ (1-γ))^ (M2-M1)
  let C1:ℝ:=(p4 i1:ℝ)^ (2*ℓ i1-M1)* (α* ((∏i∈I1,p4 i:ℕ):ℝ)^ (1-γ))^ (M1-M0)
  let C0:ℝ:=(p4 i0:ℝ)^ (2*ℓ i0-M0)* (α* ((∏i∈I0,p4 i:ℕ):ℝ)^ (1-γ))^M0
  have fM:0≤C3:=mul_nonneg (by positivity) (pow_nonneg (mul_nonneg fv (𝒩 (𝒨 _) _)) _)
  have fO:0≤C2:=mul_nonneg (by positivity) (pow_nonneg (mul_nonneg fv (𝒩 (𝒨 _) _)) _)
  have fU:0≤C1:=mul_nonneg (by positivity) (pow_nonneg (mul_nonneg fv (𝒩 (𝒨 _) _)) _)
  have g9:0≤C0:=mul_nonneg (by positivity) (pow_nonneg (mul_nonneg fv (𝒩 (𝒨 _) _)) _)
  have g0:
      (∑H0∈a6 (p4 i0) (ℓ i0),∑G0∈a3 (p4 i0) H0,
       ∑H1∈a6 (p4 i1) (ℓ i1),∑G1∈a3 (p4 i1) H1,
       ∑H2∈a6 (p4 i2) (ℓ i2),∑G2∈a3 (p4 i2) H2,
       ∑H3∈a6 (p4 i3) (ℓ i3),∑G3∈a3 (p4 i3) H3,
         F (a0 H0 H1 H2 H3) (a0 G0 G1 G2 G3))≤C3*C2*C1*C0:=by
    have g7:∀H0 G0 H1 G1 H2 G2,
        ∑H3∈a6 (p4 i3) (ℓ i3),∑G3∈a3 (p4 i3) H3,
          F (a0 H0 H1 H2 H3) (a0 G0 G1 G2 G3)≤
        C3*∏j:Fin M2,aj M s I3 (a0 (V (X^j.1*G0) H0) (V (X^j.1*G1) H1) (V (X^j.1*G2) H2) 0):=by
      intro H0 G0 H1 G1 H2 G2
      let w:Fin M3→ (i:Fin 4)→ZMod (p4 i):=fun j=>
        a0 (V (X^j.1*G0) H0) (V (X^j.1*G1) H1) (V (X^j.1*G2) H2) 0
      have g3:∀H3 G3,F (a0 H0 H1 H2 H3) (a0 G0 G1 G2 G3)=
          ∏j:Fin M3,aj M s ∅ (𝓫 (w j) i3 (V (X^j.1*G3) H3)):=by
        intro H3 G3
        apply 𝒰 rfl;intro j _
        rw [ey]
        congr 4;ext i
        have hi:i∈I0:=by rw [eS];exact 𝒡 i
        simp only [I0,I1,I2,I3,𝓎,𝓲] at hi
        rcases hi with rfl | rfl | rfl | rfl
        · simp [w,fw,fE]
        · simp [w,fx,fG]
        · simp [w,fy,fH]
        · simp [w,fA]
      simp_rw [g3]
      exact bu fv fI fT (min_le_left _ _) fS w
    have g6:∀H0 G0 H1 G1,
        ∑H2∈a6 (p4 i2) (ℓ i2),∑G2∈a3 (p4 i2) H2,
          ∏j:Fin M2,aj M s I3 (a0 (V (X^j.1*G0) H0) (V (X^j.1*G1) H1) (V (X^j.1*G2) H2) 0)≤
        C2*∏j:Fin M1,aj M s I2 (a0 (V (X^j.1*G0) H0) (V (X^j.1*G1) H1) 0 0):=by
      intro H0 G0 H1 G1
      let w:Fin M2→ (i:Fin 4)→ZMod (p4 i):=fun j=>
        a0 (V (X^j.1*G0) H0) (V (X^j.1*G1) H1) 0 0
      have cp:∀H2 G2,
          (∏j:Fin M2,aj M s I3 (a0 (V (X^j.1*G0) H0) (V (X^j.1*G1) H1) (V (X^j.1*G2) H2) 0))=
          ∏j:Fin M2,aj M s I3 (𝓫 (w j) i2 (V (X^j.1*G2) H2)):=by
        intro H2 G2
        apply 𝒰 rfl;intro j _
        congr 1;ext i
        have hi:i∈I0:=by rw [eS];exact 𝒡 i
        simp only [I0,I1,I2,I3,𝓎,𝓲] at hi
        rcases hi with rfl | rfl | rfl | rfl
        · simp [w,fw,fD]
        · simp [w,fx,fF]
        · simp [w,fy]
        · simp [w,fA,fH.symm]
      simp_rw [cp]
      exact bu fv fI fL (min_le_left _ _) fR w
    have g5:∀H0 G0,
        ∑H1∈a6 (p4 i1) (ℓ i1),∑G1∈a3 (p4 i1) H1,
          ∏j:Fin M1,aj M s I2 (a0 (V (X^j.1*G0) H0) (V (X^j.1*G1) H1) 0 0)≤
        C1*∏j:Fin M0,aj M s I1 (a0 (V (X^j.1*G0) H0) 0 0 0):=by
      intro H0 G0
      let w:Fin M1→ (i:Fin 4)→ZMod (p4 i):=fun j=>
        a0 (V (X^j.1*G0) H0) 0 0 0
      have cp:∀H1 G1,
          (∏j:Fin M1,aj M s I2 (a0 (V (X^j.1*G0) H0) (V (X^j.1*G1) H1) 0 0))=
          ∏j:Fin M1,aj M s I2 (𝓫 (w j) i1 (V (X^j.1*G1) H1)):=by
        intro H1 G1
        apply 𝒰 rfl;intro j _
        congr 1;ext i
        have hi:i∈I0:=by rw [eS];exact 𝒡 i
        simp only [I0,I1,I2,I3,𝓎,𝓲] at hi
        rcases hi with rfl | rfl | rfl | rfl
        · simp [w,fw,fC]
        · simp [w,fx]
        · simp [w,fy,fF.symm]
        · simp [w,fA,fG.symm]
      simp_rw [cp]
      exact bu fv fI fK (min_le_left _ _) fQ w
    have g4:
        ∑H0∈a6 (p4 i0) (ℓ i0),∑G0∈a3 (p4 i0) H0,
          ∏j:Fin M0,aj M s I1 (a0 (V (X^j.1*G0) H0) 0 0 0)≤C0:=by
      let w:Fin M0→ (i:Fin 4)→ZMod (p4 i):=fun _=>a0 0 0 0 0
      have cp:∀H0 G0,
          (∏j:Fin M0,aj M s I1 (a0 (V (X^j.1*G0) H0) 0 0 0))=
          ∏j:Fin M0,aj M s I1 (𝓫 (w j) i0 (V (X^j.1*G0) H0)):=by
        intro H0 G0
        apply 𝒰 rfl;intro j _
        congr 1;ext i
        have hi:i∈I0:=by rw [eS];exact 𝒡 i
        simp only [I0,I1,I2,I3,𝓎,𝓲] at hi
        rcases hi with rfl | rfl | rfl | rfl
        · simp [w,fw]
        · simp [w,fx,fC.symm]
        · simp [w,fy,fD.symm]
        · simp [w,fA,fE.symm]
      simp_rw [cp]
      have h:=bu fv fI fJ (min_le_left _ _) (𝕢 M0) w
      simpa [C0] using h
    calc ∑H0∈a6 (p4 i0) (ℓ i0),∑G0∈a3 (p4 i0) H0,
         ∑H1∈a6 (p4 i1) (ℓ i1),∑G1∈a3 (p4 i1) H1,
         ∑H2∈a6 (p4 i2) (ℓ i2),∑G2∈a3 (p4 i2) H2,
         ∑H3∈a6 (p4 i3) (ℓ i3),∑G3∈a3 (p4 i3) H3,
           F (a0 H0 H1 H2 H3) (a0 G0 G1 G2 G3)
        ≤C3*∑H0∈a6 (p4 i0) (ℓ i0),∑G0∈a3 (p4 i0) H0,
          ∑H1∈a6 (p4 i1) (ℓ i1),∑G1∈a3 (p4 i1) H1,
          ∑H2∈a6 (p4 i2) (ℓ i2),∑G2∈a3 (p4 i2) H2,
            ∏j:Fin M2,aj M s I3 (a0 (V (X^j.1*G0) H0) (V (X^j.1*G1) H1) (V (X^j.1*G2) H2) 0):=by
          simp_rw [𝒪]
          exact 𝒥 (fun H0 _=>𝒥 (fun G0 _=>𝒥 (fun H1 _=>𝒥 (fun G1 _=>𝒥 (fun H2 _=>𝒥 (fun G2 _=>g7 H0 G0 H1 G1 H2 G2))))))
      _≤C3* (C2*∑H0∈a6 (p4 i0) (ℓ i0),∑G0∈a3 (p4 i0) H0,
          ∑H1∈a6 (p4 i1) (ℓ i1),∑G1∈a3 (p4 i1) H1,
            ∏j:Fin M1,aj M s I2 (a0 (V (X^j.1*G0) H0) (V (X^j.1*G1) H1) 0 0)):=by
          apply mul_le_mul_of_nonneg_left _ fM
          simp_rw [𝒪]
          exact 𝒥 (fun H0 _=>𝒥 (fun G0 _=>𝒥 (fun H1 _=>𝒥 (fun G1 _=>g6 H0 G0 H1 G1))))
      _≤C3* (C2* (C1*∑H0∈a6 (p4 i0) (ℓ i0),∑G0∈a3 (p4 i0) H0,
            ∏j:Fin M0,aj M s I1 (a0 (V (X^j.1*G0) H0) 0 0 0))):=by
          apply mul_le_mul_of_nonneg_left _ fM
          apply mul_le_mul_of_nonneg_left _ fO
          simp_rw [𝒪]
          exact 𝒥 (fun H0 _=>𝒥 (fun G0 _=>g5 H0 G0))
      _≤C3* (C2* (C1*C0)):=by
          apply mul_le_mul_of_nonneg_left _ fM
          apply mul_le_mul_of_nonneg_left _ fO
          exact mul_le_mul_of_nonneg_left g4 fU
      _=C3*C2*C1*C0:=by ring
  have fW: (1/∏i:Fin 4,((p4 i:ℝ)^ (ℓ i)))* (C3*C2*C1*C0)≤
      (210:ℝ)^ (max (0:ℝ) ((L:ℝ)-γ* (m:ℝ)))*α^ (min (2*L) m):=
    dC g8 fv ℓ fP σ hℓ3_eq M0 M1 M2 M3 rfl rfl rfl rfl fQ fR fS
      I3 I2 I1 I0 rfl rfl rfl rfl eS fL fK fJ
  calc (1/∏i:Fin 4,((p4 i:ℝ)^ (ℓ i)))*
        ∑H∈𝒢 (fun i:Fin 4=>a6 (p4 i) (ℓ i)),
          ∑G∈𝒢 (fun i:Fin 4=>a3 (p4 i) (H i)),
            ∏j:Fin m, ‖aa M (a4 (fun i=>V ((X: (ZMod (p4 i))[X])^ (j:ℕ)*G i) (H i)))‖ ^s
      ≤ (1/∏i:Fin 4,((p4 i:ℝ)^ (ℓ i)))* (C3*C2*C1*C0):=by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact fX.trans (g1.trans_le g0)
    _≤ (210:ℝ)^ (max (0:ℝ) ((L:ℝ)-γ* (m:ℝ)))*α^ (min (2*L) m):=fW
private lemma cd {r K x:ℝ} (hr:0<r) (hx:max 1 ((max 1 K)^ (1/r))≤x):
    K≤x^r:=by
  have cp:1≤ max 1 K:=le_max_left 1 K
  have a0:0≤ max 1 K:=by linarith
  have bs: (max 1 K)^ (1/r)≤x:=le_trans (le_max_right _ _) hx
  have h1:max 1 K≤x^r:=by
    calc max 1 K=(max 1 K)^ (1:ℝ):=(𝔂 _).symm
      _=(max 1 K)^ ((1/r)*r):=by rw [one_div_mul_cancel hr.ne']
      _=((max 1 K)^ (1/r))^r:=𝓻 a0 (1/r) r
      _≤x^r:=𝓹 (𝒩 a0 _) bs hr.le
  exact le_trans (le_max_right 1 K) h1
private lemma bQ {a b A B C D:ℝ}
    (_ha:0<a) (hab:a<b) (hB:0<B):
    ∃n₀:ℕ,∀n:ℕ,n₀≤n→
      A* (n:ℝ)^a+C*𝒝 (n:ℝ)+D≤B* (n:ℝ)^b:=by
  have hb:0<b:=lt_trans _ha hab
  have fB:0<b-a:=sub_pos.mpr hab
  have fA:0<b/2:=by linarith
  let X1:ℝ:=max 1 ((max 1 (3* |A| /B))^ (1/ (b-a)))
  let X2:ℝ:=max 1 ((max 1 (3* (|C| * (2/b))/B))^ (1/ (b/2)))
  let X3:ℝ:=max 1 ((max 1 (3*D/B))^ (1/b))
  refine ⟨⌈max (max X1 X2) X3⌉₊+1,fun n hn=> ?_⟩
  have cp:max (max X1 X2) X3≤ (n:ℝ):=by
    have h1: (⌈max (max X1 X2) X3⌉₊:ℝ)≤ (n:ℝ):=by
      exact_mod_cast (show ⌈max (max X1 X2) X3⌉₊≤n by omega)
    exact le_trans (𝔘 _) h1
  have eS:X1≤ (n:ℝ):=le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) cp
  have fx:X2≤ (n:ℝ):=le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) cp
  have fy:X3≤ (n:ℝ):=le_trans (le_max_right _ _) cp
  have fC: (1:ℝ)≤ (n:ℝ):=le_trans (le_max_left _ _) eS
  have a0: (0:ℝ)< (n:ℝ):=by linarith
  have fD:A* (n:ℝ)^a≤ (B/3)* (n:ℝ)^b:=by
    have hr:=cd fB eS
    have hA: |A| ≤ (B/3)* (n:ℝ)^ (b-a):=by
      have hmul:=mul_le_mul_of_nonneg_left hr (show 0≤B/3 by linarith)
      have bs: (B/3)* (3* |A| /B)= |A| :=by field_simp [hB.ne']
      linarith
    calc A* (n:ℝ)^a≤ |A| * (n:ℝ)^a:=
          mul_le_mul_of_nonneg_right (le_abs_self A) (𝒩 a0.le _)
      _≤ ((B/3)* (n:ℝ)^ (b-a))* (n:ℝ)^a:=
          mul_le_mul_of_nonneg_right hA (𝒩 a0.le _)
      _=(B/3)* ((n:ℝ)^ (b-a)* (n:ℝ)^a):=mul_assoc _ _ _
      _=(B/3)* (n:ℝ)^b:=by
          rw [←𝓓 a0,sub_add_cancel]
  have fE:C*𝒝 (n:ℝ)≤ (B/3)* (n:ℝ)^b:=by
    have fw:0≤𝒝 (n:ℝ):=𝓼 fC
    have fv:𝒝 (n:ℝ)≤ (2/b)* (n:ℝ)^ (b/2):=by
      have h1:𝒝 ((n:ℝ)^ (b/2))≤ (n:ℝ)^ (b/2)-1:=𝓚 (𝓌 a0 _)
      rw [Real.log_rpow a0] at h1
      have h2: (b/2)*𝒝 (n:ℝ)≤ (n:ℝ)^ (b/2):=by linarith
      have hmul:=mul_le_mul_of_nonneg_left h2 (show 0≤2/b by positivity)
      have bs: (2/b)* ((b/2)*𝒝 (n:ℝ))=𝒝 (n:ℝ):=by
        field_simp [hb.ne']
      linarith
    have hr:=cd fA fx
    have hC: |C| * (2/b)≤ (B/3)* (n:ℝ)^ (b/2):=by
      have hmul:=mul_le_mul_of_nonneg_left hr (show 0≤B/3 by linarith)
      have bs: (B/3)* (3* (|C| * (2/b))/B)= |C| * (2/b):=by
        field_simp [hB.ne']
      linarith
    calc C*𝒝 (n:ℝ)≤ |C| *𝒝 (n:ℝ):=
          mul_le_mul_of_nonneg_right (le_abs_self C) fw
      _≤ |C| * ((2/b)* (n:ℝ)^ (b/2)):=
          mul_le_mul_of_nonneg_left fv (abs_nonneg C)
      _=(|C| * (2/b))* (n:ℝ)^ (b/2):=(mul_assoc _ _ _).symm
      _≤ ((B/3)* (n:ℝ)^ (b/2))* (n:ℝ)^ (b/2):=
          mul_le_mul_of_nonneg_right hC (𝒩 a0.le _)
      _=(B/3)* ((n:ℝ)^ (b/2)* (n:ℝ)^ (b/2)):=mul_assoc _ _ _
      _=(B/3)* (n:ℝ)^b:=by
          rw [←𝓓 a0];congr 2;ring
  have fF:D≤ (B/3)* (n:ℝ)^b:=by
    have hr:=cd hb fy
    have hmul:=mul_le_mul_of_nonneg_left hr (show 0≤B/3 by linarith)
    have bs: (B/3)* (3*D/B)=D:=by field_simp [hB.ne']
    linarith
  linarith
private lemma ew (a b:ℕ) (hb:0<b):
    (a:ℝ)/ (b:ℝ)-1≤ ((a/b:ℕ):ℝ):=by
  have h1:a< (a/b+1)*b:=by
    have :=𝕴 a b
    have :=Ă a hb
    nlinarith
  have h2: (a:ℝ)< (((a/b:ℕ):ℝ)+1)* (b:ℝ):=by exact_mod_cast h1
  have a0: (0:ℝ)< (b:ℝ):=𝒾.mpr hb
  rw [sub_le_iff_le_add,div_le_iff₀ a0]
  linarith
lemma dD:
    ∃β:ℝ,0<β∧β<1∧
      ∀M:ℕ,1≤M→∀k:ℤ,¬((210:ℤ)∣k)→ ‖aa M ((k:ℝ)/210)‖ ≤β:=by
  obtain ⟨S,a0⟩:∃S:Finset ℕ,S=𝓏 1 210:=⟨_,rfl⟩
  have hS:S.Nonempty:=⟨1,by simp [a0]⟩
  let δ:ℝ:=S.inf' hS (fun r=> ‖e ((r:ℝ)/210)-1‖)
  have fy:0<δ:=by
    rw [Finset.lt_inf'_iff]
    intro r hr
    rw [a0,𝓙] at hr
    rw [norm_pos_iff,sub_ne_zero]
    intro heq
    rw [cf] at heq
    obtain ⟨q,hq⟩:=heq
    have h1: (r:ℝ)=(q:ℝ)*210:=by linarith
    have h2: (r:ℤ)=q*210:=by exact_mod_cast h1
    omega
  let bs:ℕ:=⌈4/δ⌉₊+1
  have fD:1<bs:=by
    have h1:1≤ ⌈4/δ⌉₊:=𝓁.mpr (fun h=>by
      have hle:4/δ≤ (⌈4/δ⌉₊:ℝ):=𝔘 _
      rw [h,𝔛] at hle
      have : (0:ℝ)<4/δ:=by positivity
      linarith)
    omega
  let P:Finset (ℕ×ℕ):=𝓏 1 bs×ˢ S
  have hP:P.Nonempty:=⟨(1,1),𝒱.mpr ⟨by simp [𝓙];omega,by simp [a0]⟩⟩
  let β:ℝ:=max (1/2) (P.sup' hP (fun q=> ‖aa q.1 ((q.2:ℝ)/210)‖))
  refine ⟨β,lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_, ?_⟩
  · apply max_lt (by norm_num)
    rw [Finset.sup'_lt_iff]
    intro q hq
    rw [𝒱,𝓙,a0,𝓙] at hq
    apply dk hq.1.1
    rintro ⟨m,hm⟩
    have h1: (q.2:ℝ)=(m:ℝ)*210:=by linarith
    have h2: (q.2:ℤ)=m*210:=by exact_mod_cast h1
    omega
  · intro M hM k hk
    let r:ℕ:=(k%210).toNat
    have fw:0≤k%210:=Int.emod_nonneg k (by norm_num)
    have fE:k%210<210:=Int.emod_lt_of_pos k (by norm_num)
    have fF:k%210≠0:=fun h=>hk (Int.dvd_iff_emod_eq_zero.mpr h)
    have cp:r∈S:=by rw [a0,𝓙];omega
    have hdiv: (k:ℝ)/210=(r:ℝ)/210+ ((k/210:ℤ):ℝ):=by
      have h1: (k:ℤ)=(r:ℤ)+ (k/210)*210:=by
        have h2: (r:ℤ)=k%210:=Int.toNat_of_nonneg fw
        rw [h2];linarith [Int.emod_add_mul_ediv k 210]
      have h2: (k:ℝ)=(r:ℝ)+ ((k/210:ℤ):ℝ)*210:=by exact_mod_cast h1
      linarith
    rw [hdiv,cW]
    by_cases eS:M<bs
    · have fC: (M,r)∈P:=𝒱.mpr ⟨𝓙.mpr ⟨hM,eS⟩,cp⟩
      exact le_trans (Finset.le_sup' (fun q:ℕ×ℕ=> ‖aa q.1 ((q.2:ℝ)/210)‖) fC) (le_max_right _ _)
    · push Not at eS
      refine le_trans ?_ (le_max_left _ _)
      unfold aa
      rw [norm_div,𝔖]
      let z:ℂ:=e ((r:ℝ)/210)
      have fB: (∑j∈𝒦 (M+1),z^j)* (z-1)=z^ (M+1)-1:=
        geom_sum_mul z (M+1)
      have fx: (∑j∈𝒦 (M+1),e ((j:ℝ)* ((r:ℝ)/210)))=
          ∑j∈𝒦 (M+1),z^j:=𝒠 rfl (fun j _=>d3 j _)
      rw [fx]
      have fv:‖∑j∈𝒦 (M+1),z^j‖ * ‖z-1‖ ≤2:=by
        rw [←norm_mul,fB]
        calc ‖z^ (M+1)-1‖ ≤ ‖z^ (M+1)‖ + ‖(1:ℂ)‖ :=norm_sub_le _ _
          _=1+1:=by rw [norm_pow,aX,one_pow,norm_one]
          _=2:=by norm_num
      have fA:δ≤ ‖z-1‖ :=by
        dsimp only [δ,z]
        exact Finset.inf'_le (s:=S) (f:=fun r=> ‖e ((r:ℝ)/210)-1‖) cp
      have fG:‖∑j∈𝒦 (M+1),z^j‖ ≤2/δ:=by
        rw [le_div_iff₀ fy]
        exact le_trans (mul_le_mul_of_nonneg_left fA (norm_nonneg _)) fv
      have fH:4/δ≤ ((M+1:ℕ):ℝ):=by
        have h1:4/δ≤ (⌈4/δ⌉₊:ℝ):=𝔘 _
        have h2: (⌈4/δ⌉₊:ℝ)≤ ((M+1:ℕ):ℝ):=by exact_mod_cast (show ⌈4/δ⌉₊≤M+1 by omega)
        linarith
      rw [div_le_iff₀ (by positivity)]
      have hmul: (1/2:ℝ)* (4/δ)≤ (1/2:ℝ)* ((M+1:ℕ):ℝ):=by linarith
      have fI: (1/2:ℝ)* (4/δ)=2/δ:=by ring
      linarith
theorem ec:
    ∃gy:ℕ,∀M n:ℕ,1≤M→ gy≤n→
      (∀Q R l:ℕ,Q*R=210→1<Q→l<R→
        (∑k∈𝒦 Q, ‖(∑j∈𝒦 (M+1),
          (Ď (𝕏* ((Real.pi/105:ℝ):ℂ))^ (k*R+l*Q))^j)/
            ((M+1:ℕ):ℂ)‖)/ĭ Q≤1- (n:ℝ)^ (-(1/10:ℝ)))→
      let m:ℕ:=⌊(1/2:ℝ)* (n:ℝ)+ (n:ℝ)^ (88/100:ℝ)⌋₊
      (∑d:Fin 4→Fin (m+1),∑c: (i:Fin 4)→Fin (d i:ℕ)→Fin (p4 i),
        let D: (i:Fin 4)→ (ZMod (p4 i))[X]:=fun i=>
          (X: (ZMod (p4 i))[X])^ (d i:ℕ)+
            ∑j:Fin (d i:ℕ),C ((c i j:ℕ):ZMod (p4 i))* (X: (ZMod (p4 i))[X])^ (j:ℕ)
        if ∀i,(D i).coeff 0≠0 then
          ⨆e: (i:Fin 4)→Fin (d i:ℕ)→Fin (p4 i),
            |(((𝒤:Finset (Fin n→Fin (M+1))).filter fun a=>
                (Green93.monicPoly fun j=> (a j:ℕ)).coeff 0≠0∧
                ∀i,D i∣ (Green93.monicPoly fun j=> (a j:ℕ)).map (𝒬 (ZMod (p4 i)))-
                  ∑j:Fin (d i:ℕ),C ((e i j:ℕ):ZMod (p4 i))*X^ (j:ℕ)).card:ℝ)/
                ((M* (M+1)^ (n-1):ℕ):ℝ)-
              1/∏i,((p4 i:ℝ)^ (d i:ℕ))|
        else 0)≤ (n:ℝ)^ (-30:ℝ):=by
  obtain ⟨β,fE,gj,g8⟩:=dD
  let fw:ℝ:=-𝒝 β
  let cp:ℝ:=𝒝 210
  have fQ:0<fw:=neg_pos.mpr (Real.log_neg fE gj)
  have fO:0<cp:=𝔝 (by norm_num)
  obtain ⟨fR,gv⟩:=bQ
    (a:=(1:ℝ)/3) (b:=(2:ℝ)/3) (A:=cp) (B:=fw) (C:=40) (D:=2*fw)
    (by norm_num) (by norm_num) fQ
  obtain ⟨fS,gw⟩:=bQ
    (a:=(1:ℝ)/10) (b:=(7:ℝ)/30) (A:=0) (B:=1) (C:=40) (D:=0)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨fT,gx⟩:=bQ
    (a:=(88:ℝ)/100) (b:=(9:ℝ)/10) (A:=cp) (B:=1) (C:=40) (D:=cp+1)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨max 81 (max fR (max fS fT)),fun M n hM hn hF=> ?_⟩
  have gB:81≤n:=le_trans (le_max_left _ _) hn
  have gC:fR≤n:=le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have gD:fS≤n:=le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
  have gE:fT≤n:=le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
  have fA:1≤n:=by omega
  have eS: (0:ℝ)< (n:ℝ):=by exact_mod_cast (show 0<n by omega)
  have fN: (1:ℝ)≤ (n:ℝ):=by exact_mod_cast fA
  have gS:=g8 M hM
  let α:ℝ:=1- (n:ℝ)^ (-(1/10:ℝ))
  have gT: (n:ℝ)^ (-(1/10:ℝ))<1:=by
    rw [𝔃 eS.le]
    have gz: (1:ℝ)< (n:ℝ)^ ((1:ℝ)/10):=
      Real.one_lt_rpow (by exact_mod_cast (show 1<n by omega)) (by norm_num)
    exact inv_lt_one_of_one_lt₀ gz
  have fx:0<α:=by dsimp only [α];linarith
  have gh:α<1:=by
    dsimp only [α]
    have :0< (n:ℝ)^ (-(1/10:ℝ)):=𝓌 eS _
    linarith
  let cα:ℝ:=-𝒝 α
  have fC: (n:ℝ)^ (-(1/10:ℝ))≤cα:=by
    have gA:=𝓚 fx
    dsimp only [cα,α] at gA⊢;linarith
  have gU:0<cα:=lt_of_lt_of_le (𝓌 eS _) fC
  have gR:∀Q R l:ℕ,Q*R=210→1<Q→l<R→
      ∑k∈𝒦 Q, ‖aa M ((k:ℝ)/Q+ (l:ℝ)/R)‖ ^1≤
        α* (Q:ℝ)^ (1- (1/2:ℝ)):=by
    intro Q R l fU hQ hl
    have gp: (0:ℝ)< (Q:ℝ):=𝒾.mpr (by omega)
    have g1:0<ĭ (Q:ℝ):=Real.sqrt_pos.mpr gp
    have h:=hF Q R l fU hQ hl
    rw [div_le_iff₀ g1] at h
    have g7:ĭ (Q:ℝ)=(Q:ℝ)^ (1- (1/2:ℝ)):=by
      rw [Real.sqrt_eq_rpow];norm_num
    rw [g7] at h
    refine le_trans ?_ h
    apply le_of_eq
    apply 𝒠 rfl
    intro k _
    rw [pow_one]
    congr 1
    simp only [aa]
    apply congrArg (· / ((M+1:ℕ):ℂ))
    apply 𝒠 rfl
    intro j _
    rw [eR fU,←d3]
  dsimp only
  set bs:ℕ:=⌊(1/2:ℝ)* (n:ℝ)+ (n:ℝ)^ ((88:ℝ)/100)⌋₊
  let a0:ℕ:=(n-1)/1
  have g5:a0=n-1:=Nat.div_one _
  let L₀:ℕ:=⌊(n:ℝ)^ ((1:ℝ)/3)⌋₊
  have gm:=eb hM fA bs
  have fW:∀ℓ∈ (𝒢 (fun _:Fin 4=>𝒦 (bs+1))).filter
      (fun ℓ=>∃i,1≤ℓ i),aK M n ℓ≤ (n:ℝ)^ (-40:ℝ):=by
    intro ℓ hℓ
    rw [𝒜,𝒣] at hℓ
    obtain ⟨hℓ_lt,hℓ_pos⟩:=hℓ
    let L:ℕ:=max (ℓ 0) (max (ℓ 1) (max (ℓ 2) (ℓ 3)))
    have fG:∀i:Fin 4,ℓ i≤L:=by
      intro i;fin_cases i
      · exact le_max_left _ _
      · exact le_trans (le_max_left _ _) (le_max_right _ _)
      · exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      · exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have fP:∃i:Fin 4,ℓ i=L:=by
      rcases le_total (ℓ 2) (ℓ 3) with gL | gO
      · have fy:max (ℓ 2) (ℓ 3)=ℓ 3:=max_eq_right gL
        rcases le_total (ℓ 1) (ℓ 3) with gI | gN
        · have fv:max (ℓ 1) (max (ℓ 2) (ℓ 3))=ℓ 3:=by rw [fy,max_eq_right gI]
          rcases le_total (ℓ 0) (ℓ 3) with gG | gM
          · exact ⟨3,by simp [L,fv,max_eq_right gG]⟩
          · exact ⟨0,by simp [L,fv,max_eq_left gM]⟩
        · have fv:max (ℓ 1) (max (ℓ 2) (ℓ 3))=ℓ 1:=by rw [fy,max_eq_left gN]
          rcases le_total (ℓ 0) (ℓ 1) with fH | fI
          · exact ⟨1,by simp [L,fv,max_eq_right fH]⟩
          · exact ⟨0,by simp [L,fv,max_eq_left fI]⟩
      · have fy:max (ℓ 2) (ℓ 3)=ℓ 2:=max_eq_left gO
        rcases le_total (ℓ 1) (ℓ 2) with gH | gK
        · have fv:max (ℓ 1) (max (ℓ 2) (ℓ 3))=ℓ 2:=by rw [fy,max_eq_right gH]
          rcases le_total (ℓ 0) (ℓ 2) with gF | gJ
          · exact ⟨2,by simp [L,fv,max_eq_right gF]⟩
          · exact ⟨0,by simp [L,fv,max_eq_left gJ]⟩
        · have fv:max (ℓ 1) (max (ℓ 2) (ℓ 3))=ℓ 1:=by rw [fy,max_eq_left gK]
          rcases le_total (ℓ 0) (ℓ 1) with fH | fI
          · exact ⟨1,by simp [L,fv,max_eq_right fH]⟩
          · exact ⟨0,by simp [L,fv,max_eq_left fI]⟩
    have gk:1≤L:=by
      obtain ⟨i,hi⟩:=hℓ_pos;exact le_trans hi (fG i)
    have fZ:L≤bs:=by
      obtain ⟨i,hi⟩:=fP;have :=𝒸.mp (hℓ_lt i);omega
    have gg: (n:ℝ)^ (-40:ℝ)=𝒞 (-40*𝒝 (n:ℝ)):=by
      rw [𝔉 eS];ring_nf
    rw [gg]
    by_cases fJ:L≤L₀
    ·
      have gQ:=eB (n:=n) fE.le gS fG gk hℓ_pos
      have fD: (210:ℝ)^L=𝒞 ((L:ℝ)*cp):=by
        rw [←𝓉 (by norm_num : (0:ℝ)<210),←𝒯]
      have gl:β^ ((n-1)/L)=𝒞 (-((((n-1)/L:ℕ):ℝ)*fw)):=by
        rw [←𝓉 fE,←𝒯]
        congr 1;simp only [fw];ring
      refine gQ.trans ?_
      rw [fD,gl,←𝓒]
      apply 𝓋.mpr
      have fB: (L:ℝ)≤ (n:ℝ)^ ((1:ℝ)/3):=by
        have h1: (L:ℝ)≤ (L₀:ℝ):=by exact_mod_cast fJ
        exact le_trans h1 (𝔬 (𝒩 eS.le _))
      have ga: (n:ℝ)^ ((2:ℝ)/3)-2≤ (((n-1)/L:ℕ):ℝ):=by
        have h1: ((n-1:ℕ):ℝ)/ (L:ℝ)-1≤ (((n-1)/L:ℕ):ℝ):=
          ew (n-1) L (by omega)
        have hcast: ((n-1:ℕ):ℝ)=(n:ℝ)-1:=by simp [𝕘 fA]
        rw [hcast] at h1
        have g2: (0:ℝ)< (L:ℝ):=𝒾.mpr (by omega)
        have g0: (0:ℝ)< (n:ℝ)^ ((1:ℝ)/3):=𝓌 eS _
        have h2: ((n:ℝ)-1)/ (n:ℝ)^ ((1:ℝ)/3)≤ ((n:ℝ)-1)/ (L:ℝ):=
          div_le_div_of_nonneg_left (by linarith) g2 fB
        have h3: (n:ℝ)^ ((2:ℝ)/3)-1≤ ((n:ℝ)-1)/ (n:ℝ)^ ((1:ℝ)/3):=by
          rw [le_div_iff₀ g0]
          have hmul: (n:ℝ)^ ((2:ℝ)/3)* (n:ℝ)^ ((1:ℝ)/3)=(n:ℝ):=by
            rw [←𝓓 eS];norm_num
          have gW: (1:ℝ)≤ (n:ℝ)^ ((1:ℝ)/3):=Real.one_le_rpow fN (by norm_num)
          nlinarith
        linarith
      have fM:=gv n gC
      have gs: (L:ℝ)*cp≤cp* (n:ℝ)^ ((1:ℝ)/3):=by
        rw [mul_comm cp];exact mul_le_mul_of_nonneg_right fB fO.le
      have gu:fw* (n:ℝ)^ ((2:ℝ)/3)-2*fw≤ (((n-1)/L:ℕ):ℝ)*fw:=by
        have h:=mul_le_mul_of_nonneg_right ga fQ.le
        linarith [show ((n:ℝ)^ ((2:ℝ)/3)-2)*fw=fw* (n:ℝ)^ ((2:ℝ)/3)-2*fw by ring]
      linarith
    · push Not at fJ
      have g9: (n:ℝ)^ ((1:ℝ)/3)< (L:ℝ):=by
        have h1: (n:ℝ)^ ((1:ℝ)/3)< (L₀:ℝ)+1:=𝔚 _
        have h2: (L₀:ℝ)+1≤ (L:ℝ):=by exact_mod_cast fJ
        linarith
      have fK:=ea (n:=n) (s:=1) (γ:=(1:ℝ)/2)
        (le_refl 1) (le_refl _) fx.le gR fG fP
      dsimp only at fK
      by_cases gP: (L:ℝ)≤ ((1:ℝ)/2)* (a0:ℝ)
      ·
        have gr:max (0:ℝ) ((L:ℝ)- ((1:ℝ)/2)* (a0:ℝ))=0:=max_eq_left (by linarith)
        have fY:L≤a0:=by
          have : (L:ℝ)≤ (a0:ℝ):=by linarith
          exact_mod_cast this
        have gd:L≤ min (2*L) a0:=le_min (by omega) fY
        have gn:α^ (min (2*L) a0)≤α^L:=
          pow_le_pow_of_le_one fx.le gh.le gd
        refine fK.trans ?_
        rw [gr,Real.rpow_zero,one_mul]
        refine gn.trans ?_
        have fF:α^L=𝒞 (-((L:ℝ)*cα)):=by
          rw [←𝓉 fx,←𝒯]
          congr 1;simp only [cα];ring
        rw [fF]
        apply 𝓋.mpr
        have hmul: (n:ℝ)^ ((7:ℝ)/30)≤ (L:ℝ)*cα:=by
          calc (n:ℝ)^ ((7:ℝ)/30)
              =(n:ℝ)^ ((1:ℝ)/3)* (n:ℝ)^ (-(1/10:ℝ)):=by
                rw [←𝓓 eS];norm_num
            _≤ (L:ℝ)*cα:=
                mul_le_mul g9.le fC (𝒩 eS.le _) (𝒨 _)
        have fM:=gw n gD
        linarith
      ·
        push Not at gP
        have g4:max (0:ℝ) ((L:ℝ)- ((1:ℝ)/2)* (a0:ℝ))=
            (L:ℝ)- ((1:ℝ)/2)* (a0:ℝ):=max_eq_right (by linarith)
        have fX:a0≤2*L:=by
          have : (a0:ℝ)≤ ((2*L:ℕ):ℝ):=by push_cast;linarith
          exact_mod_cast this
        have gb:min (2*L) a0=a0:=min_eq_right fX
        refine fK.trans ?_
        rw [g4,gb]
        have fD: (210:ℝ)^ ((L:ℝ)- ((1:ℝ)/2)* (a0:ℝ))=𝒞 (((L:ℝ)- ((1:ℝ)/2)* (a0:ℝ))*cp):=by
          rw [𝔉 (by norm_num : (0:ℝ)<210)]
          congr 1;simp only [cp];ring
        have fF:α^a0=𝒞 (-((a0:ℝ)*cα)):=by
          rw [←𝓉 fx,←𝒯]
          congr 1;simp only [cα];ring
        rw [fD,fF,←𝓒]
        apply 𝓋.mpr
        have fL: (a0:ℝ)=(n:ℝ)-1:=by rw [g5];simp [𝕘 fA]
        have fB: (L:ℝ)≤ (1/2:ℝ)* (n:ℝ)+ (n:ℝ)^ ((88:ℝ)/100):=by
          have h1: (L:ℝ)≤ (bs:ℝ):=by exact_mod_cast fZ
          exact le_trans h1 (𝔬 (by positivity))
        have g3: (L:ℝ)- ((1:ℝ)/2)* (a0:ℝ)≤ (n:ℝ)^ ((88:ℝ)/100)+1:=by
          rw [fL];linarith
        have gs: ((L:ℝ)- ((1:ℝ)/2)* (a0:ℝ))*cp≤
            cp* (n:ℝ)^ ((88:ℝ)/100)+cp:=by
          have h:=mul_le_mul_of_nonneg_right g3 fO.le
          linarith [show ((n:ℝ)^ ((88:ℝ)/100)+1)*cp=
            cp* (n:ℝ)^ ((88:ℝ)/100)+cp by ring]
        have gu: (n:ℝ)^ ((9:ℝ)/10)-1≤ (a0:ℝ)*cα:=by
          have h1: ((n:ℝ)-1)* (n:ℝ)^ (-(1/10:ℝ))≤ (a0:ℝ)*cα:=by
            rw [fL]
            exact mul_le_mul_of_nonneg_left fC (by linarith)
          have h2: (n:ℝ)* (n:ℝ)^ (-(1/10:ℝ))=(n:ℝ)^ ((9:ℝ)/10):=by
            calc (n:ℝ)* (n:ℝ)^ (-(1/10:ℝ))
                =(n:ℝ)^ (1:ℝ)* (n:ℝ)^ (-(1/10:ℝ)):=by rw [𝔂]
              _=(n:ℝ)^ ((9:ℝ)/10):=by rw [←𝓓 eS];norm_num
          have h3: ((n:ℝ)-1)* (n:ℝ)^ (-(1/10:ℝ))=
              (n:ℝ)^ ((9:ℝ)/10)- (n:ℝ)^ (-(1/10:ℝ)):=by
            rw [sub_mul,one_mul,h2]
          linarith
        have fM:=gx n gE
        linarith
  refine gm.trans ?_
  have gf:∑ℓ∈ (𝒢 (fun _:Fin 4=>𝒦 (bs+1))).filter
      (fun ℓ=>∃i,1≤ℓ i),aK M n ℓ≤
      ((bs+1:ℝ)^4)* (n:ℝ)^ (-40:ℝ):=by
    calc ∑ℓ∈ (𝒢 (fun _:Fin 4=>𝒦 (bs+1))).filter
          (fun ℓ=>∃i,1≤ℓ i),aK M n ℓ
        ≤∑_ℓ∈ (𝒢 (fun _:Fin 4=>𝒦 (bs+1))).filter
          (fun ℓ=>∃i,1≤ℓ i),(n:ℝ)^ (-40:ℝ):=𝒥 fW
      _=(((𝒢 (fun _:Fin 4=>𝒦 (bs+1))).filter
            (fun ℓ=>∃i,1≤ℓ i)).card:ℝ)* (n:ℝ)^ (-40:ℝ):=by
          rw [𝒼,nsmul_eq_mul]
      _≤ ((bs+1:ℝ)^4)* (n:ℝ)^ (-40:ℝ):=by
          apply mul_le_mul_of_nonneg_right _ (𝒩 eS.le _)
          have gq: ((𝒢 (fun _:Fin 4=>𝒦 (bs+1))).filter
              (fun ℓ=>∃i,1≤ℓ i)).card≤ (bs+1)^4:=by
            calc ((𝒢 (fun _:Fin 4=>𝒦 (bs+1))).filter _).card
                ≤ (𝒢 (fun _:Fin 4=>𝒦 (bs+1))).card:=
                  Finset.card_filter_le _ _
              _=(bs+1)^4:=by
                  rw [𝓸];simp [𝕞]
          exact_mod_cast gq
  have g6: (bs+1:ℝ)≤3* (n:ℝ):=by
    have h1: (bs:ℝ)≤ (1/2:ℝ)* (n:ℝ)+ (n:ℝ)^ ((88:ℝ)/100):=𝔬 (by positivity)
    have h3: (n:ℝ)^ ((88:ℝ)/100)≤ (n:ℝ):=by
      calc (n:ℝ)^ ((88:ℝ)/100)≤ (n:ℝ)^ (1:ℝ):=𝒻 fN (by norm_num)
        _=(n:ℝ):=𝔂 _
    linarith
  calc ((bs+1:ℝ)^4)*
        ∑ℓ∈ (𝒢 (fun _:Fin 4=>𝒦 (bs+1))).filter
          (fun ℓ=>∃i,1≤ℓ i),aK M n ℓ
      ≤ ((bs+1:ℝ)^4)* (((bs+1:ℝ)^4)* (n:ℝ)^ (-40:ℝ)):=
        mul_le_mul_of_nonneg_left gf (by positivity)
    _=((bs+1:ℝ)^8)* (n:ℝ)^ (-40:ℝ):=by ring
    _≤ ((3* (n:ℝ))^8)* (n:ℝ)^ (-40:ℝ):=by
        apply mul_le_mul_of_nonneg_right _ (𝒩 eS.le _)
        exact pow_le_pow_left₀ (by positivity) g6 8
    _=6561* ((n:ℝ)^ (8:ℝ)* (n:ℝ)^ (-40:ℝ)):=by
        rw [mul_pow,show (3:ℝ)^8=6561 by norm_num,
          show (8:ℝ)=((8:ℕ):ℝ) by norm_num,𝓘]
        ring
    _=6561* (n:ℝ)^ (-32:ℝ):=by
        rw [←𝓓 eS];norm_num
    _≤ (n:ℝ)^ (2:ℝ)* (n:ℝ)^ (-32:ℝ):=by
        apply mul_le_mul_of_nonneg_right _ (𝒩 eS.le _)
        have gV: (81:ℝ)≤ (n:ℝ):=by exact_mod_cast gB
        rw [show (2:ℝ)=((2:ℕ):ℝ) by norm_num,𝓘]
        nlinarith
    _=(n:ℝ)^ (-30:ℝ):=by
        rw [←𝓓 eS];norm_num
end ct
open scoped BigOperators Classical
open Polynomial
namespace cu
noncomputable def aw (p d:ℕ) (c:Fin d→Fin p): (ZMod p)[X]:=
  X^d+∑j:Fin d,C ((c j:ℕ):ZMod p)*X^ (j:ℕ)
lemma cb {p d:ℕ} (c:Fin d→Fin p) {k:ℕ} (hk:k<d):
    (aw p d c).coeff k=((c ⟨k,hk⟩:ℕ):ZMod p):=by
  unfold aw
  rw [coeff_add,coeff_X_pow,if_neg (ne_of_lt hk),zero_add,finsetSum_coeff]
  simp only [coeff_C_mul,coeff_X_pow]
  rw [𝒶 ⟨k,hk⟩]
  · simp
  · intro b _ hb
    have :k≠ (b:ℕ):=fun h=>hb (Fin.ext h.symm)
    simp [this]
  · intro h;exact absurd (𝒡 _) h
lemma ca {p d:ℕ} (c:Fin d→Fin p):
    (aw p d c).coeff d=1:=by
  unfold aw
  rw [coeff_add,coeff_X_pow,if_pos rfl,finsetSum_coeff]
  have h0:∑x:Fin d,(C ((c x:ℕ):ZMod p)*X^ (x:ℕ)).coeff d=0:=by
    apply 𝓧
    intro x _
    rw [coeff_C_mul,coeff_X_pow,if_neg (ne_of_gt x.isLt),mul_zero]
  rw [h0,add_zero]
lemma cN {p d:ℕ} (c:Fin d→Fin p) {k:ℕ} (hk:d<k):
    (aw p d c).coeff k=0:=by
  unfold aw
  rw [coeff_add,coeff_X_pow,if_neg (ne_of_gt hk),zero_add,finsetSum_coeff]
  apply 𝓧
  intro x _
  rw [coeff_C_mul,coeff_X_pow,if_neg (ne_of_gt (lt_trans x.isLt hk)),mul_zero]
lemma bf {p d:ℕ} [NeZero p] [Nontrivial (ZMod p)] (c:Fin d→Fin p):
    (aw p d c).natDegree=d:=by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk;exact cN c hk
  · apply le_natDegree_of_ne_zero
    rw [ca];exact one_ne_zero
lemma f4 {p d:ℕ} [NeZero p] [Nontrivial (ZMod p)] (c:Fin d→Fin p):
    (aw p d c).Monic:=by
  rw [Monic,leadingCoeff,bf,ca]
lemma cK {p d:ℕ} [NeZero p]:𝔓 (aw p d):=by
  intro c₁ c₂ h
  funext k
  have hk:=congr_arg (fun f=>f.coeff (k:ℕ)) h
  rw [cb c₁ k.isLt,cb c₂ k.isLt] at hk
  have hv: ((c₁ k:ℕ):ZMod p).val=((c₂ k:ℕ):ZMod p).val:=congr_arg ĸ hk
  rw [đ (c₁ k).isLt,đ (c₂ k).isLt] at hv
  exact Fin.ext hv
lemma cV {p d:ℕ} [NeZero p] (f: (ZMod p)[X]) (hf:f.Monic) (hd:f.natDegree=d):
    ∃c:Fin d→Fin p,aw p d c=f:=by
  refine ⟨fun j=> ⟨(f.coeff (j:ℕ)).val,𝕡 _⟩, ?_⟩
  ext k
  by_cases bs:k<d
  · rw [cb _ bs];simp
  · by_cases heq:k=d
    · subst heq
      rw [ca,←hd,←leadingCoeff,hf.leadingCoeff]
    · have a0:d<k:=lt_of_le_of_ne (not_lt.mp bs) (Ne.symm heq)
      rw [cN _ a0]
      exact (coeff_eq_zero_of_natDegree_lt (hd▸a0)).symm
noncomputable def an (p d:ℕ):Finset (ZMod p)[X]:=
  𝒤.image (aw p d)
lemma aM {p d:ℕ} [Fact p.Prime] {f: (ZMod p)[X]}:
    f∈an p d↔f.Monic∧f.natDegree=d:=by
  constructor
  · rintro hf
    rcases 𝒳.mp hf with ⟨c,_,rfl⟩
    exact ⟨f4 c,bf c⟩
  · rintro ⟨hm,hd⟩
    rcases cV f hm hd with ⟨c,rfl⟩
    exact 𝔱 _ (𝒡 c)
lemma cS (p d:ℕ) [NeZero p]: (an p d).card=p^d:=by
  rw [an,𝓵 _ cK]
  simp [Ĩ]
noncomputable def au (p m:ℕ):Finset (ZMod p)[X]:=
  (𝒦 (m+1)).biUnion (an p)
lemma aL {p m:ℕ} [Fact p.Prime] {f: (ZMod p)[X]}:
    f∈au p m↔f.Monic∧f.natDegree≤ m:=by
  simp only [au,𝓠,𝒸,aM]
  constructor
  · rintro ⟨d,hd,hm,rfl⟩;exact ⟨hm,𝓴.mp hd⟩
  · rintro ⟨hm,hle⟩;exact ⟨f.natDegree,𝓴.mpr hle,hm,rfl⟩
noncomputable def o (p:ℕ) (f: (ZMod p)[X]):ℝ:=(p:ℝ)^f.natDegree
lemma aJ {p:ℕ} [Fact p.Prime] (f: (ZMod p)[X]):0<o p f:=
  pow_pos (𝒾.mpr (Fact.out:p.Prime).pos) _
lemma af {p:ℕ} (f: (ZMod p)[X]):0≤o p f:=by
  unfold o;positivity
lemma d5 {p:ℕ}:o p 1=1:=by
  simp [o]
lemma bh {p:ℕ} [Fact p.Prime] {f g: (ZMod p)[X]} (hf:f≠0) (hg:g≠0):
    o p (f*g)=o p f*o p g:=by
  simp only [o,natDegree_mul hf hg,pow_add]
lemma bG {p:ℕ} [Fact p.Prime] {ι:Type*} (s:Finset ι) (f:ι→ (ZMod p)[X])
    (hf:∀i∈s,f i≠0):
    o p (∏i∈s,f i)=∏i∈s,o p (f i):=by
  induction s using 𝔿 with
  | empty=>simp [d5]
  | cons a s ha ih=>
    rw [𝔒,𝔒,bh (hf a (Finset.mem_cons_self a s))]
    · rw [ih (fun i hi=>hf i (Ċ hi))]
    · exact 𝓿.mpr (fun i hi=>hf i (Ċ hi))
lemma aH {p:ℕ} [Fact p.Prime] {f: (ZMod p)[X]} (hd:1≤f.natDegree):
    (2:ℝ)≤o p f:=by
  have hp: (2:ℝ)≤p:=by exact_mod_cast (Fact.out:p.Prime).two_le
  calc (2:ℝ)=2^1:=(pow_one 2).symm
    _≤ (p:ℝ)^1:=by gcongr
    _≤ (p:ℝ)^f.natDegree:=pow_le_pow_right₀ (by linarith) hd
noncomputable def a9 (p d:ℕ):Finset (ZMod p)[X]:=
  (an p d).filter Irreducible
noncomputable def ar (p m:ℕ):Finset (ZMod p)[X]:=
  (𝒵 1 m).biUnion (a9 p)
noncomputable def Y (p m:ℕ):Finset (ZMod p)[X]:=
  (ar p m).filter (fun f=>f.coeff 0≠0)
lemma ag {p d:ℕ} [Fact p.Prime] {f: (ZMod p)[X]}:
    f∈a9 p d↔f.Monic∧f.natDegree=d∧Irreducible f:=by
  simp [a9,aM,and_assoc]
lemma aS {p m:ℕ} [Fact p.Prime] {f: (ZMod p)[X]}:
    f∈ar p m↔f.Monic∧1≤f.natDegree∧f.natDegree≤ m∧Irreducible f:=by
  simp only [ar,𝓠,𝓂,ag]
  constructor
  · rintro ⟨d,⟨h1,h2⟩,hm,rfl,hi⟩;exact ⟨hm,h1,h2,hi⟩
  · rintro ⟨hm,h1,h2,hi⟩;exact ⟨f.natDegree,⟨h1,h2⟩,hm,rfl,hi⟩
lemma a2 {p m:ℕ} [Fact p.Prime] {f: (ZMod p)[X]}:
    f∈Y p m↔f.Monic∧1≤f.natDegree∧f.natDegree≤ m∧Irreducible f∧f.coeff 0≠0:=by
  simp [Y,aS,and_assoc]
lemma dj {p:ℕ} [Fact p.Prime] {f: (ZMod p)[X]}
    (hm:f.Monic) (hi:Irreducible f):f≠X↔f.coeff 0≠0:=by
  constructor
  · intro eS h0
    have bs:X∣f:=Ā.mpr h0
    have a0:Associated f X:=(hi.dvd_iff.mp bs).resolve_left Ň
    exact eS (𝔍 hm monic_X a0)
  · intro h0 cp
    subst cp;simp at h0
lemma e7 (p d:ℕ) [Fact p.Prime] (hd:1≤d):
    d* (a9 p d).card≤p^d:=by
  have hp:1<p:=(Fact.out:p.Prime).one_lt
  have fD: (X^p^d-X: (ZMod p)[X])≠0:=
    FiniteField.X_pow_card_pow_sub_X_ne_zero (ZMod p) (ħ.mp hd) hp
  have bs:∀f∈a9 p d,f∣ (X^p^d-X: (ZMod p)[X]):=by
    intro f hf
    rcases ag.mp hf with ⟨_,fw,hi⟩
    have h1:=hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n:=d)
    have eS:Nat.card (ZMod p)=p:=by simp [Ĭ]
    rw [eS] at h1
    exact h1.mp (fw▸dvd_refl d)
  have fv:Set.Pairwise (a9 p d:Set (ZMod p)[X]) IsCoprime:=by
    intro f hf g hg fy
    rcases ag.mp hf with ⟨fB,_,a0⟩
    rcases ag.mp hg with ⟨fC,_,fA⟩
    exact (UniqueFactorizationMonoid.irreducible_iff_prime.mp a0).coprime_iff_not_dvd.mpr fun fx=>
      fy (𝔍 fB fC
        ((fA.dvd_iff.mp fx).resolve_left a0.not_isUnit).symm)
  have cp: (∏f∈a9 p d,f)∣ (X^p^d-X: (ZMod p)[X]):=𝖚 fv bs
  have fG:=𝒷 cp fD
  have fF: (X^p^d-X: (ZMod p)[X]).natDegree=p^d:=
    FiniteField.X_pow_card_pow_sub_X_natDegree_eq (ZMod p) (ħ.mp hd) hp
  have fE: (∏f∈a9 p d,f).natDegree=d* (a9 p d).card:=by
    rw [𝔅 _ _ (fun f hf=> (ag.mp hf).1.ne_zero)]
    calc ∑f∈a9 p d,f.natDegree
        =∑_f∈a9 p d,d:=𝒠 rfl (fun f hf=> (ag.mp hf).2.1)
      _=(a9 p d).card*d:=by simp
      _=d* (a9 p d).card:=mul_comm _ _
  omega
lemma c6 (p d:ℕ) [Fact p.Prime] (hd:1≤d):
    ((a9 p d).card:ℝ)≤ (p:ℝ)^d/ (d:ℝ):=by
  have a0: (0:ℝ)<d:=𝒾.mpr hd
  rw [le_div_iff₀ a0,mul_comm]
  exact_mod_cast e7 p d hd
lemma bU (p d:ℕ) [Fact p.Prime] (hd:1≤d):
    ∑I∈a9 p d,1/o p I≤1/ (d:ℝ):=by
  have h1:∑I∈a9 p d,1/o p I=((a9 p d).card:ℝ)/ (p:ℝ)^d:=by
    rw [div_eq_mul_inv,←nsmul_eq_mul,←𝒼]
    apply 𝒠 rfl
    intro I hI
    rw [one_div,o,(ag.mp hI).2.1]
  rw [h1]
  have a0: (0:ℝ)< (p:ℝ)^d:=pow_pos (𝒾.mpr (Fact.out:p.Prime).pos) d
  rw [div_le_iff₀ a0,one_div_mul_eq_div]
  exact c6 p d hd
lemma harmonic_le_one_add_log (m:ℕ) (hm:1≤ m):
    ∑d∈𝒵 1 m,(1:ℝ)/d≤1+𝒝 m:=by
  induction m with
  | zero=>omega
  | succ k ih=>
    by_cases hk:k=0
    · subst hk;simp
    · have cp:1≤k:=𝓁.mpr hk
      have eS:𝒵 1 (k+1)=insert (k+1) (𝒵 1 k):=by
        ext x;simp only [𝓂,𝓎];omega
      rw [eS,𝔁 (by simp)]
      have fy:=ih cp
      have bs: (0:ℝ)<k:=𝒾.mpr cp
      have a0: (0:ℝ)< (k+1:ℕ):=𝒾.mpr (Ę k)
      have fw: (1:ℝ)/ (k+1:ℕ)≤𝒝 (k+1:ℕ)-𝒝 k:=by
        rw [←ŀ a0.ne' bs.ne']
        have fv: (1:ℝ)- (k:ℝ)/ (k+1:ℕ)=1/ (k+1:ℕ):=by
          push_cast;field_simp;ring
        have hle:=𝓚 (div_pos bs a0)
        have fx:-𝒝 ((k:ℝ)/ (k+1:ℕ))=𝒝 ((k+1:ℕ)/ (k:ℝ)):=by
          rw [←Đ,inv_div]
        linarith
      linarith
lemma b6 (p m:ℕ) [Fact p.Prime] (hm:1≤ m):
    ∑I∈Y p m,1/o p I≤1+𝒝 m:=by
  have cp:Y p m⊆ar p m:=𝓦 _ _
  calc ∑I∈Y p m,1/o p I
      ≤∑I∈ar p m,1/o p I:=𝒭 cp (fun I _ _=>div_nonneg zero_le_one (af I))
    _=∑d∈𝒵 1 m,∑I∈a9 p d,1/o p I:=by
        rw [ar,𝓽]
        intro d₁ _ d₂ _ eS
        change Disjoint (a9 p d₁) (a9 p d₂)
        rw [𝓖]
        intro f a0 bs
        exact eS ((ag.mp a0).2.1.symm.trans (ag.mp bs).2.1)
    _≤∑d∈𝒵 1 m,(1:ℝ)/d:=𝒥 (fun d hd=>bU p d (𝓂.mp hd).1)
    _≤1+𝒝 m:=harmonic_le_one_add_log m hm
lemma bS (p m:ℕ) [Fact p.Prime]:
    ∑I∈Y p m,1/ (o p I)^2≤1:=by
  have fv:Y p m⊆ar p m:=𝓦 _ _
  have fA: (2:ℝ)≤p:=by exact_mod_cast (Fact.out:p.Prime).two_le
  calc ∑I∈Y p m,1/ (o p I)^2
      ≤∑I∈ar p m,1/ (o p I)^2:=𝒭 fv (fun I _ _=>by positivity)
    _=∑d∈𝒵 1 m,∑I∈a9 p d,1/ (o p I)^2:=by
        rw [ar,𝓽]
        intro d₁ _ d₂ _ fw
        change Disjoint (a9 p d₁) (a9 p d₂)
        rw [𝓖]
        intro f bs cp
        exact fw ((ag.mp bs).2.1.symm.trans (ag.mp cp).2.1)
    _≤∑d∈𝒵 1 m,(1/2:ℝ)^d:=by
        apply 𝒥
        intro d hd
        have a0:1≤d:=(𝓂.mp hd).1
        have fB: (0:ℝ)< (p:ℝ)^d:=pow_pos (by linarith) d
        have h1:∑I∈a9 p d,1/ (o p I)^2=
            ((a9 p d).card:ℝ)/ ((p:ℝ)^d)^2:=by
          rw [div_eq_mul_inv,←nsmul_eq_mul,←𝒼]
          apply 𝒠 rfl
          intro I hI
          rw [one_div,o,(ag.mp hI).2.1]
        rw [h1]
        have hc:=c6 p d a0
        have fy: (1:ℝ)≤d:=by exact_mod_cast a0
        calc ((a9 p d).card:ℝ)/ ((p:ℝ)^d)^2
            ≤ ((p:ℝ)^d/ (d:ℝ))/ ((p:ℝ)^d)^2:=by gcongr
          _=1/ ((d:ℝ)* (p:ℝ)^d):=by field_simp
          _≤1/ (1* (2:ℝ)^d):=by gcongr
          _=(1/2:ℝ)^d:=by rw [one_mul,one_div_pow]
    _≤1:=by
        have eS:∀k:ℕ,∑d∈𝒵 1 k,(1/2:ℝ)^d=1- (1/2:ℝ)^k:=by
          intro k
          induction k with
          | zero=>simp
          | succ k ih=>
            have fx:𝒵 1 (k+1)=insert (k+1) (𝒵 1 k):=by
              ext x;simp only [𝓂,𝓎];omega
            rw [fx,𝔁 (by simp),ih]
            ring
        rw [eS m]
        linarith [pow_nonneg (by norm_num : (0:ℝ)≤1/2) m]
lemma aE {p:ℕ} [Fact p.Prime] {f I: (ZMod p)[X]}
    (hI:I∈UniqueFactorizationMonoid.normalizedFactors f):I.Monic:=by
  have a0:=UniqueFactorizationMonoid.normalize_normalized_factor I hI
  have bs:=(UniqueFactorizationMonoid.irreducible_of_normalized_factor I hI).ne_zero
  exact (ň bs).mp a0
lemma aN {p:ℕ} [Fact p.Prime] {f: (ZMod p)[X]} (hf:f.Monic):
    (UniqueFactorizationMonoid.normalizedFactors f).prod=f:=by
  rw [UniqueFactorizationMonoid.prod_normalizedFactors_eq hf.ne_zero,hf.normalize_eq_self]
noncomputable def a1 {p:ℕ} [Fact p.Prime] (f: (ZMod p)[X]):ℕ:=
  (UniqueFactorizationMonoid.normalizedFactors f).toFinset.card
noncomputable def ai {p:ℕ} [Fact p.Prime] (f: (ZMod p)[X]):ℕ:=
  ∏I∈ (UniqueFactorizationMonoid.normalizedFactors f).toFinset,
    ((UniqueFactorizationMonoid.normalizedFactors f).count I+1)
noncomputable def Z {p:ℕ} [Fact p.Prime] (m:ℕ) (f: (ZMod p)[X]): (ZMod p)[X]:=
  ((UniqueFactorizationMonoid.normalizedFactors f).filter
    (fun I=>I.coeff 0≠0∧I.natDegree≤ m)).prod
noncomputable def ak {p:ℕ} [Fact p.Prime] (m:ℕ) (f: (ZMod p)[X]): (ZMod p)[X]:=
  ((UniqueFactorizationMonoid.normalizedFactors f).filter
    (fun I=>¬(I.coeff 0≠0∧I.natDegree≤ m))).prod
def IsSmooth {p:ℕ} [Fact p.Prime] (m:ℕ) (f: (ZMod p)[X]):Prop:=
  f.Monic∧∀I∈UniqueFactorizationMonoid.normalizedFactors f,I.coeff 0≠0∧I.natDegree≤ m
def aq {p:ℕ} [Fact p.Prime] (m:ℕ) (f: (ZMod p)[X]):Prop:=
  f.Monic∧∀I∈UniqueFactorizationMonoid.normalizedFactors f,¬(I.coeff 0≠0∧I.natDegree≤ m)
lemma ay {p:ℕ} [Fact p.Prime] (m:ℕ) (f: (ZMod p)[X]):
    (Z m f).Monic:=by
  unfold Z
  have h:=monic_multiset_prod_of_monic
    ((UniqueFactorizationMonoid.normalizedFactors f).filter (fun I=>I.coeff 0≠0∧I.natDegree≤ m))
    id (fun I hI=>aE (𝔣 hI))
  simpa using h
lemma bg {p:ℕ} [Fact p.Prime] (m:ℕ) (f: (ZMod p)[X]):
    (ak m f).Monic:=by
  unfold ak
  have h:=monic_multiset_prod_of_monic
    ((UniqueFactorizationMonoid.normalizedFactors f).filter (fun I=>¬(I.coeff 0≠0∧I.natDegree≤ m)))
    id (fun I hI=>aE (𝔣 hI))
  simpa using h
lemma b5 {p:ℕ} [Fact p.Prime] (m:ℕ) {f: (ZMod p)[X]} (hf:f.Monic):
    Z m f*ak m f=f:=by
  unfold Z ak
  rw [←𝔴,Multiset.filter_add_not,aN hf]
lemma aR {p:ℕ} [Fact p.Prime] (s:Multiset (ZMod p)[X])
    (hs:∀I∈s,I.Monic∧Irreducible I):
    UniqueFactorizationMonoid.normalizedFactors s.prod=s:=by
  rw [UniqueFactorizationMonoid.normalizedFactors_prod_eq s (fun I hI=> (hs I hI).2)]
  conv_rhs=>rw [←Multiset.map_id s]
  exact Multiset.map_congr rfl (fun I hI=> (hs I hI).1.normalize_eq_self)
lemma ax {p:ℕ} [Fact p.Prime] (m:ℕ) (f: (ZMod p)[X]):
    UniqueFactorizationMonoid.normalizedFactors (Z m f)=
      (UniqueFactorizationMonoid.normalizedFactors f).filter
        (fun I=>I.coeff 0≠0∧I.natDegree≤ m):=by
  apply aR
  intro I hI
  have a0:=𝔣 hI
  exact ⟨aE a0,
    UniqueFactorizationMonoid.irreducible_of_normalized_factor I a0⟩
lemma dt {p:ℕ} [Fact p.Prime] (m:ℕ) (f: (ZMod p)[X]):
    UniqueFactorizationMonoid.normalizedFactors (ak m f)=
      (UniqueFactorizationMonoid.normalizedFactors f).filter
        (fun I=>¬(I.coeff 0≠0∧I.natDegree≤ m)):=by
  apply aR
  intro I hI
  have a0:=𝔣 hI
  exact ⟨aE a0,
    UniqueFactorizationMonoid.irreducible_of_normalized_factor I a0⟩
lemma c3 {p:ℕ} [Fact p.Prime] (m:ℕ) (f: (ZMod p)[X]):
    IsSmooth m (Z m f):=by
  refine ⟨ay m f,fun I hI=> ?_⟩
  rw [ax] at hI
  exact (𝓔.mp hI).2
lemma c7 {p:ℕ} [Fact p.Prime] (m:ℕ) (f: (ZMod p)[X]):
    aq m (ak m f):=by
  refine ⟨bg m f,fun I hI=> ?_⟩
  rw [dt] at hI
  exact (𝓔.mp hI).2
lemma bn {p:ℕ} [Fact p.Prime] {m:ℕ} {f: (ZMod p)[X]}
    (hf:IsSmooth m f):f.coeff 0≠0:=by
  rw [←aN hf.1]
  have a0: ((UniqueFactorizationMonoid.normalizedFactors f).prod).coeff 0=
      ((UniqueFactorizationMonoid.normalizedFactors f).map (fun I=>I.coeff 0)).prod:=by
    induction (UniqueFactorizationMonoid.normalizedFactors f) using Multiset.induction_on with
    | empty=>simp
    | cons a s ih=>simp [𝓊,ih]
  rw [a0]
  exact Multiset.prod_ne_zero (fun h0=>by
    rcases Multiset.mem_map.mp h0 with ⟨I,hI,bs⟩
    exact (hf.2 I hI).1 bs)
lemma bR {p:ℕ} [Fact p.Prime] {m:ℕ} {f: (ZMod p)[X]} (hf:f.Monic):
    aq m f↔∀I∈Y p m,¬ (I∣f):=by
  constructor
  · intro hr I hI fx
    rcases a2.mp hI with ⟨cp,_,hle,a0,bs⟩
    have fA:I∈UniqueFactorizationMonoid.normalizedFactors f:=by
      have eS:normalize I=I:=cp.normalize_eq_self
      rw [←eS]
      have fy:=(UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
        a0.ne_zero hf.ne_zero).mp fx
      have fv:normalize I∈UniqueFactorizationMonoid.normalizedFactors I:=by
        rw [UniqueFactorizationMonoid.normalizedFactors_irreducible a0];simp
      exact Multiset.mem_of_le fy fv
    exact hr.2 I fA ⟨bs,hle⟩
  · intro hnot
    refine ⟨hf,fun I hI ⟨bs,hle⟩=> ?_⟩
    have cp:=aE hI
    have a0:=UniqueFactorizationMonoid.irreducible_of_normalized_factor I hI
    have fB:1≤I.natDegree:=𝓁.mpr fun h0=>by
      have fw:IsUnit I:=by
        rw [𝔌]
        exact (𝓢 a0.ne_zero).trans (by simp [h0])
      exact a0.not_isUnit fw
    exact hnot I (a2.mpr ⟨cp,fB,hle,a0,bs⟩)
      (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hI)
lemma aF {p:ℕ} [Fact p.Prime] {f g: (ZMod p)[X]}
    (hf:f.Monic) (hg:g.Monic):
    UniqueFactorizationMonoid.normalizedFactors (f*g)=
      UniqueFactorizationMonoid.normalizedFactors f+
      UniqueFactorizationMonoid.normalizedFactors g:=
  UniqueFactorizationMonoid.normalizedFactors_mul hf.ne_zero hg.ne_zero
lemma dg {p:ℕ} [Fact p.Prime] {m:ℕ} {f: (ZMod p)[X]}
    (hf:IsSmooth m f):Z m f=f:=by
  unfold Z
  rw [𝖞.mpr hf.2,aN hf.1]
lemma dn {p:ℕ} [Fact p.Prime] {m:ℕ} {f: (ZMod p)[X]}
    (hf:aq m f):ak m f=f:=by
  unfold ak
  rw [𝖞.mpr hf.2,aN hf.1]
lemma cz {p:ℕ} [Fact p.Prime] {m₁ m₂:ℕ} (hm:m₁≤ m₂)
    (f: (ZMod p)[X]):Z m₁ f∣Z m₂ f:=by
  unfold Z
  apply 𝕃
  rw [𝓷]
  intro I
  by_cases h1:I.coeff 0≠0∧I.natDegree≤ m₁
  · have h2:I.coeff 0≠0∧I.natDegree≤ m₂:=⟨h1.1,le_trans h1.2 hm⟩
    simp [h1,h2]
  · simp [h1]
lemma bD {p:ℕ} [Fact p.Prime] {f g: (ZMod p)[X]} (hf:f.Monic) (hg:g.Monic):
    a1 (f*g)≤a1 f+a1 g:=by
  unfold a1
  rw [aF hf hg,𝕨]
  exact ĕ _ _
noncomputable def aI {p:ℕ} [Fact p.Prime] (f: (ZMod p)[X]):Finset (ZMod p)[X]:=
  (au p f.natDegree).filter (fun d=>d∣f)
lemma aV {p:ℕ} [Fact p.Prime] {f d: (ZMod p)[X]} (hf:f.Monic):
    d∈aI f↔d.Monic∧d∣f:=by
  simp only [aI,𝒜,aL]
  constructor
  · rintro ⟨⟨hm,_⟩,a0⟩;exact ⟨hm,a0⟩
  · rintro ⟨hm,a0⟩;exact ⟨⟨hm,𝒷 a0 hf.ne_zero⟩,a0⟩
lemma bT {p:ℕ} [Fact p.Prime] {f: (ZMod p)[X]} (hf:f.Monic):
    (aI f).card=ai f:=by
  set sf:=UniqueFactorizationMonoid.normalizedFactors f
  set S:=sf.toFinset
  let box:Finset ((I:S)→ℕ):=𝒢 (fun I:S=>𝒦 (sf.count I.1+1))
  have fw:box.card=ai f:=by
    rw [𝓸]
    simp only [𝕞,ai]
    exact 𝔦 S (fun I=>sf.count I+1)
  have cp:∀e: (I:S)→ℕ,
      UniqueFactorizationMonoid.normalizedFactors (∏I:S,I.1^ (e I))=
        ∑I:S,𝒽 (e I) I.1:=by
    intro e
    have h1:∏I:S,I.1^ (e I)=(∑I:S,𝒽 (e I) I.1).prod:=by
      rw [𝔈];exact 𝒰 rfl (fun I _=>by simp)
    rw [h1]
    apply aR
    intro J hJ
    rcases 𝔤.mp hJ with ⟨I,_,fC⟩
    rw [𝔊 fC]
    have hI:=𝒹.mp I.2
    exact ⟨aE hI,
      UniqueFactorizationMonoid.irreducible_of_normalized_factor _ hI⟩
  rw [←fw]
  symm
  refine 𝕫 (fun (e: (I:S)→ℕ) _=>∏I:S,I.1^ (e I)) ?_ ?_ ?_
  · intro e he
    rw [aV hf]
    have eS: (∏I:S,I.1^ (e I)).Monic:=
      monic_prod_of_monic _ _ (fun I _=> (aE (𝒹.mp I.2)).pow _)
    refine ⟨eS, ?_⟩
    rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors eS.ne_zero hf.ne_zero]
    rw [cp e,𝓷]
    intro J
    rw [𝓶]
    by_cases hJ:J∈S
    · rw [𝒶 ⟨J,hJ⟩]
      · simp only [𝖄]
        have :=(𝒣.mp he) ⟨J,hJ⟩
        exact 𝓴.mp (𝒸.mp this)
      · intro I _ a0
        rw [𝒴,if_neg (fun h=>a0 (Subtype.ext h))]
      · intro h;exact absurd (𝒡 _) h
    · have h0:∑I:S,𝕐 J (𝒽 (e I) I.1)=0:=by
        apply 𝓧
        intro I _
        rw [𝒴,if_neg (fun (h:I.1=J)=>hJ (h▸I.2))]
      rw [h0];exact 𝕢 _
  · intro fx _ fy _ fB
    have bs:=congr_arg UniqueFactorizationMonoid.normalizedFactors fB
    rw [cp fx,cp fy] at bs
    funext I
    have hc:=congr_arg (𝕐 I.1) bs
    simp only [𝓶] at hc
    rw [𝒶 I (fun J _ a0=>by rw [𝒴,if_neg (fun h=>a0 (Subtype.ext h))]) (fun h=>absurd (𝒡 _) h),𝒶 I (fun J _ a0=>by rw [𝒴,if_neg (fun h=>a0 (Subtype.ext h))]) (fun h=>absurd (𝒡 _) h)] at hc
    simpa using hc
  · intro d hd
    rcases (aV hf).mp hd with ⟨fv,fA⟩
    have hle:=(UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
      fv.ne_zero hf.ne_zero).mp fA
    refine ⟨fun I=> (UniqueFactorizationMonoid.normalizedFactors d).count I.1, ?_, ?_⟩
    · rw [𝒣]
      intro I
      exact 𝒸.mpr (𝓴.mpr (𝓷.mp hle I.1))
    · have h1:∏I:S,I.1^ ((UniqueFactorizationMonoid.normalizedFactors d).count I.1)=
          (∑I:S,𝒽 ((UniqueFactorizationMonoid.normalizedFactors d).count I.1) I.1).prod:=by
        rw [𝔈];exact 𝒰 rfl (fun I _=>by simp)
      rw [h1]
      have bs:∑I:S,𝒽 ((UniqueFactorizationMonoid.normalizedFactors d).count I.1) I.1=
          UniqueFactorizationMonoid.normalizedFactors d:=by
        ext J
        rw [𝓶]
        by_cases hJ:J∈S
        · rw [𝒶 ⟨J,hJ⟩]
          · simp
          · intro I _ a0
            rw [𝒴,if_neg (fun h=>a0 (Subtype.ext h))]
          · intro h;exact absurd (𝒡 _) h
        · have h0: (UniqueFactorizationMonoid.normalizedFactors d).count J=0:=ě ((𝓷.mp hle J).trans
              (le_of_eq (𝔏.mpr (by simpa [S] using hJ))))
          rw [h0]
          apply 𝓧
          intro I _
          rw [𝒴,if_neg (fun (h:I.1=J)=>hJ (h▸I.2))]
      rw [bs,aN fv]
def p4:Fin 4→ℕ:= ![2,3,5,7]
instance aW (i:Fin 4):Fact (p4 i).Prime:=by
  fin_cases i<;>exact ⟨by decide⟩
noncomputable def a5 (M n:ℕ):Finset (Fin n→Fin (M+1)):=
  𝒤.filter fun a=> (Green93.monicPoly fun j=> (a j:ℕ)).coeff 0≠0
lemma c1 {M n:ℕ} (hn:1≤n) (a:Fin n→Fin (M+1)):
    (Green93.monicPoly fun j=> (a j:ℕ)).coeff 0=((a ⟨0,hn⟩:ℕ):ℤ):=by
  unfold Green93.monicPoly
  rw [coeff_add,coeff_X_pow,if_neg (Nat.ne_of_lt hn),zero_add,finsetSum_coeff]
  simp only [coeff_C_mul,coeff_X_pow]
  rw [𝒶 ⟨0,hn⟩]
  · simp
  · intro b _ hb
    have : (0:ℕ)≠ (b:ℕ):=fun h=>hb (Fin.ext h.symm)
    simp [this]
  · intro h;exact absurd (𝒡 _) h
lemma eE {M n:ℕ} (hn:1≤n):
    (a5 M n).card=M* (M+1)^ (n-1):=by
  have h1:a5 M n=
      𝒤.filter (fun a:Fin n→Fin (M+1)=> (a ⟨0,hn⟩:ℕ)≠0):=by
    ext a
    simp [a5,c1 hn]
  rw [h1]
  have fv: (𝒤.filter (fun a:Fin n→Fin (M+1)=> (a ⟨0,hn⟩:ℕ)≠0))=𝒢 (fun j:Fin n=>
        if j=⟨0,hn⟩ then 𝒤.filter (fun x:Fin (M+1)=> (x:ℕ)≠0)
        else 𝒤):=by
    ext a
    simp only [𝒜,𝒡,true_and,𝒣]
    constructor
    · intro ha j
      split_ifs with hj
      · subst hj;exact 𝒜.mpr ⟨𝒡 _,ha⟩
      · exact 𝒡 _
    · intro h
      have h0:=h ⟨0,hn⟩
      rw [if_pos rfl] at h0
      exact (𝒜.mp h0).2
  rw [fv,𝓸]
  have bs: (∏j:Fin n,
      (if j=⟨0,hn⟩ then 𝒤.filter (fun x:Fin (M+1)=> (x:ℕ)≠0) else 𝒤).card)=
      ∏j:Fin n,
        if j=⟨0,hn⟩ then (𝒤.filter (fun x:Fin (M+1)=> (x:ℕ)≠0)).card
        else (𝒤:Finset (Fin (M+1))).card:=by
    apply 𝒰 rfl;intro j _;split_ifs <;>rfl
  rw [bs,𝕪,𝓑,𝓑]
  have a0: (𝒤.filter (fun x:Fin n=>x=⟨0,hn⟩)).card=1:=by
    have :𝒤.filter (fun x:Fin n=>x=⟨0,hn⟩)={⟨0,hn⟩}:=by ext x;simp only [𝒜,𝒡,true_and,𝓲]
    rw [this];simp
  rw [a0,pow_one,𝓅,𝓈]
  have cp: (𝒤.filter (fun x:Fin (M+1)=> (x:ℕ)≠0)).card=M:=by
    have : (𝒤.filter (fun x:Fin (M+1)=> (x:ℕ)≠0))=
        𝒤.erase (0:Fin (M+1)):=by
      ext x;simp only [𝒜,𝒡,true_and,𝓗,and_true,ne_eq,Fin.ext_iff,Fin.val_zero]
    rw [this,𝓡 (𝒡 _),𝓅,𝓈]
    omega
  have eS: (𝒤.filter (fun x:Fin n=>x≠ ⟨0,hn⟩)).card=n-1:=by
    have : (𝒤.filter (fun x:Fin n=>x≠ ⟨0,hn⟩))=
        𝒤.erase ⟨0,hn⟩:=by
      ext x;simp
    rw [this,𝓡 (𝒡 _),𝓅,𝓈]
  rw [cp,eS]
noncomputable def W (M n:ℕ) (P: (Fin n→Fin (M+1))→Prop):ℝ:=
  (((a5 M n).filter P).card:ℝ)/ ((M* (M+1)^ (n-1):ℕ):ℝ)
lemma aZ (M n:ℕ) {P Q: (Fin n→Fin (M+1))→Prop}
    (h:∀a∈a5 M n,P a→Q a):W M n P≤W M n Q:=by
  unfold W
  apply div_le_div_of_nonneg_right _ (𝒨 _)
  exact_mod_cast 𝓣 (fun a ha=>
    𝒜.mpr ⟨(𝒜.mp ha).1,h a (𝒜.mp ha).1 (𝒜.mp ha).2⟩)
lemma bE (M n:ℕ) (P Q: (Fin n→Fin (M+1))→Prop):
    W M n (fun a=>P a∨Q a)≤W M n P+W M n Q:=by
  unfold W
  rw [←add_div]
  apply div_le_div_of_nonneg_right _ (𝒨 _)
  rw [←𝕰]
  apply (ģ (α:=ℝ)).mpr
  refine (𝓣 ?_).trans (ĕ _ _)
  intro a ha
  simp only [𝒜,𝕥] at ha⊢
  rcases ha.2 with hp | hq
  · left;exact ⟨ha.1,hp⟩
  · right;exact ⟨ha.1,hq⟩
lemma aT {ι:Type*} (M n:ℕ) (s:Finset ι)
    (P:ι→ (Fin n→Fin (M+1))→Prop):
    W M n (fun a=>∃i∈s,P i a)≤∑i∈s,W M n (P i):=by
  unfold W
  rw [←𝔔]
  apply div_le_div_of_nonneg_right _ (𝒨 _)
  rw [←ł]
  apply (ģ (α:=ℝ)).mpr
  refine (𝓣 ?_).trans Finset.card_biUnion_le
  intro a ha
  simp only [𝒜,𝓠] at ha⊢
  rcases ha.2 with ⟨i,hi,hP⟩
  exact ⟨i,hi,ha.1,hP⟩
noncomputable def O (p:ℕ) {M n:ℕ} (a:Fin n→Fin (M+1)): (ZMod p)[X]:=
  (Green93.monicPoly fun j=> (a j:ℕ)).map (𝒬 (ZMod p))
lemma cM {M n:ℕ} (a:Fin n→Fin (M+1)):
    (Green93.monicPoly fun j=> (a j:ℕ)).Monic:=by
  unfold Green93.monicPoly
  have a0: (∑j:Fin n,C ((a j:ℕ):ℤ)*X^ (j:ℕ)).degree< (X^n:ℤ[X]).degree:=by
    rw [𝔗]
    apply lt_of_le_of_lt (𝖎 _ _)
    exact (Ĥ (WithBot.bot_lt_coe n)).mpr fun j _=>
      calc (C ((a j:ℕ):ℤ)*X^ (j:ℕ)).degree
          ≤ (C ((a j:ℕ):ℤ)).degree+ (X^ (j:ℕ)).degree:=𝖐 _ _
        _≤0+ (j:ℕ):=by
            gcongr
            · exact 𝖙
            · rw [𝔗]
        _=(j:ℕ):=zero_add _
        _<n:=WithBot.coe_lt_coe.mpr j.isLt
  exact (monic_X_pow n).add_of_left a0
lemma ba (p:ℕ) [Fact p.Prime] {M n:ℕ} (a:Fin n→Fin (M+1)):
    (O p a).Monic:=
  (cM a).map (𝒬 (ZMod p))
lemma cO (p:ℕ) {M n:ℕ} (a:Fin n→Fin (M+1)) {k:ℕ} (hk:k<n):
    (O p a).coeff k=((a ⟨k,hk⟩:ℕ):ZMod p):=by
  unfold O Green93.monicPoly
  rw [Polynomial.coeff_map,coeff_add,coeff_X_pow,if_neg (ne_of_lt hk),zero_add,finsetSum_coeff]
  simp only [coeff_C_mul,coeff_X_pow]
  rw [𝒶 ⟨k,hk⟩]
  · simp
  · intro b _ hb
    have :k≠ (b:ℕ):=fun h=>hb (Fin.ext h.symm)
    simp [this]
  · intro h;exact absurd (𝒡 _) h
lemma eF (p:ℕ) [Fact p.Prime] {M n:ℕ} (a:Fin n→Fin (M+1)):
    (O p a).natDegree=n:=by
  rw [O,(cM a).natDegree_map]
  unfold Green93.monicPoly
  have a0: (∑j:Fin n,C ((a j:ℕ):ℤ)*X^ (j:ℕ)).degree< (X^n:ℤ[X]).degree:=by
    rw [𝔗]
    apply lt_of_le_of_lt (𝖎 _ _)
    exact (Ĥ (WithBot.bot_lt_coe n)).mpr fun j _=>
      calc (C ((a j:ℕ):ℤ)*X^ (j:ℕ)).degree
          ≤ (C ((a j:ℕ):ℤ)).degree+ (X^ (j:ℕ)).degree:=𝖐 _ _
        _≤0+ (j:ℕ):=by
            gcongr
            · exact 𝖙
            · rw [𝔗]
        _=(j:ℕ):=zero_add _
        _<n:=WithBot.coe_lt_coe.mpr j.isLt
  rw [𝕚 a0,𝔑]
lemma eC {M n p ν:ℕ} [Fact p.Prime] (hM:1≤M) (hn:1≤n) (fY:1≤ν):
    W M n (fun a=> (X: (ZMod p)[X])^ν∣O p a)≤ (2/3:ℝ)^ (ν-1):=by
  by_cases fJ:n<ν
  · have fG: (a5 M n).filter (fun a=> (X: (ZMod p)[X])^ν∣O p a)= ∅ :=by
      rw [𝔧]
      intro a _ fF
      have hle:=𝒷 fF (ba p a).ne_zero
      rw [𝔑,eF] at hle
      omega
    unfold W
    rw [fG,Finset.card_empty,𝔛,zero_div]
    positivity
  · have eS:ν≤n:=not_lt.mp fJ
    have fy:∀a:Fin n→Fin (M+1),
        ((X: (ZMod p)[X])^ν∣O p a)↔∀j:Fin n,(j:ℕ)<ν→p∣ (a j:ℕ):=by
      intro a
      rw [Polynomial.X_pow_dvd_iff]
      constructor
      · intro h j hj
        have h0:=h (j:ℕ) hj
        rw [cO p a j.isLt] at h0
        exact (Ć (a j:ℕ) p).mp h0
      · intro h k hk
        have fw:k<n:=lt_of_lt_of_le hk eS
        rw [cO p a fw]
        exact (Ć _ p).mpr (h ⟨k,fw⟩ hk)
    have fC: (a5 M n).filter (fun a=> (X: (ZMod p)[X])^ν∣O p a)=𝒢 (fun j:Fin n=>
          if (j:ℕ)=0 then 𝒤.filter (fun x:Fin (M+1)=> (x:ℕ)≠0∧p∣ (x:ℕ))
          else if (j:ℕ)<ν then 𝒤.filter (fun x:Fin (M+1)=>p∣ (x:ℕ))
          else 𝒤):=by
      ext a
      simp only [𝒜,a5,𝒡,true_and,
        c1 hn,fy,𝒣]
      constructor
      · rintro ⟨fL,hdiv⟩ j
        have fD: (a ⟨0,hn⟩:ℕ)≠0:=by exact_mod_cast fL
        split_ifs with a0 fv
        · have fO:j=⟨0,hn⟩:=Fin.ext a0
          subst fO
          exact 𝒜.mpr ⟨𝒡 _,fD,hdiv ⟨0,hn⟩ (by omega)⟩
        · exact 𝒜.mpr ⟨𝒡 _,hdiv j fv⟩
        · exact 𝒡 _
      · intro h
        refine ⟨?_, ?_⟩
        · have h0:=h ⟨0,hn⟩
          rw [if_pos rfl] at h0
          exact_mod_cast (𝒜.mp h0).2.1
        · intro j hj
          have bs:=h j
          by_cases a0: (j:ℕ)=0
          · rw [if_pos a0] at bs
            exact (𝒜.mp bs).2.2
          · rw [if_neg a0,if_pos hj] at bs
            exact (𝒜.mp bs).2
    have fU: (𝒤.filter (fun x:Fin (M+1)=>p∣ (x:ℕ))).card≤
        M/p+1:=by
      have fI: (𝒤.filter (fun x:Fin (M+1)=>p∣ (x:ℕ))).card≤
          ((𝒦 (M/p+1)).image (fun k=>k*p)).card:=by
        have cp: (𝒤.filter (fun x:Fin (M+1)=>p∣ (x:ℕ))).image (fun x:Fin (M+1)=> (x:ℕ))⊆
            (𝒦 (M/p+1)).image (fun k=>k*p):=by
          intro y hy
          rcases 𝒳.mp hy with ⟨x,hx,rfl⟩
          rcases (𝒜.mp hx).2 with ⟨k,hk⟩
          refine 𝒳.mpr ⟨k,𝒸.mpr ?_,by rw [mul_comm];exact hk.symm⟩
          have fS:0<p:=(Fact.out:p.Prime).pos
          have fX: (x:ℕ)≤M:=𝓴.mp x.isLt
          have fQ:k*p≤M:=by rw [mul_comm];linarith
          exact 𝓴.mpr ((Nat.le_div_iff_mul_le fS).mpr fQ)
        calc (𝒤.filter (fun x:Fin (M+1)=>p∣ (x:ℕ))).card
            =((𝒤.filter (fun x:Fin (M+1)=>p∣ (x:ℕ))).image (fun x:Fin (M+1)=> (x:ℕ))).card:=
              (𝓵 _ Fin.val_injective).symm
          _≤ ((𝒦 (M/p+1)).image (fun k=>k*p)).card:=𝓣 cp
      exact fI.trans (Finset.card_image_le.trans (by simp))
    have fB: ((M/p+1:ℕ):ℝ)/ ((M+1:ℕ):ℝ)≤2/3:=by
      have fT:2≤p:=(Fact.out:p.Prime).two_le
      have fW:M/p≤M/2:=Nat.div_le_div_left fT (by norm_num)
      have h3: (M/p+1)*3≤2* (M+1):=by omega
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      exact_mod_cast h3
    have fx: (𝒤.filter (fun x:Fin (M+1)=> (x:ℕ)≠0∧p∣ (x:ℕ))).card≤M:=by
      have cp:𝒤.filter (fun x:Fin (M+1)=> (x:ℕ)≠0∧p∣ (x:ℕ))⊆
          𝒤.erase (0:Fin (M+1)):=by
        intro x hx
        simp only [𝒜,𝓗,𝒡,and_true] at hx⊢
        intro h0;exact hx.2.1 (by simp [h0])
      calc _≤ (𝒤.erase (0:Fin (M+1))).card:=𝓣 cp
        _=M:=by rw [𝓡 (𝒡 _),𝓅,𝓈];omega
    unfold W
    rw [fC,𝓸]
    have fE: ((M* (M+1)^ (n-1):ℕ):ℝ)=
        ∏j:Fin n,if (j:ℕ)=0 then (M:ℝ) else ((M+1:ℕ):ℝ):=by
      rw [𝕪]
      have fM: (𝒤.filter (fun j:Fin n=> (j:ℕ)=0)).card=1:=by
        have :𝒤.filter (fun j:Fin n=> (j:ℕ)=0)={⟨0,hn⟩}:=by
          ext j;simp [Fin.ext_iff]
        rw [this];simp
      have fN: (𝒤.filter (fun j:Fin n=>¬(j:ℕ)=0)).card=n-1:=by
        have :𝒤.filter (fun j:Fin n=>¬(j:ℕ)=0)=𝒤.erase ⟨0,hn⟩:=by
          ext j;simp [Fin.ext_iff]
        rw [this,𝓡 (𝒡 _),𝓅,𝓈]
      simp [𝓑,fM,fN]
    rw [𝕧,fE,←𝔎]
    have hbound:∏j:Fin n,
        (((if (j:ℕ)=0 then 𝒤.filter (fun x:Fin (M+1)=> (x:ℕ)≠0∧p∣ (x:ℕ))
          else if (j:ℕ)<ν then 𝒤.filter (fun x:Fin (M+1)=>p∣ (x:ℕ))
          else 𝒤).card:ℝ)/
          (if (j:ℕ)=0 then (M:ℝ) else ((M+1:ℕ):ℝ)))≤
        ∏j:Fin n,if (j:ℕ)=0 then (1:ℝ) else if (j:ℕ)<ν then (2/3:ℝ) else 1:=by
      apply 𝓃
      · intro j _;positivity
      · intro j _
        split_ifs with a0 fv
        · rw [div_le_one (by positivity)];exact_mod_cast fx
        · calc ((𝒤.filter (fun x:Fin (M+1)=>p∣ (x:ℕ))).card:ℝ)/ ((M+1:ℕ):ℝ)
              ≤ ((M/p+1:ℕ):ℝ)/ ((M+1:ℕ):ℝ):=by gcongr
            _≤2/3:=fB
        · rw [𝓅,𝓈,div_self (by positivity)]
    refine hbound.trans (le_of_eq ?_)
    have fA: (𝒤.filter (fun j:Fin n=> (j:ℕ)≠0∧ (j:ℕ)<ν)).card=ν-1:=by
      have fH:𝒤.filter (fun j:Fin n=> (j:ℕ)≠0∧ (j:ℕ)<ν)=
          (𝓏 1 ν).attach.image (fun k=> ⟨k.1,lt_of_lt_of_le (𝓙.mp k.2).2 eS⟩):=by
        ext j
        simp only [𝒜,𝒡,true_and,𝒳,Finset.mem_attach]
        constructor
        · rintro ⟨h0,fR⟩
          exact ⟨⟨j.1,𝓙.mpr ⟨𝓁.mpr h0,fR⟩⟩,rfl⟩
        · rintro ⟨⟨k,hk⟩,fK⟩
          have fP: (j:ℕ)=k:=congr_arg Fin.val fK.symm
          rw [fP]
          rcases 𝓙.mp hk with ⟨h1,h2⟩
          exact ⟨by omega,h2⟩
      rw [fH,𝓵]
      · simp
      · intro a b hab
        exact Subtype.ext (congr_arg Fin.val hab)
    calc ∏j:Fin n,(if (j:ℕ)=0 then (1:ℝ) else if (j:ℕ)<ν then (2/3:ℝ) else 1)
        =∏j:Fin n,(if (j:ℕ)≠0∧ (j:ℕ)<ν then (2/3:ℝ) else 1):=by
          apply 𝒰 rfl
          intro j _;split_ifs <;>simp_all
      _=(2/3:ℝ)^ (ν-1):=by
          rw [𝕪,𝔟,mul_one,𝓑,fA]
noncomputable def aP (M n m:ℕ) (d:Fin 4→Fin (m+1))
    (c: (i:Fin 4)→Fin (d i:ℕ)→Fin (p4 i)):ℝ:=
  let D: (i:Fin 4)→ (ZMod (p4 i))[X]:=fun i=>aw (p4 i) (d i:ℕ) (c i)
  if ∀i,(D i).coeff 0≠0 then
    ⨆e: (i:Fin 4)→Fin (d i:ℕ)→Fin (p4 i),
      |(((𝒤:Finset (Fin n→Fin (M+1))).filter fun a=>
          (Green93.monicPoly fun j=> (a j:ℕ)).coeff 0≠0∧
          ∀i,D i∣ (Green93.monicPoly fun j=> (a j:ℕ)).map (𝒬 (ZMod (p4 i)))-
            ∑j:Fin (d i:ℕ),C ((e i j:ℕ):ZMod (p4 i))*X^ (j:ℕ)).card:ℝ)/
          ((M* (M+1)^ (n-1):ℕ):ℝ)-
        1/∏i,((p4 i:ℝ)^ (d i:ℕ))|
  else 0
noncomputable def a8 (M n m:ℕ):ℝ:=
  ∑d:Fin 4→Fin (m+1),∑c: (i:Fin 4)→Fin (d i:ℕ)→Fin (p4 i),aP M n m d c
lemma b7 (M n m:ℕ) (d:Fin 4→Fin (m+1))
    (c: (i:Fin 4)→Fin (d i:ℕ)→Fin (p4 i)):0≤aP M n m d c:=by
  unfold aP
  dsimp only
  split_ifs
  · let f: ((i:Fin 4)→Fin (d i:ℕ)→Fin (p4 i))→ℝ:=fun e=>
      |(((𝒤:Finset (Fin n→Fin (M+1))).filter fun a=>
          (Green93.monicPoly fun j=> (a j:ℕ)).coeff 0≠0∧
          ∀i,aw (p4 i) (d i:ℕ) (c i)∣
            (Green93.monicPoly fun j=> (a j:ℕ)).map (𝒬 (ZMod (p4 i)))-
            ∑j:Fin (d i:ℕ),C ((e i j:ℕ):ZMod (p4 i))*X^ (j:ℕ)).card:ℝ)/
          ((M* (M+1)^ (n-1):ℕ):ℝ)-
        1/∏i,((p4 i:ℝ)^ (d i:ℕ))|
    let e0: (i:Fin 4)→Fin (d i:ℕ)→Fin (p4 i):=fun i _=> ⟨0,(aW i).out.pos⟩
    exact le_trans (abs_nonneg _) (le_ciSup (f:=f) (Ĵ f).bddAbove e0)
  · exact le_rfl
lemma cv (M n m:ℕ)
    (S:Finset ((i:Fin 4)→ (ZMod (p4 i))[X]))
    (hS:∀D∈S,∀i,(D i).Monic∧ (D i).natDegree≤ m∧ (D i).coeff 0≠0):
    ∑D∈S, |W M n (fun a=>∀i,D i∣O (p4 i) a)-1/∏i,o (p4 i) (D i)| ≤
      a8 M n m:=by
  let a0: ((d:Fin 4→Fin (m+1))× ((i:Fin 4)→Fin (d i:ℕ)→Fin (p4 i)))→
      ((i:Fin 4)→ (ZMod (p4 i))[X]):=
    fun ⟨d,c⟩ i=>aw (p4 i) (d i:ℕ) (c i)
  have hinj:𝔓 a0:=by
    rintro ⟨d₁,c₁⟩ ⟨d₂,c₂⟩ h
    have hd:d₁=d₂:=by
      funext i
      have hi:=congr_fun h i
      have bs:=congr_arg 𝔕 hi
      dsimp only [a0] at bs
      rw [bf,bf] at bs
      exact Fin.ext bs
    subst hd
    congr 1
    funext i
    exact cK (congr_fun h i)
  have fw:∀D∈S,∃x,a0 x=D:=by
    intro D hD
    let d:Fin 4→Fin (m+1):=fun i=> ⟨(D i).natDegree,𝓴.mpr (hS D hD i).2.1⟩
    have hc:∀i,∃ci:Fin (d i:ℕ)→Fin (p4 i),aw (p4 i) (d i:ℕ) ci=D i:=
      fun i=>cV (D i) (hS D hD i).1 rfl
    choose c hc using hc
    exact ⟨⟨d,c⟩,funext hc⟩
  let T:Finset ((d:Fin 4→Fin (m+1))× ((i:Fin 4)→Fin (d i:ℕ)→Fin (p4 i))):=
    𝒤.filter (fun x=>a0 x∈S)
  have fx:∑D∈S, |W M n (fun a=>∀i,D i∣O (p4 i) a)-1/∏i,o (p4 i) (D i)| =
      ∑x∈T, |W M n (fun a=>∀i,a0 x i∣O (p4 i) a)-1/∏i,o (p4 i) (a0 x i)| :=by
    symm
    apply 𝓱 (fun x _=>a0 x)
    · intro x hx;exact (𝒜.mp hx).2
    · intro x₁ _ fy _ h;exact hinj h
    · intro D hD
      rcases fw D hD with ⟨x,rfl⟩
      exact ⟨x,𝒜.mpr ⟨𝒡 _,hD⟩,rfl⟩
    · intro _ _;rfl
  rw [fx]
  have cp:∀x∈T,
      |W M n (fun a=>∀i,a0 x i∣O (p4 i) a)-1/∏i,o (p4 i) (a0 x i)| ≤
        aP M n m x.1 x.2:=by
    rintro ⟨d,c⟩ hx
    have hD:=hS _ (𝒜.mp hx).2
    unfold aP
    dsimp only
    rw [if_pos (fun i=> (hD i).2.2)]
    let e0: (i:Fin 4)→Fin (d i:ℕ)→Fin (p4 i):=fun i _=> ⟨0,(aW i).out.pos⟩
    have fv:W M n (fun a=>∀i,a0 ⟨d,c⟩ i∣O (p4 i) a)=
        (((𝒤:Finset (Fin n→Fin (M+1))).filter fun a=>
            (Green93.monicPoly fun j=> (a j:ℕ)).coeff 0≠0∧
            ∀i,aw (p4 i) (d i:ℕ) (c i)∣
              (Green93.monicPoly fun j=> (a j:ℕ)).map (𝒬 (ZMod (p4 i)))-
              ∑j:Fin (d i:ℕ),C ((e0 i j:ℕ):ZMod (p4 i))*X^ (j:ℕ)).card:ℝ)/
          ((M* (M+1)^ (n-1):ℕ):ℝ):=by
      unfold W a5 O
      congr 3
      ext a
      simp only [𝒜,𝒡,true_and,a0,e0]
      simp
    have eS:∏i,o (p4 i) (a0 ⟨d,c⟩ i)=∏i,((p4 i:ℝ)^ (d i:ℕ)):=by
      apply 𝒰 rfl
      intro i _
      dsimp only [a0]
      rw [o,bf]
    rw [fv,eS]
    let f: ((i:Fin 4)→Fin (d i:ℕ)→Fin (p4 i))→ℝ:=fun e=>
      |(((𝒤:Finset (Fin n→Fin (M+1))).filter fun a=>
          (Green93.monicPoly fun j=> (a j:ℕ)).coeff 0≠0∧
          ∀i,aw (p4 i) (d i:ℕ) (c i)∣
            (Green93.monicPoly fun j=> (a j:ℕ)).map (𝒬 (ZMod (p4 i)))-
            ∑j:Fin (d i:ℕ),C ((e i j:ℕ):ZMod (p4 i))*X^ (j:ℕ)).card:ℝ)/
          ((M* (M+1)^ (n-1):ℕ):ℝ)-
        1/∏i,((p4 i:ℝ)^ (d i:ℕ))|
    exact le_ciSup (f:=f) (Ĵ f).bddAbove e0
  calc ∑x∈T, |W M n (fun a=>∀i,a0 x i∣O (p4 i) a)-1/∏i,o (p4 i) (a0 x i)|
      ≤∑x∈T,aP M n m x.1 x.2:=𝒥 cp
    _≤∑x: (d:Fin 4→Fin (m+1))× ((i:Fin 4)→Fin (d i:ℕ)→Fin (p4 i)),
          aP M n m x.1 x.2:=𝒭 (𝕽 _) (fun x _ _=>b7 M n m x.1 x.2)
    _=a8 M n m:=by
        rw [Fintype.sum_sigma,a8]
lemma bJ (M n m:ℕ) (i₀:Fin 4)
    (S:Finset (ZMod (p4 i₀))[X])
    (hS:∀D∈S,D.Monic∧D.natDegree≤ m∧D.coeff 0≠0):
    ∑D∈S, |W M n (fun a=>D∣O (p4 i₀) a)-1/o (p4 i₀) D| ≤a8 M n m:=by
  let embed: (ZMod (p4 i₀))[X]→ ((i:Fin 4)→ (ZMod (p4 i))[X]):=
    fun D i=>if h:i=i₀ then h▸D else 1
  have hinj:𝔓 embed:=by
    intro D₁ D₂ h
    have hi:=congr_fun h i₀
    simpa [embed] using hi
  have bs:∀E∈S.image embed,∀i,(E i).Monic∧ (E i).natDegree≤ m∧ (E i).coeff 0≠0:=by
    intro E hE i
    rcases 𝒳.mp hE with ⟨D,hD,rfl⟩
    dsimp only [embed]
    split_ifs with h
    · subst h;exact hS D hD
    · exact ⟨monic_one,by simp,by simp⟩
  have hbound:=cv M n m (S.image embed) bs
  rw [𝓾 (fun x _ y _ h=>hinj h)] at hbound
  refine le_trans (le_of_eq ?_) hbound
  apply 𝒠 rfl
  intro D _
  have h1:W M n (fun a=>D∣O (p4 i₀) a)=
      W M n (fun a=>∀i,embed D i∣O (p4 i) a):=by
    unfold W
    congr 3
    ext a
    simp only [𝒜]
    constructor
    · rintro ⟨ha,hd⟩
      refine ⟨ha,fun i=> ?_⟩
      dsimp only [embed]
      split_ifs with h
      · subst h;exact hd
      · exact one_dvd _
    · rintro ⟨ha,a0⟩
      refine ⟨ha, ?_⟩
      have :=a0 i₀
      simpa [embed] using this
  have h2:o (p4 i₀) D=∏i,o (p4 i) (embed D i):=by
    symm
    rw [Finset.prod_eq_single i₀]
    · simp [embed]
    · intro i _ cp
      simp [embed,cp,d5]
    · intro h;exact absurd (𝒡 _) h
  rw [h1,h2]
lemma f1 (M n:ℕ) {m₁ m₂:ℕ} (hm:m₁≤ m₂):
    a8 M n m₁≤a8 M n m₂:=by
  unfold a8
  let emb: (Fin 4→Fin (m₁+1))→ (Fin 4→Fin (m₂+1)):=
    fun d i=> ⟨(d i:ℕ),lt_of_lt_of_le (d i).isLt (Nat.add_le_add_right hm 1)⟩
  have hinj:𝔓 emb:=by
    intro d₁ d₂ h
    funext i
    have hi: (emb d₁ i:ℕ)=(emb d₂ i:ℕ):=congr_arg Fin.val (congr_fun h i)
    exact Fin.ext hi
  have a0:∀d:Fin 4→Fin (m₁+1),
      ∑c: (i:Fin 4)→Fin (d i:ℕ)→Fin (p4 i),aP M n m₁ d c=
      ∑c: (i:Fin 4)→Fin (emb d i:ℕ)→Fin (p4 i),aP M n m₂ (emb d) c:=by
    intro d;rfl
  have h1:∑d:Fin 4→Fin (m₁+1),
      ∑c: (i:Fin 4)→Fin (d i:ℕ)→Fin (p4 i),aP M n m₁ d c=
      ∑d∈𝒤.image emb,
        ∑c: (i:Fin 4)→Fin (d i:ℕ)→Fin (p4 i),aP M n m₂ d c:=by
    rw [𝓾 (fun x _ y _ h=>hinj h)]
    exact 𝒠 rfl (fun d _=>a0 d)
  rw [h1]
  exact 𝒭 (𝕽 _)
    (fun d _ _=>𝒿 (fun c _=>b7 M n m₂ d c))
lemma cR {m:ℕ} (hm:1≤ m) (k:ℕ):
    ∑j∈𝒦 (k+1),(-1:ℝ)^j* (m.choose j:ℝ)=
      (-1:ℝ)^k* ((m-1).choose k:ℝ):=by
  induction k with
  | zero=>simp
  | succ k ih=>
    rw [𝕭,ih]
    have a0: (m.choose (k+1):ℝ)=((m-1).choose k:ℝ)+ ((m-1).choose (k+1):ℝ):=by
      have bs:m=(m-1)+1:=(Ī hm).symm
      conv_lhs=>rw [bs]
      exact_mod_cast Nat.choose_succ_succ (m-1) k
    rw [a0]
    ring
lemma cD {α:Type*} (T:Finset α) (k:ℕ):
    ∑S∈T.powerset.filter (fun S=>S.card≤k),(-1:ℝ)^S.card=
      ∑j∈𝒦 (k+1),(-1:ℝ)^j* (T.card.choose j:ℝ):=by
  have bs:T.powerset.filter (fun S=>S.card≤k)=
      (𝒦 (k+1)).biUnion (fun j=>T.powersetCard j):=by
    ext S
    simp only [𝒜,𝒧,𝓠,𝒸,𝓛]
    constructor
    · rintro ⟨a0,hle⟩;exact ⟨S.card,𝓴.mpr hle,a0,rfl⟩
    · rintro ⟨j,hj,a0,rfl⟩;exact ⟨a0,𝓴.mp hj⟩
  rw [bs,𝓽]
  · apply 𝒠 rfl
    intro j _
    calc ∑S∈T.powersetCard j,(-1:ℝ)^S.card
        =∑_S∈T.powersetCard j,(-1:ℝ)^j:=𝒠 rfl (fun S hS=>by rw [(𝓛.mp hS).2])
      _=((T.powersetCard j).card:ℝ)* (-1:ℝ)^j:=by simp
      _=(-1:ℝ)^j* (T.card.choose j:ℝ):=by rw [Finset.card_powersetCard,mul_comm]
  · intro cp _ eS _ fv
    change Disjoint (T.powersetCard cp) (T.powersetCard eS)
    rw [𝓖]
    intro S h1 h2
    exact fv ((𝓛.mp h1).2.symm.trans (𝓛.mp h2).2)
lemma bz {α:Type*} [DecidableEq α] (T:Finset α) (v:ℕ):
    (if T= ∅ then (1:ℝ) else 0)≤
      ∑S∈T.powerset.filter (fun S=>S.card≤2*v),(-1:ℝ)^S.card:=by
  by_cases hT:T= ∅
  · subst hT;simp [Ą]
  · rw [if_neg hT,cD,cR (𝖍.mpr (𝖒.mpr hT))]
    have h1: (-1:ℝ)^ (2*v)=1:=by rw [pow_mul];norm_num
    rw [h1,one_mul]
    exact 𝒨 _
lemma eD {α:Type*} [DecidableEq α] (T:Finset α) (v:ℕ):
    ∑S∈T.powerset.filter (fun S=>S.card≤2*v+1),(-1:ℝ)^S.card≤
      (if T= ∅ then (1:ℝ) else 0):=by
  by_cases hT:T= ∅
  · subst hT;simp [Ą]
  · rw [if_neg hT,cD,cR (𝖍.mpr (𝖒.mpr hT))]
    have h1: (-1:ℝ)^ (2*v+1)=-1:=by rw [pow_succ,pow_mul];norm_num
    rw [h1,neg_one_mul]
    linarith [𝒨 (α:=ℝ) ((T.card-1).choose (2*v+1))]
lemma dP {α:Type*} (I:Finset α) (x:α→ℝ) (hx:∀i∈I,0≤x i) (k:ℕ):
    ∑S∈I.powersetCard k,∏i∈S,x i≤ (∑i∈I,x i)^k/ (k.factorial:ℝ):=by
  induction k with
  | zero=>simp
  | succ k ih=>
    have fA: ((k+1:ℕ):ℝ)*∑S∈I.powersetCard (k+1),∏i∈S,x i≤
        (∑S∈I.powersetCard k,∏i∈S,x i)* (∑i∈I,x i):=by
      have fC: ((k+1:ℕ):ℝ)*∑S∈I.powersetCard (k+1),∏i∈S,x i=
          ∑S∈I.powersetCard (k+1),∑a∈S,∏i∈S,x i:=by
        rw [𝒪]
        apply 𝒠 rfl
        intro S hS
        rw [𝒼,nsmul_eq_mul,(𝓛.mp hS).2]
      rw [fC]
      have fv:∑S∈I.powersetCard (k+1),∑a∈S,∏i∈S,x i=
          ∑S∈I.powersetCard (k+1),∑a∈S,(∏i∈S.erase a,x i)*x a:=by
        apply 𝒠 rfl;intro S _
        apply 𝒠 rfl;intro a ha
        rw [Finset.prod_erase_mul S x ha]
      rw [fv,𝕓]
      have fD:∑S'∈I.powersetCard k,(∏i∈S',x i)*∑a∈I,x a=
          ∑S'∈I.powersetCard k,∑a∈I,(∏i∈S',x i)*x a:=by
        apply 𝒠 rfl;intro S' _;rw [𝒪]
      rw [fD]
      have eS:∑S∈I.powersetCard (k+1),∑a∈S,(∏i∈S.erase a,x i)*x a=
          ∑p∈ (I.powersetCard (k+1)).sigma (fun S=>S),(∏i∈p.1.erase p.2,x i)*x p.2:=ĥ (I.powersetCard (k+1)) (fun S=>S) (fun S a=> (∏i∈S.erase a,x i)*x a)
      have fw:∑S'∈I.powersetCard k,∑a∈I,(∏i∈S',x i)*x a=
          ∑q∈ (I.powersetCard k).sigma (fun _=>I),(∏i∈q.1,x i)*x q.2:=ĥ (I.powersetCard k) (fun _=>I) (fun S' a=> (∏i∈S',x i)*x a)
      rw [eS,fw]
      let f: ((S:Finset α)×α)→ ((S':Finset α)×α):=fun p=> ⟨p.1.erase p.2,p.2⟩
      have hinj:∀p₁∈ (I.powersetCard (k+1)).sigma (fun S=>S),
          ∀p₂∈ (I.powersetCard (k+1)).sigma (fun S=>S),f p₁=f p₂→p₁=p₂:=by
        rintro ⟨a0,a₁⟩ h1 ⟨bs,a₂⟩ h2 cp
        simp only [𝓜] at h1 h2
        have ha:a₁=a₂:=congr_arg Sigma.snd cp
        subst ha
        have hS:a0.erase a₁=bs.erase a₁:=congr_arg Sigma.fst cp
        have fE:a0=bs:=by
          rw [←Ĝ h1.2,←Ĝ h2.2,hS]
        subst fE;rfl
      have fy:∀p∈ (I.powersetCard (k+1)).sigma (fun S=>S),
          f p∈ (I.powersetCard k).sigma (fun _=>I):=by
        rintro ⟨S,a⟩ hp
        simp only [𝓜,𝓛] at hp⊢
        refine ⟨⟨Ń (ĝ a S) hp.1.1, ?_⟩,hp.1.1 hp.2⟩
        rw [𝓡 hp.2,hp.1.2];omega
      calc ∑p∈ (I.powersetCard (k+1)).sigma (fun S=>S),(∏i∈p.1.erase p.2,x i)*x p.2
          =∑q∈ ((I.powersetCard (k+1)).sigma (fun S=>S)).image f,
              (∏i∈q.1,x i)*x q.2:=by
            rw [𝓾 hinj]
        _≤∑q∈ (I.powersetCard k).sigma (fun _=>I),(∏i∈q.1,x i)*x q.2:=by
            apply 𝒭
            · intro q hq
              rcases 𝒳.mp hq with ⟨p,hp,rfl⟩
              exact fy p hp
            · rintro ⟨S',a⟩ hq _
              simp only [𝓜,𝓛] at hq
              exact mul_nonneg (𝓄 (fun i hi=>hx i (hq.1.1 hi))) (hx a hq.2)
    have fB: ((k+1).factorial:ℝ)=((k+1:ℕ):ℝ)* (k.factorial:ℝ):=by
      rw [Nat.factorial_succ];push_cast;ring
    have fF: (0:ℝ)< (k+1:ℕ):=by positivity
    rw [fB,le_div_iff₀ (by positivity)]
    calc (∑S∈I.powersetCard (k+1),∏i∈S,x i)* (((k+1:ℕ):ℝ)* (k.factorial:ℝ))
        =(((k+1:ℕ):ℝ)*∑S∈I.powersetCard (k+1),∏i∈S,x i)* (k.factorial:ℝ):=by ring
      _≤ ((∑S∈I.powersetCard k,∏i∈S,x i)* (∑i∈I,x i))* (k.factorial:ℝ):=
          mul_le_mul_of_nonneg_right fA (by positivity)
      _≤ (((∑i∈I,x i)^k/ (k.factorial:ℝ))* (∑i∈I,x i))* (k.factorial:ℝ):=by
          have fx:0≤∑i∈I,x i:=𝒿 hx
          have :=mul_le_mul_of_nonneg_right ih fx
          exact mul_le_mul_of_nonneg_right this (by positivity)
      _=(∑i∈I,x i)^ (k+1):=by
          have fG: (k.factorial:ℝ)≠0:=by positivity
          rw [pow_succ];field_simp
lemma dm (k:ℕ):
    ((k:ℝ)/𝒞 1)^k≤ (k.factorial:ℝ):=by
  have a0: (k:ℝ)^k/ (k.factorial:ℝ)≤𝒞 (k:ℝ):=by
    have hsum:=Real.sum_le_exp_of_nonneg (𝒨 k) (k+1)
    have bs: (k:ℝ)^k/ (k.factorial:ℝ)≤
        ∑i∈𝒦 (k+1),(k:ℝ)^i/ (i.factorial:ℝ):=
      Finset.single_le_sum (f:=fun i=> (k:ℝ)^i/ (i.factorial:ℝ))
        (fun i _=>by positivity) (𝒸.mpr (Nat.lt_succ_self k))
    exact bs.trans hsum
  rw [div_pow,div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ (by positivity)] at a0
  have he:𝒞 1^k=𝒞 (k:ℝ):=by
    rw [←𝒯,mul_one]
  rw [he,mul_comm]
  exact a0
lemma dq {x:ℝ} (fw:0≤x) (fx:x≤1/2):
    (𝒞 1/4)^ (4*x)≤1-x:=by
  have fv:𝒞 1<2.72:=lt_trans 𝓬 (by norm_num)
  have a0:0<𝒞 1/4:=by positivity
  have eS: (𝒞 1/4)^2≤1/2:=by nlinarith [𝒺 1]
  have cp: (𝒞 1/4)^ (4*x)=((𝒞 1/4)^2)^ (2*x):=by
    rw [←𝓘,←𝓻 a0.le];congr 1;push_cast;ring
  rw [cp]
  have h1: ((𝒞 1/4)^2)^ (2*x)≤ (1/2:ℝ)^ (2*x):=𝓹 (by positivity) eS (by linarith)
  have h2: (1/2:ℝ)^ (2*x)≤1-x:=by
    have bs:=convexOn_exp.2 (𝖈 (0:ℝ)) (𝖈 (𝒝 (1/2)))
      (show 0≤1-2*x by linarith) (show 0≤2*x by linarith) (by ring)
    simp only [smul_eq_mul,mul_zero,zero_add,Ļ,mul_one,𝓉 (by norm_num : (0:ℝ)<1/2)] at bs
    have hr: (1/2:ℝ)^ (2*x)=𝒞 (2*x*𝒝 (1/2)):=by
      rw [𝔉 (by norm_num),mul_comm]
    rw [hr]
    linarith
  exact h1.trans h2
lemma bt {α:Type*} (I:Finset α) (x:α→ℝ)
    (cp:∀i∈I,0≤x i) (fA:∀i∈I,x i≤1/2)
    (v:ℕ) (hv:4*∑i∈I,x i≤ (2*v+1:ℝ)):
    0≤∑S∈I.powerset.filter (fun S=>S.card≤2*v),(-1:ℝ)^S.card*∏i∈S,x i∧
    ∑S∈I.powerset.filter (fun S=>S.card≤2*v),(-1:ℝ)^S.card*∏i∈S,x i≤
      2*∏i∈I,(1-x i):=by
  let w:Finset α→ℝ:=fun T=> (∏i∈T,x i)* (∏i∈I\T,(1-x i))
  have fD:∀T∈I.powerset,0≤w T:=by
    intro T hT
    apply mul_nonneg
    · exact 𝓄 (fun i hi=>cp i (𝒧.mp hT hi))
    · exact 𝓄 (fun i hi=>by linarith [fA i (𝓭.mp hi).1])
  have fE:∀S∈I.powerset,
      ∑T∈I.powerset.filter (fun T=>S⊆T),w T=∏i∈S,x i:=by
    intro S hS
    have a0:S⊆I:=𝒧.mp hS
    have fQ:∑T∈I.powerset.filter (fun T=>S⊆T),w T=
        ∑U∈ (I\S).powerset,(∏i∈S,x i)* ((∏i∈U,x i)* (∏i∈ (I\S)\U,(1-x i))):=by
      symm
      apply 𝓱 (fun U _=>S∪U)
      · intro U hU
        rw [𝒜,𝒧]
        exact ⟨Finset.union_subset a0 ((𝒧.mp hU).trans Finset.sdiff_subset),ā⟩
      · intro fO fM fP fN fU
        have fX:Disjoint S fO:=𝕯.mono_right (𝒧.mp fM)
        have fY:Disjoint S fP:=𝕯.mono_right (𝒧.mp fN)
        ext a
        have fx:=Finset.ext_iff.mp fU a
        simp only [𝕥] at fx
        constructor
        · intro ha
          have fy:a∉S:=fun h=>𝓖.mp fX h ha
          exact (fx.mp (Or.inr ha)).resolve_left fy
        · intro ha
          have fy:a∉S:=fun h=>𝓖.mp fY h ha
          exact (fx.mpr (Or.inr ha)).resolve_left fy
      · intro T hT
        rw [𝒜,𝒧] at hT
        refine ⟨T\S,𝒧.mpr (Finset.sdiff_subset_sdiff hT.1 le_rfl), ?_⟩
        exact Finset.union_sdiff_of_subset hT.2
      · intro U hU
        have fW:U⊆I\S:=𝒧.mp hU
        have fw:Disjoint S U:=𝕯.mono_right fW
        have fJ:I\ (S∪U)=(I\S)\U:=by
          ext a;simp only [𝓭,𝕥];tauto
        dsimp only [w]
        rw [Finset.prod_union fw,fJ,mul_assoc]
    rw [fQ,←𝒪]
    have fF:∑U∈ (I\S).powerset,(∏i∈U,x i)* (∏i∈ (I\S)\U,(1-x i))=1:=by
      have :=Finset.prod_add (fun i=>x i) (fun i=>1-x i) (I\S)
      simp only [add_sub_cancel,𝔟] at this
      exact this.symm
    rw [fF,mul_one]
  have fC:∀k:ℕ,
      ∑S∈I.powerset.filter (fun S=>S.card≤k),(-1:ℝ)^S.card*∏i∈S,x i=
      ∑T∈I.powerset,w T*∑S∈T.powerset.filter (fun S=>S.card≤k),(-1:ℝ)^S.card:=by
    intro k
    calc ∑S∈I.powerset.filter (fun S=>S.card≤k),(-1:ℝ)^S.card*∏i∈S,x i
        =∑S∈I.powerset.filter (fun S=>S.card≤k),
            ∑T∈I.powerset.filter (fun T=>S⊆T),w T* (-1:ℝ)^S.card:=by
          apply 𝒠 rfl
          intro S hS
          rw [←𝕓,fE S (𝒜.mp hS).1,mul_comm]
      _=∑S∈I.powerset.filter (fun S=>S.card≤k),
            ∑T∈I.powerset,if S⊆T then w T* (-1:ℝ)^S.card else 0:=by
          apply 𝒠 rfl
          intro S _;rw [𝔢]
      _=∑T∈I.powerset,∑S∈I.powerset.filter (fun S=>S.card≤k),
            if S⊆T then w T* (-1:ℝ)^S.card else 0:=𝓳
      _=∑T∈I.powerset,w T*∑S∈T.powerset.filter (fun S=>S.card≤k),(-1:ℝ)^S.card:=by
          apply 𝒠 rfl
          intro T hT
          rw [𝒪,←𝔢]
          apply 𝒠 _ (fun _ _=>rfl)
          ext S
          simp only [𝒜,𝒧]
          constructor
          · rintro ⟨⟨_,fv⟩,bs⟩;exact ⟨bs,fv⟩
          · rintro ⟨bs,fv⟩;exact ⟨⟨bs.trans (𝒧.mp hT),fv⟩,bs⟩
  have fB:∑T∈I.powerset,w T* (if T= ∅ then (1:ℝ) else 0)=∏i∈I,(1-x i):=by
    rw [𝒶 ∅]
    · simp [w]
    · intro T _ fZ;simp [fZ]
    · intro h;exact absurd (Finset.empty_mem_powerset I) h
  have fH:∏i∈I,(1-x i)≤
      ∑S∈I.powerset.filter (fun S=>S.card≤2*v),(-1:ℝ)^S.card*∏i∈S,x i:=by
    rw [←fB,fC (2*v)]
    exact 𝒥 (fun T hT=>mul_le_mul_of_nonneg_left (bz T v) (fD T hT))
  have g0:
      ∑S∈I.powerset.filter (fun S=>S.card≤2*v+1),(-1:ℝ)^S.card*∏i∈S,x i≤
      ∏i∈I,(1-x i):=by
    rw [←fB,fC (2*v+1)]
    exact 𝒥 (fun T hT=>mul_le_mul_of_nonneg_left (eD T v) (fD T hT))
  have g1:
      ∑S∈I.powerset.filter (fun S=>S.card≤2*v),(-1:ℝ)^S.card*∏i∈S,x i-
      ∑S∈I.powerset.filter (fun S=>S.card≤2*v+1),(-1:ℝ)^S.card*∏i∈S,x i=
      ∑S∈I.powersetCard (2*v+1),∏i∈S,x i:=by
    have fK:I.powerset.filter (fun S=>S.card≤2*v+1)=
        I.powerset.filter (fun S=>S.card≤2*v)∪I.powersetCard (2*v+1):=by
      ext S
      simp only [𝒜,𝒧,𝕥,𝓛]
      constructor
      · rintro ⟨a0,hle⟩
        by_cases fT:S.card≤2*v
        · exact Or.inl ⟨a0,fT⟩
        · exact Or.inr ⟨a0,by omega⟩
      · rintro (⟨a0,hle⟩ | ⟨a0,heq⟩)
        · exact ⟨a0,by omega⟩
        · exact ⟨a0,by omega⟩
    have fw:Disjoint (I.powerset.filter (fun S=>S.card≤2*v)) (I.powersetCard (2*v+1)):=by
      rw [𝓖]
      intro S h1 h2
      have :=(𝒜.mp h1).2
      have :=(𝓛.mp h2).2
      omega
    rw [fK,Finset.sum_union fw]
    have fS:∑S∈I.powersetCard (2*v+1),(-1:ℝ)^S.card*∏i∈S,x i=
        -(∑S∈I.powersetCard (2*v+1),∏i∈S,x i):=by
      rw [←Finset.sum_neg_distrib]
      apply 𝒠 rfl
      intro S hS
      rw [(𝓛.mp hS).2,pow_succ,pow_mul]
      norm_num
    rw [fS];ring
  have g2:∑S∈I.powersetCard (2*v+1),∏i∈S,x i≤∏i∈I,(1-x i):=by
    set k:=2*v+1
    have fI: (0:ℝ)<k:=by positivity
    have fL:0≤∑i∈I,x i:=𝒿 cp
    have h1:=dP I x cp k
    have h2: (∑i∈I,x i)^k/ (k.factorial:ℝ)≤ (𝒞 1/4)^k:=by
      have fR:=dm k
      calc (∑i∈I,x i)^k/ (k.factorial:ℝ)
          ≤ (∑i∈I,x i)^k/ ((k:ℝ)/𝒞 1)^k:=by
            apply div_le_div_of_nonneg_left (pow_nonneg fL k) (by positivity) fR
        _=(𝒞 1* (∑i∈I,x i)/ (k:ℝ))^k:=by
            rw [←div_pow];congr 1;field_simp
        _≤ (𝒞 1/4)^k:=by
            apply pow_le_pow_left₀ (by positivity)
            rw [div_le_div_iff₀ fI (by norm_num)]
            have :4*∑i∈I,x i≤ (k:ℝ):=by exact_mod_cast hv
            nlinarith [𝒺 1]
    have h3: (𝒞 1/4)^k≤∏i∈I,(1-x i):=by
      have fG:𝒞 1/4≤1:=by
        linarith [𝓬]
      have eS:0<𝒞 1/4:=by positivity
      calc (𝒞 1/4)^k
          =(𝒞 1/4)^ (k:ℝ):=(𝓘 _ k).symm
        _≤ (𝒞 1/4)^ (4*∑i∈I,x i):=
            Real.rpow_le_rpow_of_exponent_ge eS fG (by exact_mod_cast hv)
        _=(𝒞 1/4)^ (∑i∈I,4*x i):=by rw [𝒪]
        _=∏i∈I,(𝒞 1/4)^ (4*x i):=Real.rpow_sum_of_pos eS _ _
        _≤∏i∈I,(1-x i):=𝓃 (fun i _=>𝒩 eS.le _)
              (fun i hi=>dq (cp i hi) (fA i hi))
    exact h1.trans (h2.trans h3)
  refine ⟨le_trans (𝓄 (fun i hi=>by linarith [fA i hi])) fH, ?_⟩
  linarith
lemma c5 {p:ℕ} [Fact p.Prime] {S:Finset (ZMod p)[X]}
    (hS:∀f∈S,f.Monic∧Irreducible f) {Q: (ZMod p)[X]}:
    (∏f∈S,f)∣Q↔∀f∈S,f∣Q:=by
  constructor
  · intro h f hf
    exact (𝓩 _ hf).trans h
  · intro h
    apply 𝖚 _ h
    intro f hf g hg bs
    exact (UniqueFactorizationMonoid.irreducible_iff_prime.mp (hS f hf).2).coprime_iff_not_dvd.mpr fun a0=>
      bs (𝔍 (hS f hf).1 (hS g hg).1
        (((hS g hg).2.dvd_iff.mp a0).resolve_left (hS f hf).2.not_isUnit).symm)
lemma cH {M n p m v:ℕ} [Fact p.Prime] (hM:1≤M) (_hn:1≤n)
    {B: (ZMod p)[X]} (hB:B.Monic) (I:Finset (ZMod p)[X]) (hI:I⊆Y p m)
    (hv:4*∑f∈I,1/o p f≤ (2*v+1:ℝ)):
    W M n (fun a=>B∣O p a∧∀f∈I,¬ (B*f∣O p a))≤
      (2/o p B)* (∏f∈I,(1-1/o p f))+
      ∑S∈I.powerset.filter (fun S=>S.card≤2*v),
        |W M n (fun a=>B* (∏f∈S,f)∣O p a)-1/o p (B*∏f∈S,f)| :=by
  have bs:∀f∈I,f.Monic∧Irreducible f:=fun f hf=>
    ⟨(a2.mp (hI hf)).1,(a2.mp (hI hf)).2.2.2.1⟩
  have fF:∀f∈I,0≤1/o p f:=fun f _=>div_nonneg zero_le_one (af f)
  have fG:∀f∈I,1/o p f≤1/2:=fun f hf=>by
    have h2:=aH (a2.mp (hI hf)).2.1
    rw [div_le_div_iff₀ (aJ f) (by norm_num)];linarith
  have fB: (0:ℝ)< ((M* (M+1)^ (n-1):ℕ):ℝ):=by positivity
  have fL:∀a∈a5 M n,
      (if B∣O p a∧∀f∈I,¬ (B*f∣O p a) then (1:ℝ) else 0)≤
      ∑S∈I.powerset.filter (fun S=>S.card≤2*v),
        (-1:ℝ)^S.card* (if B* (∏f∈S,f)∣O p a then (1:ℝ) else 0):=by
    intro a _
    by_cases eS:B∣O p a
    · rcases eS with ⟨Q,hQ⟩
      let T:=I.filter (fun f=>f∣Q)
      have fx: (B∣O p a∧∀f∈I,¬ (B*f∣O p a))↔T= ∅ :=by
        simp only [T,𝔧,hQ,mul_dvd_mul_iff_left hB.ne_zero,dvd_mul_right,true_and]
      have fE:∀S∈I.powerset,(B* (∏f∈S,f)∣O p a)↔S⊆T:=by
        intro S hS
        rw [hQ,mul_dvd_mul_iff_left hB.ne_zero,
          c5 (fun f hf=>bs f (𝒧.mp hS hf))]
        simp only [T,𝖁,𝒜]
        exact ⟨fun h f hf=> ⟨𝒧.mp hS hf,h f hf⟩,fun h f hf=> (h hf).2⟩
      have fI: (if B∣O p a∧∀f∈I,¬ (B*f∣O p a) then (1:ℝ) else 0)=
          (if T= ∅ then (1:ℝ) else 0):=if_congr fx rfl rfl
      rw [fI]
      have fJ:∑S∈I.powerset.filter (fun S=>S.card≤2*v),
            (-1:ℝ)^S.card* (if B* (∏f∈S,f)∣O p a then (1:ℝ) else 0)=
          ∑S∈T.powerset.filter (fun S=>S.card≤2*v),(-1:ℝ)^S.card:=by
        have h1:∑S∈I.powerset.filter (fun S=>S.card≤2*v),
              (-1:ℝ)^S.card* (if B* (∏f∈S,f)∣O p a then (1:ℝ) else 0)=
            ∑S∈I.powerset.filter (fun S=>S.card≤2*v),
              if S⊆T then (-1:ℝ)^S.card else 0:=by
          apply 𝒠 rfl
          intro S hS
          rw [if_congr (fE S (𝒜.mp hS).1) rfl rfl]
          split_ifs <;>ring
        rw [h1,←𝔢]
        apply 𝒠 _ (fun _ _=>rfl)
        ext S
        simp only [𝒜,𝒧]
        constructor
        · rintro ⟨⟨_,cp⟩,a0⟩;exact ⟨a0,cp⟩
        · rintro ⟨a0,cp⟩;exact ⟨⟨a0.trans (𝓦 _ _),cp⟩,a0⟩
      rw [fJ]
      exact bz T v
    · have hnot:∀S,¬ (B* (∏f∈S,f)∣O p a):=fun S h=>eS ((dvd_mul_right B _).trans h)
      simp [eS,hnot]
  have fv:∀Q: (Fin n→Fin (M+1))→Prop,
      W M n Q=(∑a∈a5 M n,if Q a then (1:ℝ) else 0)/ ((M* (M+1)^ (n-1):ℕ):ℝ):=by
    intro Q
    unfold W
    rw [𝕤]
  have fO:W M n (fun a=>B∣O p a∧∀f∈I,¬ (B*f∣O p a))≤
      ∑S∈I.powerset.filter (fun S=>S.card≤2*v),
        (-1:ℝ)^S.card*W M n (fun a=>B* (∏f∈S,f)∣O p a):=by
    rw [fv]
    have fD:=𝒥 fL
    have fA:∑a∈a5 M n,∑S∈I.powerset.filter (fun S=>S.card≤2*v),
          (-1:ℝ)^S.card* (if B* (∏f∈S,f)∣O p a then (1:ℝ) else 0)=
        ∑S∈I.powerset.filter (fun S=>S.card≤2*v),
          (-1:ℝ)^S.card*∑a∈a5 M n,(if B* (∏f∈S,f)∣O p a then (1:ℝ) else 0):=by
      rw [𝓳]
      apply 𝒠 rfl
      intro S _;rw [𝒪]
    calc _≤ (∑S∈I.powerset.filter (fun S=>S.card≤2*v),
              (-1:ℝ)^S.card*∑a∈a5 M n,(if B* (∏f∈S,f)∣O p a then (1:ℝ) else 0))/
              ((M* (M+1)^ (n-1):ℕ):ℝ):=by
            rw [←fA]
            apply div_le_div_of_nonneg_right _ fB.le
            convert fD
      _=_:=by
            rw [𝔔]
            apply 𝒠 rfl
            intro S _;rw [mul_div_assoc,←fv]
  have fN:∑S∈I.powerset.filter (fun S=>S.card≤2*v),
        (-1:ℝ)^S.card*W M n (fun a=>B* (∏f∈S,f)∣O p a)≤
      (1/o p B)* (∑S∈I.powerset.filter (fun S=>S.card≤2*v),
        (-1:ℝ)^S.card*∏f∈S,(1/o p f))+
      ∑S∈I.powerset.filter (fun S=>S.card≤2*v),
        |W M n (fun a=>B* (∏f∈S,f)∣O p a)-1/o p (B*∏f∈S,f)| :=by
    rw [𝒪,←𝓇]
    apply 𝒥
    intro S hS
    have fw:1/o p (B*∏f∈S,f)=(1/o p B)*∏f∈S,(1/o p f):=by
      have fC: (∏f∈S,f)≠0:=𝓿.mpr (fun f hf=>
        (bs f (𝒧.mp (𝒜.mp hS).1 hf)).1.ne_zero)
      rw [bh hB.ne_zero fC,
        bG S (fun f=>f) (fun f hf=> (bs f (𝒧.mp (𝒜.mp hS).1 hf)).1.ne_zero)]
      simp only [one_div,mul_inv,𝔀]
    have fK: (-1:ℝ)^S.card*W M n (fun a=>B* (∏f∈S,f)∣O p a)-
        (-1:ℝ)^S.card* (1/o p (B*∏f∈S,f))≤
        |W M n (fun a=>B* (∏f∈S,f)∣O p a)-1/o p (B*∏f∈S,f)| :=by
      calc _=(-1:ℝ)^S.card* (W M n (fun a=>B* (∏f∈S,f)∣O p a)-1/o p (B*∏f∈S,f)):=by ring
        _≤ |(-1:ℝ)^S.card* (W M n (fun a=>B* (∏f∈S,f)∣O p a)-1/o p (B*∏f∈S,f))| :=le_abs_self _
        _=_:=by rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    have fy: (1/o p B)* ((-1:ℝ)^S.card*∏f∈S,(1/o p f))=
        (-1:ℝ)^S.card* (1/o p B*∏f∈S,(1/o p f)):=by ring
    rw [fy,fw]
    rw [fw] at fK
    linarith
  have fH:=(bt I (fun f=>1/o p f) fF fG v hv).2
  have fM: (1/o p B)* (∑S∈I.powerset.filter (fun S=>S.card≤2*v),
        (-1:ℝ)^S.card*∏f∈S,(1/o p f))≤
      (2/o p B)*∏f∈I,(1-1/o p f):=by
    have h1:=mul_le_mul_of_nonneg_left fH (div_nonneg zero_le_one (af B))
    have h2: (1/o p B)* (2*∏f∈I,(1-1/o p f))=
        (2/o p B)*∏f∈I,(1-1/o p f):=by ring
    linarith
  linarith
lemma eV {M n m v:ℕ} (hM:1≤M) (_hn:1≤n)
    {B: (i:Fin 4)→ (ZMod (p4 i))[X]} (hB:∀i,(B i).Monic)
    (I: (i:Fin 4)→Finset (ZMod (p4 i))[X]) (hI:∀i,I i⊆Y (p4 i) m)
    (hv:∀i,4*∑f∈I i,1/o (p4 i) f≤ (2*v+1:ℝ)):
    W M n (fun a=>∀i,B i∣O (p4 i) a∧∀f∈I i,¬ (B i*f∣O (p4 i) a))≤
      (16/∏i,o (p4 i) (B i))* (∏i,∏f∈I i,(1-1/o (p4 i) f))+
      ∑S∈𝒢 (fun i:Fin 4=> (I i).powerset.filter (fun s=>s.card≤2*v)),
        |W M n (fun a=>∀i,B i* (∏f∈S i,f)∣O (p4 i) a)-
          1/∏i,o (p4 i) (B i*∏f∈S i,f)| :=by
  let a0:Finset ((i:Fin 4)→Finset (ZMod (p4 i))[X]):=𝒢 (fun i:Fin 4=> (I i).powerset.filter (fun s=>s.card≤2*v))
  have fD: (0:ℝ)< ((M* (M+1)^ (n-1):ℕ):ℝ):=by positivity
  have fP:∀a∈a5 M n,
      (if ∀i,B i∣O (p4 i) a∧∀f∈I i,¬ (B i*f∣O (p4 i) a) then (1:ℝ) else 0)≤
      ∑S∈a0,(∏i:Fin 4,(-1:ℝ)^ (S i).card)*
        (if ∀i,B i* (∏f∈S i,f)∣O (p4 i) a then (1:ℝ) else 0):=by
    intro a _
    have fB:
        (if ∀i,B i∣O (p4 i) a∧∀f∈I i,¬ (B i*f∣O (p4 i) a) then (1:ℝ) else 0)=
        ∏i:Fin 4,(if B i∣O (p4 i) a∧∀f∈I i,¬ (B i*f∣O (p4 i) a) then (1:ℝ) else 0):=by
      by_cases h:∀i,B i∣O (p4 i) a∧∀f∈I i,¬ (B i*f∣O (p4 i) a)
      · rw [if_pos h];symm;exact 𝕕 (fun i _=>if_pos (h i))
      · rw [if_neg h]
        have ⟨i,hi⟩:∃i,¬ (B i∣O (p4 i) a∧∀f∈I i,¬ (B i*f∣O (p4 i) a)):=
          not_forall.mp h
        symm;exact 𝕺 (𝒡 i) (if_neg hi)
    have fA:∀i:Fin 4,
        (if B i∣O (p4 i) a∧∀f∈I i,¬ (B i*f∣O (p4 i) a) then (1:ℝ) else 0)≤
        ∑s∈ (I i).powerset.filter (fun s=>s.card≤2*v),
          (-1:ℝ)^s.card* (if B i* (∏f∈s,f)∣O (p4 i) a then (1:ℝ) else 0):=by
      intro i
      by_cases eS:B i∣O (p4 i) a
      · rcases eS with ⟨Q,hQ⟩
        let T:=(I i).filter (fun f=>f∣Q)
        have fx: (B i∣O (p4 i) a∧∀f∈I i,¬ (B i*f∣O (p4 i) a))↔T= ∅ :=by
          simp only [T,𝔧,hQ,mul_dvd_mul_iff_left (hB i).ne_zero,dvd_mul_right,true_and]
        have fC:∀f∈I i,f.Monic∧Irreducible f:=fun f hf=>
          ⟨(a2.mp (hI i hf)).1,(a2.mp (hI i hf)).2.2.2.1⟩
        have fG:∀s∈ (I i).powerset,(B i* (∏f∈s,f)∣O (p4 i) a)↔s⊆T:=by
          intro s hs
          rw [hQ,mul_dvd_mul_iff_left (hB i).ne_zero,
            c5 (fun f hf=>fC f (𝒧.mp hs hf))]
          simp only [T,𝖁,𝒜]
          exact ⟨fun h f hf=> ⟨𝒧.mp hs hf,h f hf⟩,fun h f hf=> (h hf).2⟩
        rw [if_congr fx rfl rfl]
        have fL:∑s∈ (I i).powerset.filter (fun s=>s.card≤2*v),
              (-1:ℝ)^s.card* (if B i* (∏f∈s,f)∣O (p4 i) a then (1:ℝ) else 0)=
            ∑s∈T.powerset.filter (fun s=>s.card≤2*v),(-1:ℝ)^s.card:=by
          have h1:∑s∈ (I i).powerset.filter (fun s=>s.card≤2*v),
                (-1:ℝ)^s.card* (if B i* (∏f∈s,f)∣O (p4 i) a then (1:ℝ) else 0)=
              ∑s∈ (I i).powerset.filter (fun s=>s.card≤2*v),
                if s⊆T then (-1:ℝ)^s.card else 0:=by
            apply 𝒠 rfl
            intro s hs
            rw [if_congr (fG s (𝒜.mp hs).1) rfl rfl]
            split_ifs <;>ring
          rw [h1,←𝔢]
          apply 𝒠 _ (fun _ _=>rfl)
          ext s;simp only [𝒜,𝒧]
          constructor
          · rintro ⟨⟨_,cp⟩,bs⟩;exact ⟨bs,cp⟩
          · rintro ⟨bs,cp⟩;exact ⟨⟨bs.trans (𝓦 _ _),cp⟩,bs⟩
        rw [fL]
        exact bz T v
      · have hnot:∀s,¬ (B i* (∏f∈s,f)∣O (p4 i) a):=fun s h=>eS ((dvd_mul_right (B i) _).trans h)
        simp [eS,hnot]
    rw [fB]
    calc ∏i:Fin 4,(if B i∣O (p4 i) a∧∀f∈I i,¬ (B i*f∣O (p4 i) a) then (1:ℝ) else 0)
        ≤∏i:Fin 4,∑s∈ (I i).powerset.filter (fun s=>s.card≤2*v),
            (-1:ℝ)^s.card* (if B i* (∏f∈s,f)∣O (p4 i) a then (1:ℝ) else 0):=𝓃 (fun i _=>by split_ifs <;>norm_num) (fun i _=>fA i)
      _=∑S∈a0,∏i:Fin 4,
            ((-1:ℝ)^ (S i).card* (if B i* (∏f∈S i,f)∣O (p4 i) a then (1:ℝ) else 0)):=𝔥 (fun i=> (I i).powerset.filter (fun s=>s.card≤2*v))
            (fun i s=> (-1:ℝ)^s.card* (if B i* (∏f∈s,f)∣O (p4 i) a then (1:ℝ) else 0))
      _=∑S∈a0,(∏i:Fin 4,(-1:ℝ)^ (S i).card)*
            (if ∀i,B i* (∏f∈S i,f)∣O (p4 i) a then (1:ℝ) else 0):=by
          apply 𝒠 rfl
          intro S _
          rw [𝓰]
          congr 1
          by_cases h:∀i,B i* (∏f∈S i,f)∣O (p4 i) a
          · rw [if_pos h];exact 𝕕 (fun i _=>if_pos (h i))
          · rw [if_neg h]
            rcases not_forall.mp h with ⟨i,hi⟩
            exact 𝕺 (𝒡 i) (if_neg hi)
  have fv:∀Q: (Fin n→Fin (M+1))→Prop,
      W M n Q=(∑a∈a5 M n,if Q a then (1:ℝ) else 0)/ ((M* (M+1)^ (n-1):ℕ):ℝ):=by
    intro Q;unfold W;rw [𝕤]
  have fS:W M n (fun a=>∀i,B i∣O (p4 i) a∧∀f∈I i,¬ (B i*f∣O (p4 i) a))≤
      ∑S∈a0,(∏i:Fin 4,(-1:ℝ)^ (S i).card)*
        W M n (fun a=>∀i,B i* (∏f∈S i,f)∣O (p4 i) a):=by
    rw [fv]
    have fF:=𝒥 fP
    have fJ:∑a∈a5 M n,∑S∈a0,
          (∏i:Fin 4,(-1:ℝ)^ (S i).card)* (if ∀i,B i* (∏f∈S i,f)∣O (p4 i) a then (1:ℝ) else 0)=
        ∑S∈a0,(∏i:Fin 4,(-1:ℝ)^ (S i).card)*
          ∑a∈a5 M n,(if ∀i,B i* (∏f∈S i,f)∣O (p4 i) a then (1:ℝ) else 0):=by
      rw [𝓳];exact 𝒠 rfl (fun S _=> (𝒪 _ _ _).symm)
    calc _≤ (∑S∈a0,(∏i:Fin 4,(-1:ℝ)^ (S i).card)*
              ∑a∈a5 M n,(if ∀i,B i* (∏f∈S i,f)∣O (p4 i) a then (1:ℝ) else 0))/
              ((M* (M+1)^ (n-1):ℕ):ℝ):=by
            rw [←fJ];apply div_le_div_of_nonneg_right _ fD.le;convert fF
      _=_:=by
            rw [𝔔]
            exact 𝒠 rfl (fun S _=>by
              rw [mul_div_assoc,fv]
              congr 2
              apply 𝒠 rfl;intro a _;split_ifs <;>rfl)
  have fR:∑S∈a0,(∏i:Fin 4,(-1:ℝ)^ (S i).card)*
        W M n (fun a=>∀i,B i* (∏f∈S i,f)∣O (p4 i) a)≤
      (1/∏i,o (p4 i) (B i))*
        (∏i:Fin 4,∑s∈ (I i).powerset.filter (fun s=>s.card≤2*v),
          (-1:ℝ)^s.card*∏f∈s,(1/o (p4 i) f))+
      ∑S∈a0, |W M n (fun a=>∀i,B i* (∏f∈S i,f)∣O (p4 i) a)-
        1/∏i,o (p4 i) (B i*∏f∈S i,f)| :=by
    rw [𝔥 (fun i=> (I i).powerset.filter (fun s=>s.card≤2*v))
        (fun i s=> (-1:ℝ)^s.card*∏f∈s,(1/o (p4 i) f)),𝒪,←𝓇]
    apply 𝒥
    intro S hS
    have fH:1/∏i,o (p4 i) (B i*∏f∈S i,f)=
        (1/∏i,o (p4 i) (B i))*∏i,∏f∈S i,(1/o (p4 i) f):=by
      have fE:∀i:Fin 4,
          o (p4 i) (B i*∏f∈S i,f)=o (p4 i) (B i)*∏f∈S i,o (p4 i) f:=by
        intro i
        have fN:S i⊆I i:=𝒧.mp (𝒜.mp ((𝒣.mp hS) i)).1
        have fw:∀f∈S i,f≠0:=fun f hf=> (a2.mp (hI i (fN hf))).1.ne_zero
        rw [bh (hB i).ne_zero (𝓿.mpr fw),bG (S i) (fun f=>f) fw]
      simp only [fE,𝓰,one_div,mul_inv,𝔀]
    have fI:|∏i:Fin 4,(-1:ℝ)^ (S i).card| =1:=by
      rw [Finset.abs_prod]
      exact 𝕕 (fun i _=>by rw [abs_pow,abs_neg,abs_one,one_pow])
    have fT: (∏i:Fin 4,(-1:ℝ)^ (S i).card)*
          (W M n (fun a=>∀i,B i* (∏f∈S i,f)∣O (p4 i) a)-
            1/∏i,o (p4 i) (B i*∏f∈S i,f))≤
        |W M n (fun a=>∀i,B i* (∏f∈S i,f)∣O (p4 i) a)-
          1/∏i,o (p4 i) (B i*∏f∈S i,f)| :=by
      calc _≤ |(∏i:Fin 4,(-1:ℝ)^ (S i).card)*
              (W M n (fun a=>∀i,B i* (∏f∈S i,f)∣O (p4 i) a)-
                1/∏i,o (p4 i) (B i*∏f∈S i,f))| :=le_abs_self _
        _=_:=by rw [abs_mul,fI,one_mul]
    rw [𝓰]
    have fK: (1/∏i,o (p4 i) (B i))* ((∏i:Fin 4,(-1:ℝ)^ (S i).card)*
          ∏i:Fin 4,∏f∈S i,(1/o (p4 i) f))=
        (∏i:Fin 4,(-1:ℝ)^ (S i).card)*
          ((1/∏i,o (p4 i) (B i))*∏i:Fin 4,∏f∈S i,(1/o (p4 i) f)):=by ring
    rw [fK,←fH]
    linarith
  have fy:∏i:Fin 4,∑s∈ (I i).powerset.filter (fun s=>s.card≤2*v),
        (-1:ℝ)^s.card*∏f∈s,(1/o (p4 i) f)≤
      16*∏i:Fin 4,∏f∈I i,(1-1/o (p4 i) f):=by
    have fM: (16:ℝ)=∏_i:Fin 4,(2:ℝ):=by norm_num
    rw [fM,←𝓰]
    apply 𝓃
    · intro i _
      exact (bt (I i) (fun f=>1/o (p4 i) f)
        (fun f _=>div_nonneg zero_le_one (af f))
        (fun f hf=>by
          have h2:=aH (a2.mp (hI i hf)).2.1
          rw [div_le_div_iff₀ (aJ f) (by norm_num)];linarith)
        v (hv i)).1
    · intro i _
      exact (bt (I i) (fun f=>1/o (p4 i) f)
        (fun f _=>div_nonneg zero_le_one (af f))
        (fun f hf=>by
          have h2:=aH (a2.mp (hI i hf)).2.1
          rw [div_le_div_iff₀ (aJ f) (by norm_num)];linarith)
        v (hv i)).2
  have fQ: (1/∏i,o (p4 i) (B i))*
        (∏i:Fin 4,∑s∈ (I i).powerset.filter (fun s=>s.card≤2*v),
          (-1:ℝ)^s.card*∏f∈s,(1/o (p4 i) f))≤
      (16/∏i,o (p4 i) (B i))*∏i,∏f∈I i,(1-1/o (p4 i) f):=by
    have fO:0≤1/∏i,o (p4 i) (B i):=
      div_nonneg zero_le_one (𝓄 (fun i _=>af _))
    have h1:=mul_le_mul_of_nonneg_left fy fO
    have h2: (1/∏i,o (p4 i) (B i))* (16*∏i:Fin 4,∏f∈I i,(1-1/o (p4 i) f))=
        (16/∏i,o (p4 i) (B i))*∏i,∏f∈I i,(1-1/o (p4 i) f):=by ring
    linarith
  linarith
lemma et {p j:ℕ} [Fact p.Prime] {G: (ZMod p)[X]} (hG:G.Monic) (fy:G.natDegree≤j):
    ((an p j).filter (fun F=>G∣F)).card=p^ (j-G.natDegree):=by
  rw [←cS p (j-G.natDegree)]
  symm
  refine 𝕫 (fun Q _=>G*Q) ?_ ?_ ?_
  · intro Q hQ
    rcases aM.mp hQ with ⟨a0,bs⟩
    rw [𝒜,aM]
    refine ⟨⟨hG.mul a0, ?_⟩,dvd_mul_right G Q⟩
    rw [𝒲 hG.ne_zero a0.ne_zero,bs]
    omega
  · intro Q₁ _ Q₂ _ fw
    exact mul_left_cancel₀ hG.ne_zero fw
  · intro F hF
    rw [𝒜,aM] at hF
    rcases hF with ⟨⟨cp,fx⟩,⟨Q,rfl⟩⟩
    have fv:Q≠0:=right_ne_zero_of_mul cp.ne_zero
    have a0:Q.Monic:=by
      have eS:=cp.leadingCoeff
      rw [𝓍,hG.leadingCoeff,one_mul] at eS
      exact eS
    have bs:Q.natDegree=j-G.natDegree:=by
      rw [𝒲 hG.ne_zero fv] at fx
      omega
    exact ⟨Q,aM.mpr ⟨a0,bs⟩,rfl⟩
lemma dQ {p j m v:ℕ} [Fact p.Prime]
    (hv:4*∑f∈Y p m,1/o p f≤ (2*v+1:ℝ))
    (hj:2*v*m≤j):
    (((an p j).filter (aq m)).card:ℝ)/ (p:ℝ)^j≤
      2*∏f∈Y p m,(1-1/o p f):=by
  set I:=Y p m
  have a0:∀f∈I,f.Monic∧Irreducible f:=fun f hf=>
    ⟨(a2.mp hf).1,(a2.mp hf).2.2.2.1⟩
  have fE:∀f∈I,0≤1/o p f:=fun f _=>div_nonneg zero_le_one (af f)
  have fF:∀f∈I,1/o p f≤1/2:=fun f hf=>by
    have h2:=aH (a2.mp hf).2.1
    rw [div_le_div_iff₀ (aJ f) (by norm_num)];linarith
  have fx: (0:ℝ)< (p:ℝ)^j:=pow_pos (𝒾.mpr (Fact.out:p.Prime).pos) j
  have fL:∀F∈an p j,
      (if aq m F then (1:ℝ) else 0)≤
      ∑S∈I.powerset.filter (fun S=>S.card≤2*v),
        (-1:ℝ)^S.card* (if (∏f∈S,f)∣F then (1:ℝ) else 0):=by
    intro F hF
    have fJ:F.Monic:=(aM.mp hF).1
    let T:=I.filter (fun f=>f∣F)
    have fy:aq m F↔T= ∅ :=by
      rw [bR fJ]
      simp only [T,𝔧];rfl
    have fC:∀S∈I.powerset,((∏f∈S,f)∣F)↔S⊆T:=by
      intro S hS
      rw [c5 (fun f hf=>a0 f (𝒧.mp hS hf))]
      simp only [T,𝖁,𝒜]
      exact ⟨fun h f hf=> ⟨𝒧.mp hS hf,h f hf⟩,fun h f hf=> (h hf).2⟩
    rw [if_congr fy rfl rfl]
    have fI:∑S∈I.powerset.filter (fun S=>S.card≤2*v),
          (-1:ℝ)^S.card* (if (∏f∈S,f)∣F then (1:ℝ) else 0)=
        ∑S∈T.powerset.filter (fun S=>S.card≤2*v),(-1:ℝ)^S.card:=by
      have h1:∑S∈I.powerset.filter (fun S=>S.card≤2*v),
            (-1:ℝ)^S.card* (if (∏f∈S,f)∣F then (1:ℝ) else 0)=
          ∑S∈I.powerset.filter (fun S=>S.card≤2*v),
            if S⊆T then (-1:ℝ)^S.card else 0:=by
        apply 𝒠 rfl
        intro S hS
        rw [if_congr (fC S (𝒜.mp hS).1) rfl rfl]
        split_ifs <;>ring
      rw [h1,←𝔢]
      apply 𝒠 _ (fun _ _=>rfl)
      ext S;simp only [𝒜,𝒧]
      constructor
      · rintro ⟨⟨_,fv⟩,cp⟩;exact ⟨cp,fv⟩
      · rintro ⟨cp,fv⟩;exact ⟨⟨cp.trans (𝓦 _ _),fv⟩,cp⟩
    rw [fI]
    exact bz T v
  have eS:=𝒥 fL
  rw [𝕤] at eS
  have fG:∑F∈an p j,∑S∈I.powerset.filter (fun S=>S.card≤2*v),
        (-1:ℝ)^S.card* (if (∏f∈S,f)∣F then (1:ℝ) else 0)=
      ∑S∈I.powerset.filter (fun S=>S.card≤2*v),
        (-1:ℝ)^S.card* (((an p j).filter (fun F=> (∏f∈S,f)∣F)).card:ℝ):=by
    rw [𝓳]
    apply 𝒠 rfl
    intro S _;rw [←𝒪,𝕤]
  rw [fG] at eS
  have hdiv:=div_le_div_of_nonneg_right eS fx.le
  rw [𝔔] at hdiv
  have fA:∑S∈I.powerset.filter (fun S=>S.card≤2*v),
        (-1:ℝ)^S.card* (((an p j).filter (fun F=> (∏f∈S,f)∣F)).card:ℝ)/ (p:ℝ)^j=
      ∑S∈I.powerset.filter (fun S=>S.card≤2*v),(-1:ℝ)^S.card*∏f∈S,(1/o p f):=by
    apply 𝒠 rfl
    intro S hS
    rcases 𝒜.mp hS with ⟨fK,fB⟩
    have bs:S⊆I:=𝒧.mp fK
    have fH: (∏f∈S,f).Monic:=monic_prod_of_monic _ _ (fun f hf=> (a0 f (bs hf)).1)
    have fw: (∏f∈S,f).natDegree≤j:=by
      rw [𝔅 _ _ (fun f hf=> (a0 f (bs hf)).1.ne_zero)]
      calc ∑f∈S,f.natDegree
          ≤∑_f∈S,m:=𝒥 (fun f hf=> (a2.mp (bs hf)).2.2.1)
        _=S.card*m:=by simp
        _≤2*v*m:=𝔙 m fB
        _≤j:=hj
    rw [et fH fw,mul_div_assoc]
    congr 1
    have fD: (0:ℝ)<p:=𝒾.mpr (Fact.out:p.Prime).pos
    have hpow: ((p^ (j- (∏f∈S,f).natDegree):ℕ):ℝ)/ (p:ℝ)^j=
        1/o p (∏f∈S,f):=by
      rw [𝕙,o,div_eq_div_iff fx.ne' (pow_pos fD _).ne',one_mul,←pow_add,Ī fw]
    rw [hpow,bG S (fun f=>f) (fun f hf=> (a0 f (bs hf)).1.ne_zero)]
    simp only [one_div,𝔀]
  rw [fA] at hdiv
  exact hdiv.trans (bt I (fun f=>1/o p f) fE fF v hv).2
lemma cy {p:ℕ} [Fact p.Prime] (I:Finset (ZMod p)[X])
    (hI:∀f∈I,f.Monic∧Irreducible f∧1≤f.natDegree)
    (S:Finset (ZMod p)[X])
    (hS:∀B∈S,B.Monic∧∀f∈UniqueFactorizationMonoid.normalizedFactors B,f∈I):
    ∑B∈S,1/o p B≤ (∏f∈I,(1-1/o p f))⁻¹:=by
  let N:=S.sup 𝔕
  have fD:∀f∈I,
      ∑k∈𝒦 (N+1),(1/o p f)^k≤ (1-1/o p f)⁻¹:=by
    intro f hf
    have fM:0≤1/o p f:=div_nonneg zero_le_one (af f)
    have fN:1/o p f<1:=by
      have h2:=aH (hI f hf).2.2
      rw [div_lt_one (aJ f)];linarith
    rw [geom_sum_eq fN.ne,inv_eq_one_div]
    have fA:0<1-1/o p f:=by linarith
    have fO:0≤ (1/o p f)^ (N+1):=pow_nonneg fM _
    have fI: ((1/o p f)^ (N+1)-1)/ (1/o p f-1)=
        (1- (1/o p f)^ (N+1))/ (1-1/o p f):=by
      rw [←neg_div_neg_eq];congr 1<;>ring
    rw [fI]
    exact div_le_div_of_nonneg_right (by linarith) fA.le
  have fy:∏f∈I,∑k∈𝒦 (N+1),(1/o p f)^k≤
      (∏f∈I,(1-1/o p f))⁻¹:=by
    rw [←𝔀]
    exact 𝓃 (fun f _=>𝒿 (fun k _=>pow_nonneg (div_nonneg zero_le_one (af f)) k)) fD
  refine le_trans ?_ fy
  rw [←𝔦 I,𝔥 (fun _:I=>𝒦 (N+1)) (fun f k=> (1/o p f.1)^k)]
  let box:Finset ((f:I)→ℕ):=𝒢 (fun _:I=>𝒦 (N+1))
  let toPoly: ((f:I)→ℕ)→ (ZMod p)[X]:=fun e=>∏f:I,f.1^ (e f)
  have eS:∀e: (f:I)→ℕ,
      UniqueFactorizationMonoid.normalizedFactors (toPoly e)=
        ∑f:I,𝒽 (e f) f.1:=by
    intro e
    have h1:toPoly e=(∑f:I,𝒽 (e f) f.1).prod:=by
      rw [𝔈];exact 𝒰 rfl (fun f _=>by simp)
    rw [h1]
    apply aR
    intro J hJ
    rcases 𝔤.mp hJ with ⟨f,_,fL⟩
    rw [𝔊 fL]
    exact ⟨(hI f.1 f.2).1,(hI f.1 f.2).2.1⟩
  have hinj:𝔓 toPoly:=by
    intro fv fw fK
    have bs:=congr_arg UniqueFactorizationMonoid.normalizedFactors fK
    rw [eS fv,eS fw] at bs
    funext f
    have hc:=congr_arg (𝕐 f.1) bs
    simp only [𝓶] at hc
    rw [𝒶 f (fun g _ a0=>by rw [𝒴,if_neg (fun h=>a0 (Subtype.ext h))]) (fun h=>absurd (𝒡 _) h),𝒶 f (fun g _ a0=>by rw [𝒴,if_neg (fun h=>a0 (Subtype.ext h))]) (fun h=>absurd (𝒡 _) h)] at hc
    simpa using hc
  have fE:∀e: (f:I)→ℕ,∏f:I,(1/o p f.1)^ (e f)=1/o p (toPoly e):=by
    intro e
    dsimp only [toPoly]
    rw [bG 𝒤 (fun f:I=>f.1^ (e f)) (fun f _=>pow_ne_zero _ (hI f.1 f.2).1.ne_zero)]
    simp only [one_div,𝔀,o,𝔨,inv_pow]
    congr 1
    apply 𝒰 rfl
    intro f _
    rw [←pow_mul,mul_comm]
  have fJ:S⊆box.image toPoly:=by
    intro B hB
    rcases hS B hB with ⟨cp,fC⟩
    let e: (f:I)→ℕ:=fun f=> (UniqueFactorizationMonoid.normalizedFactors B).count f.1
    refine 𝒳.mpr ⟨e, ?_, ?_⟩
    · rw [𝒣]
      intro f
      rw [𝒸,𝓴]
      have fB:e f≤B.natDegree:=by
        have fx:f.1^ (e f)∣B:=by
          rw [←aN cp]
          have fH:𝒽 (e f) f.1≤UniqueFactorizationMonoid.normalizedFactors B:=
            𝓷.mpr (fun J=>by
              by_cases hJ:J=f.1
              · subst hJ;simp [e]
              · rw [𝒴,if_neg (Ne.symm hJ)];exact 𝕢 _)
          simpa using 𝕃 fH
        have fF:=𝒷 fx cp.ne_zero
        rw [𝔨] at fF
        have fP:=(hI f.1 f.2).2.2
        nlinarith
      exact fB.trans (ķ (f:=𝔕) hB)
    · have h1:toPoly e=(∑f:I,𝒽 (e f) f.1).prod:=by
        rw [𝔈];exact 𝒰 rfl (fun f _=>by simp)
      rw [h1]
      have bs:∑f:I,𝒽 (e f) f.1=UniqueFactorizationMonoid.normalizedFactors B:=by
        ext J
        rw [𝓶]
        by_cases hJ:J∈I
        · rw [𝒶 ⟨J,hJ⟩]
          · simp [e]
          · intro f _ a0
            rw [𝒴,if_neg (fun h=>a0 (Subtype.ext h))]
          · intro h;exact absurd (𝒡 _) h
        · have h0: (UniqueFactorizationMonoid.normalizedFactors B).count J=0:=
            𝔏.mpr (fun fG=>hJ (fC J fG))
          rw [h0]
          apply 𝓧
          intro f _
          rw [𝒴,if_neg (fun (h:f.1=J)=>hJ (h▸f.2))]
      rw [bs,aN cp]
  calc ∑B∈S,1/o p B
      ≤∑B∈box.image toPoly,1/o p B:=𝒭 fJ (fun B _ _=>div_nonneg zero_le_one (af B))
    _=∑e∈box,1/o p (toPoly e):=𝓾 (fun fv _ fw _ h=>hinj h)
    _=∑e∈box,∏f:I,(1/o p f.1)^ (e f):=𝒠 rfl (fun e _=> (fE e).symm)
lemma bV (p m:ℕ) [Fact p.Prime]:
    ∏I∈Y p m,(1-1/o p I)≤2/ (m+1:ℝ):=by
  have fD:∀f∈ar p m,f.Monic∧Irreducible f∧1≤f.natDegree:=fun f hf=>
    ⟨(aS.mp hf).1,(aS.mp hf).2.2.2,(aS.mp hf).2.1⟩
  have fB:∀B∈au p m,B.Monic∧
      ∀f∈UniqueFactorizationMonoid.normalizedFactors B,f∈ar p m:=by
    intro B hB
    rcases aL.mp hB with ⟨fw,fI⟩
    refine ⟨fw,fun f hf=>aS.mpr ?_⟩
    have bs:=aE hf
    have a0:=UniqueFactorizationMonoid.irreducible_of_normalized_factor f hf
    have fK:1≤f.natDegree:=𝓁.mpr fun h0=>by
      have fJ:IsUnit f:=by
        rw [𝔌]
        exact (𝓢 a0.ne_zero).trans (by simp [h0])
      exact a0.not_isUnit fJ
    have fG:f.natDegree≤ m:=
      (𝒷 (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hf) fw.ne_zero).trans fI
    exact ⟨bs,fK,fG,a0⟩
  have fv:=cy (ar p m) fD (au p m) fB
  have fy:∑B∈au p m,1/o p B=(m+1:ℝ):=by
    rw [au,𝓽]
    · calc ∑d∈𝒦 (m+1),∑B∈an p d,1/o p B
          =∑d∈𝒦 (m+1),(1:ℝ):=by
            apply 𝒠 rfl
            intro d _
            have h1:∑B∈an p d,1/o p B=((an p d).card:ℝ)/ (p:ℝ)^d:=by
              rw [div_eq_mul_inv,←nsmul_eq_mul,←𝒼]
              exact 𝒠 rfl (fun B hB=>by rw [one_div,o,(aM.mp hB).2])
            rw [h1,cS,𝕙,div_self (pow_ne_zero d (𝒾.mpr (Fact.out:p.Prime).pos).ne')]
        _=(m+1:ℝ):=by simp
    · intro d₁ _ d₂ _ cp
      change Disjoint (an p d₁) (an p d₂)
      rw [𝓖]
      intro f h1 h2
      exact cp ((aM.mp h1).2.symm.trans (aM.mp h2).2)
  rw [fy] at fv
  have fN:0<∏I∈ar p m,(1-1/o p I):=by
    apply 𝕉
    intro I hI
    have h2:=aH (aS.mp hI).2.1
    have :1/o p I≤1/2:=by rw [div_le_div_iff₀ (aJ I) (by norm_num)];linarith
    linarith
  have eS:∏I∈ar p m,(1-1/o p I)≤1/ (m+1:ℝ):=by
    rw [one_div,←inv_inv (∏I∈ar p m,(1-1/o p I))]
    exact inv_anti₀ (show (0:ℝ)< (m:ℝ)+1 by positivity) fv
  by_cases hm:m=0
  · subst hm
    have :Y p 0= ∅ :=by
      ext f;simp only [a2,𝔫,iff_false];omega
    rw [this];norm_num
  · have fE: (X: (ZMod p)[X])∈ar p m:=by
      rw [aS]
      exact ⟨monic_X,by simp,by rw [𝖗];exact 𝓁.mpr hm,irreducible_X⟩
    have fF: (X: (ZMod p)[X])∉Y p m:=by
      rw [a2];simp
    have fL:ar p m=insert (X: (ZMod p)[X]) (Y p m):=by
      ext f
      simp only [𝓎,a2]
      constructor
      · intro hf
        by_cases fx:f.coeff 0=0
        · left
          rcases aS.mp hf with ⟨bs,_,_,a0⟩
          by_contra cp
          exact (dj bs a0).mp cp fx
        · right
          rcases aS.mp hf with ⟨bs,h1,h2,a0⟩
          exact ⟨bs,h1,h2,a0,fx⟩
      · rintro (rfl | ⟨bs,h1,h2,a0,_⟩)
        · exact fE
        · exact aS.mpr ⟨bs,h1,h2,a0⟩
    rw [fL,𝓨 fF] at eS
    have fA: (1/2:ℝ)≤1-1/o p (X: (ZMod p)[X]):=by
      have fM: (2:ℝ)≤p:=by exact_mod_cast (Fact.out:p.Prime).two_le
      have fH:o p (X: (ZMod p)[X])=p:=by simp [o]
      rw [fH]
      have :1/ (p:ℝ)≤1/2:=one_div_le_one_div_of_le (by norm_num) fM
      linarith
    have fC:0≤∏I∈Y p m,(1-1/o p I):=by
      apply 𝓄
      intro I hI
      have h2:=aH (a2.mp hI).2.1
      have :1/o p I≤1/2:=by rw [div_le_div_iff₀ (aJ I) (by norm_num)];linarith
      linarith
    have hmul: (1/2:ℝ)*∏I∈Y p m,(1-1/o p I)≤1/ (m+1:ℝ):=
      (mul_le_mul_of_nonneg_right fA fC).trans eS
    have h2:2/ (m+1:ℝ)=2* (1/ (m+1:ℝ)):=by ring
    linarith
lemma bO {p:ℕ} [Fact p.Prime] (I:Finset (ZMod p)[X])
    (hI:∀f∈I,f.Monic∧Irreducible f∧1≤f.natDegree)
    (S:Finset (ZMod p)[X])
    (hS:∀B∈S,B.Monic∧∀f∈UniqueFactorizationMonoid.normalizedFactors B,f∈I)
    (a0: (ZMod p)[X]→ℕ→ℝ)
    (_hw0:∀f∈I,a0 f 0=1)
    (fv:∀f∈I,∀k:ℕ,0≤a0 f k)
    (U: (ZMod p)[X]→ℝ)
    (hU:∀f∈I,∀N:ℕ,∑k∈𝒦 (N+1),a0 f k≤U f):
    ∑B∈S,∏f∈I,a0 f ((UniqueFactorizationMonoid.normalizedFactors B).count f)≤
      ∏f∈I,U f:=by
  let N:=S.sup 𝔕
  have fA:∏f∈I,∑k∈𝒦 (N+1),a0 f k≤∏f∈I,U f:=𝓃
      (fun f hf=>𝒿 (fun k _=>fv f hf k))
      (fun f hf=>hU f hf N)
  refine le_trans ?_ fA
  rw [←𝔦 I,𝔥 (fun _:I=>𝒦 (N+1)) (fun f k=>a0 f.1 k)]
  let box:Finset ((f:I)→ℕ):=𝒢 (fun _:I=>𝒦 (N+1))
  let toPoly: ((f:I)→ℕ)→ (ZMod p)[X]:=fun e=>∏f:I,f.1^ (e f)
  have fC:∀e: (f:I)→ℕ,
      UniqueFactorizationMonoid.normalizedFactors (toPoly e)=
        ∑f:I,𝒽 (e f) f.1:=by
    intro e
    have h1:toPoly e=(∑f:I,𝒽 (e f) f.1).prod:=by
      rw [𝔈];exact 𝒰 rfl (fun f _=>by simp)
    rw [h1]
    apply aR
    intro J hJ
    rcases 𝔤.mp hJ with ⟨f,_,fK⟩
    rw [𝔊 fK]
    exact ⟨(hI f.1 f.2).1,(hI f.1 f.2).2.1⟩
  have bs:∀ (e: (f:I)→ℕ) (f:I),
      (UniqueFactorizationMonoid.normalizedFactors (toPoly e)).count f.1=e f:=by
    intro e f
    rw [fC e,𝓶]
    rw [𝒶 f]
    · simp
    · intro g _ eS
      rw [𝒴,if_neg (fun h=>eS (Subtype.ext h))]
    · intro h;exact absurd (𝒡 _) h
  have hinj:𝔓 toPoly:=by
    intro fw fx fJ
    funext f
    have :=congr_arg (fun g=> (UniqueFactorizationMonoid.normalizedFactors g).count f.1) fJ
    rwa [bs fw f,bs fx f] at this
  have fI:S⊆box.image toPoly:=by
    intro B hB
    rcases hS B hB with ⟨cp,fE⟩
    let e: (f:I)→ℕ:=fun f=> (UniqueFactorizationMonoid.normalizedFactors B).count f.1
    refine 𝒳.mpr ⟨e, ?_, ?_⟩
    · rw [𝒣]
      intro f
      rw [𝒸,𝓴]
      have fB:e f≤B.natDegree:=by
        have fy:f.1^ (e f)∣B:=by
          rw [←aN cp]
          have fH:𝒽 (e f) f.1≤UniqueFactorizationMonoid.normalizedFactors B:=
            𝓷.mpr (fun J=>by
              by_cases hJ:J=f.1
              · subst hJ;simp [e]
              · rw [𝒴,if_neg (Ne.symm hJ)];exact 𝕢 _)
          simpa using 𝕃 fH
        have fF:=𝒷 fy cp.ne_zero
        rw [𝔨] at fF
        have fM:=(hI f.1 f.2).2.2
        nlinarith
      exact fB.trans (ķ (f:=𝔕) hB)
    · have h1:toPoly e=(∑f:I,𝒽 (e f) f.1).prod:=by
        rw [𝔈];exact 𝒰 rfl (fun f _=>by simp)
      rw [h1]
      have fL:∑f:I,𝒽 (e f) f.1=UniqueFactorizationMonoid.normalizedFactors B:=by
        ext J
        rw [𝓶]
        by_cases hJ:J∈I
        · rw [𝒶 ⟨J,hJ⟩]
          · simp [e]
          · intro f _ eS
            rw [𝒴,if_neg (fun h=>eS (Subtype.ext h))]
          · intro h;exact absurd (𝒡 _) h
        · have h0: (UniqueFactorizationMonoid.normalizedFactors B).count J=0:=
            𝔏.mpr (fun fG=>hJ (fE J fG))
          rw [h0]
          apply 𝓧
          intro f _
          rw [𝒴,if_neg (fun (h:f.1=J)=>hJ (h▸f.2))]
      rw [fL,aN cp]
  have fD:∀B: (ZMod p)[X],
      0≤∏f∈I,a0 f ((UniqueFactorizationMonoid.normalizedFactors B).count f):=fun B=>𝓄 (fun f hf=>fv f hf _)
  calc ∑B∈S,∏f∈I,a0 f ((UniqueFactorizationMonoid.normalizedFactors B).count f)
      ≤∑B∈box.image toPoly,∏f∈I,a0 f ((UniqueFactorizationMonoid.normalizedFactors B).count f):=𝒭 fI (fun B _ _=>fD B)
    _=∑e∈box,∏f∈I,a0 f ((UniqueFactorizationMonoid.normalizedFactors (toPoly e)).count f):=𝓾 (fun fw _ fx _ h=>hinj h)
    _=∑e∈box,∏f:I,a0 f.1 (e f):=by
        apply 𝒠 rfl
        intro e _
        rw [←𝔦 I]
        exact 𝒰 rfl (fun f _=>by rw [bs e f])
lemma aY {p m:ℕ} [Fact p.Prime] {B f: (ZMod p)[X]}
    (hB:IsSmooth m B) (hf:f∈UniqueFactorizationMonoid.normalizedFactors B):
    f∈Y p m:=by
  have eS:=aE hf
  have a0:=UniqueFactorizationMonoid.irreducible_of_normalized_factor f hf
  have cp:1≤f.natDegree:=𝓁.mpr fun h0=>by
    have bs:IsUnit f:=by
      rw [𝔌]
      exact (𝓢 a0.ne_zero).trans (by simp [h0])
    exact a0.not_isUnit bs
  exact a2.mpr ⟨eS,cp,(hB.2 f hf).2,a0,(hB.2 f hf).1⟩
lemma bL {p m:ℕ} [Fact p.Prime] {B: (ZMod p)[X]}
    (hB:IsSmooth m B):
    B.natDegree=∑f∈Y p m,
      (UniqueFactorizationMonoid.normalizedFactors B).count f*f.natDegree:=by
  have a0:B=∏f∈Y p m,f^ ((UniqueFactorizationMonoid.normalizedFactors B).count f):=by
    conv_lhs=>rw [←aN hB.1]
    have h1:∏f∈Y p m,f^ ((UniqueFactorizationMonoid.normalizedFactors B).count f)=
        (∑f∈Y p m,𝒽 ((UniqueFactorizationMonoid.normalizedFactors B).count f) f).prod:=by
      rw [𝔈];exact 𝒰 rfl (fun f _=>by simp)
    rw [h1]
    congr 1
    ext J
    rw [𝓶]
    by_cases hJ:J∈Y p m
    · rw [𝒶 J]
      · simp
      · intro f _ cp;rw [𝒴,if_neg cp]
      · intro h;exact absurd hJ h
    · have h0: (UniqueFactorizationMonoid.normalizedFactors B).count J=0:=
        𝔏.mpr (fun bs=>hJ (aY hB bs))
      rw [h0]
      symm
      apply 𝓧
      intro f hf
      rw [𝒴,if_neg (fun (h:f=J)=>hJ (h▸hf))]
  conv_lhs=>rw [a0]
  rw [𝔅 _ _ (fun f hf=>pow_ne_zero _ (a2.mp hf).1.ne_zero)]
  apply 𝒠 rfl
  intro f _
  rw [𝔨]
lemma dE {p m K:ℕ} [Fact p.Prime] {S: (ZMod p)[X]}
    (hS:IsSmooth m S) (fQ:K<S.natDegree):
    ∃D: (ZMod p)[X],IsSmooth m D∧D∣S∧K<D.natDegree+m∧D.natDegree≤K:=by
  let bs:=(aI S).filter (fun D=>D.natDegree≤K)
  have fD: (1: (ZMod p)[X])∈bs:=by
    rw [𝒜,aV hS.1]
    exact ⟨⟨monic_one,one_dvd S⟩,by simp⟩
  have fM:bs.Nonempty:=⟨1,fD⟩
  obtain ⟨D,fH,fG⟩:=Finset.exists_max_image bs 𝔕 fM
  rcases 𝒜.mp fH with ⟨fF,fI⟩
  rcases (aV hS.1).mp fF with ⟨a0,⟨Q,hQ⟩⟩
  have fJ:Q≠0:=right_ne_zero_of_mul (hQ▸hS.1.ne_zero)
  have eS:Q.Monic:=by
    have fx:=hS.1.leadingCoeff
    rw [hQ,𝓍,a0.leadingCoeff,one_mul] at fx
    exact fx
  have fv:0<Q.natDegree:=by
    have fP:S.natDegree=D.natDegree+Q.natDegree:=by
      rw [hQ,𝒲 a0.ne_zero fJ]
    omega
  have fA:UniqueFactorizationMonoid.normalizedFactors Q≠0:=by
    intro h0
    have fL:Q=1:=by
      have :=aN eS
      rw [h0,𝕑] at this
      exact this.symm
    rw [fL] at fv;simp at fv
  obtain ⟨I,hI⟩:=Multiset.exists_mem_of_ne_zero fA
  have fw:I∈UniqueFactorizationMonoid.normalizedFactors S:=by
    rw [hQ,aF a0 eS]
    exact 𝔹.mpr (Or.inr hI)
  have cp:=aE hI
  have fO:I.natDegree≤ m:=(hS.2 I fw).2
  have fB:D*I∣S:=by
    rw [hQ]
    exact mul_dvd_mul_left D (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hI)
  have fE:K< (D*I).natDegree:=by
    by_contra hle
    push Not at hle
    have fC:D*I∈bs:=by
      rw [𝒜,aV hS.1]
      exact ⟨⟨a0.mul cp,fB⟩,hle⟩
    have fK:=fG (D*I) fC
    rw [𝒲 a0.ne_zero cp.ne_zero] at fK
    have fN:1≤I.natDegree:=(a2.mp (aY hS fw)).2.1
    omega
  have fy:IsSmooth m D:=by
    refine ⟨a0,fun f hf=>hS.2 f ?_⟩
    rw [hQ,aF a0 eS]
    exact 𝔹.mpr (Or.inl hf)
  rw [𝒲 a0.ne_zero cp.ne_zero] at fE
  exact ⟨D,fy,⟨Q,hQ⟩,by omega,fI⟩
lemma dL {M n m:ℕ} (i₀:Fin 4) {C u:ℝ}
    (hC:1≤C) (gB:4*C≤ (m:ℝ)) (hu:2≤u):
    W M n (fun a=>u* (m:ℝ)< ((Z m (O (p4 i₀) a)).natDegree:ℝ))≤𝒞 (𝒞 C+C+23)* (m:ℝ)*𝒞 (-C*u)+
        a8 M n ⌊u* (m:ℝ)⌋₊:=by
  set p:=p4 i₀
  set K:=⌊u* (m:ℝ)⌋₊
  have fH:1≤ m:=by
    have : (4:ℝ)≤ m:=by linarith
    exact_mod_cast (show (1:ℝ)≤ m by linarith)
  have cp: (0:ℝ)< m:=𝒾.mpr fH
  set S:=(au p K).filter (fun D=>IsSmooth m D∧ (u-1)* (m:ℝ)< (D.natDegree:ℝ))
  have fP:∀a∈a5 M n,
      u* (m:ℝ)< ((Z m (O p a)).natDegree:ℝ)→
      ∃D∈S,D∣O p a:=by
    intro a _ gd
    have g6:K< (Z m (O p a)).natDegree:=by
      have g5: (K:ℝ)≤u* (m:ℝ):=𝔬 (by positivity)
      exact_mod_cast lt_of_le_of_lt g5 gd
    obtain ⟨D,a0,fZ,fQ,g4⟩:=
      dE (c3 m (O p a)) g6
    have fK:D∣O p a:=by
      calc D∣Z m (O p a):=fZ
        _∣O p a:=by
            have hmul:=b5 m (ba p a)
            exact ⟨ak m (O p a),hmul.symm⟩
    have fx: (u-1)* (m:ℝ)< (D.natDegree:ℝ):=by
      have h1:u* (m:ℝ)< (K:ℝ)+1:=𝔚 _
      have h2: (K:ℝ)+1≤ (D.natDegree:ℝ)+ (m:ℝ):=by exact_mod_cast fQ
      linarith
    exact ⟨D,𝒜.mpr ⟨aL.mpr ⟨a0.1,g4⟩,a0,fx⟩,fK⟩
  have gq:W M n (fun a=>u* (m:ℝ)< ((Z m (O p a)).natDegree:ℝ))≤
      ∑D∈S,W M n (fun a=>D∣O p a):=
    (aZ M n fP).trans (aT M n S (fun D a=>D∣O p a))
  have gj:∑D∈S,W M n (fun a=>D∣O p a)≤
      (∑D∈S,1/o p D)+a8 M n K:=by
    have gy:∑D∈S,W M n (fun a=>D∣O p a)≤
        (∑D∈S,1/o p D)+
        ∑D∈S, |W M n (fun a=>D∣O p a)-1/o p D| :=by
      rw [←𝓇]
      apply 𝒥
      intro D _
      linarith [le_abs_self (W M n (fun a=>D∣O p a)-1/o p D)]
    have g0:∀D∈S,D.Monic∧D.natDegree≤K∧D.coeff 0≠0:=by
      intro D hD
      rcases 𝒜.mp hD with ⟨ga,a0,_⟩
      exact ⟨a0.1,(aL.mp ga).2,bn a0⟩
    linarith [bJ M n K i₀ S g0]
  have fG:∑D∈S,1/o p D≤𝒞 (-C* (u-1))*∑D∈S,𝒞 (C* (D.natDegree:ℝ)/ (m:ℝ))/o p D:=by
    rw [𝒪]
    apply 𝒥
    intro D hD
    have fx: (u-1)* (m:ℝ)< (D.natDegree:ℝ):=(𝒜.mp hD).2.2
    have fN:1≤𝒞 (-C* (u-1))*𝒞 (C* (D.natDegree:ℝ)/ (m:ℝ)):=by
      rw [←𝓒,Real.one_le_exp_iff]
      have hdiv:u-1< (D.natDegree:ℝ)/ (m:ℝ):=(lt_div_iff₀ cp).mpr fx
      have gk:C* (D.natDegree:ℝ)/ (m:ℝ)=C* ((D.natDegree:ℝ)/ (m:ℝ)):=mul_div_assoc _ _ _
      nlinarith
    have hmul:=mul_le_mul_of_nonneg_right fN (div_nonneg zero_le_one (af D))
    have fI:𝒞 (-C* (u-1))*𝒞 (C* (D.natDegree:ℝ)/ (m:ℝ))* (1/o p D)=𝒞 (-C* (u-1))* (𝒞 (C* (D.natDegree:ℝ)/ (m:ℝ))/o p D):=by ring
    linarith
  let fA: (ZMod p)[X]→ℕ→ℝ:=fun f k=>
    (𝒞 (C* (f.natDegree:ℝ)/ (m:ℝ))/o p f)^k
  have eS:∀f∈Y p m,𝒞 (C* (f.natDegree:ℝ)/ (m:ℝ))/o p f≤ (3/4:ℝ):=by
    intro f hf
    have bs:1≤f.natDegree:=(a2.mp hf).2.1
    have fE: (2:ℝ)≤p:=by exact_mod_cast (Fact.out:p.Prime).two_le
    have g1:𝒞 (C/ (m:ℝ))/ (p:ℝ)≤3/4:=by
      have fC:C/ (m:ℝ)≤1/4:=by rw [div_le_iff₀ cp];linarith
      have fX:𝒞 (C/ (m:ℝ))≤𝒞 (1/4:ℝ):=𝓋.mpr fC
      have fv:𝒞 (1/4:ℝ)≤3/2:=by
        have h4: (𝒞 (1/4:ℝ))^4=𝒞 1:=by
          rw [←𝒯];norm_num
        have gA:𝒞 1<3:=lt_trans 𝓬 (by norm_num)
        nlinarith [𝒺 (1/4:ℝ),sq_nonneg ((𝒞 (1/4:ℝ))^2-9/4)]
      calc 𝒞 (C/ (m:ℝ))/ (p:ℝ)
          ≤ (3/2)/2:=div_le_div₀ (by norm_num) (fX.trans fv) (by norm_num) fE
        _=3/4:=by norm_num
    have fO:𝒞 (C* (f.natDegree:ℝ)/ (m:ℝ))/o p f=
        (𝒞 (C/ (m:ℝ))/ (p:ℝ))^f.natDegree:=by
      rw [div_pow,←𝒯,o];congr 2;ring
    rw [fO]
    calc (𝒞 (C/ (m:ℝ))/ (p:ℝ))^f.natDegree
        ≤ (3/4:ℝ)^f.natDegree:=pow_le_pow_left₀ (by positivity) g1 _
      _≤ (3/4:ℝ)^1:=pow_le_pow_of_le_one (by norm_num) (by norm_num) bs
      _=3/4:=pow_one _
  let U: (ZMod p)[X]→ℝ:=fun f=> (1-𝒞 (C* (f.natDegree:ℝ)/ (m:ℝ))/o p f)⁻¹
  have fU:=bO (Y p m)
    (fun f hf=> ⟨(a2.mp hf).1,(a2.mp hf).2.2.2.1,(a2.mp hf).2.1⟩)
    S (fun D hD=> ⟨(𝒜.mp hD).2.1.1,fun f hf=>aY (𝒜.mp hD).2.1 hf⟩)
    fA (fun _ _=>pow_zero _) (fun f _ k=>pow_nonneg (div_nonneg (𝒺 _).le (af f)) k)
    U (fun f hf N=>by
      have gh:𝒞 (C* (f.natDegree:ℝ)/ (m:ℝ))/o p f<1:=
        lt_of_le_of_lt (eS f hf) (by norm_num)
      dsimp only [fA,U]
      rw [geom_sum_eq gh.ne,inv_eq_one_div]
      have fM:0<1-𝒞 (C* (f.natDegree:ℝ)/ (m:ℝ))/o p f:=by linarith
      have fI: ((𝒞 (C* (f.natDegree:ℝ)/ (m:ℝ))/o p f)^ (N+1)-1)/
          (𝒞 (C* (f.natDegree:ℝ)/ (m:ℝ))/o p f-1)=
          (1- (𝒞 (C* (f.natDegree:ℝ)/ (m:ℝ))/o p f)^ (N+1))/
          (1-𝒞 (C* (f.natDegree:ℝ)/ (m:ℝ))/o p f):=by
        rw [←neg_div_neg_eq];congr 1<;>ring
      rw [fI]
      have gl:0≤ (𝒞 (C* (f.natDegree:ℝ)/ (m:ℝ))/o p f)^ (N+1):=
        pow_nonneg (div_nonneg (𝒺 _).le (af f)) (N+1)
      exact div_le_div_of_nonneg_right (by linarith) fM.le)
  have fY:∑D∈S,𝒞 (C* (D.natDegree:ℝ)/ (m:ℝ))/o p D=
      ∑D∈S,∏f∈Y p m,fA f ((UniqueFactorizationMonoid.normalizedFactors D).count f):=by
    apply 𝒠 rfl
    intro D hD
    have a0:IsSmooth m D:=(𝒜.mp hD).2.1
    have fF:=bL a0
    have g9:𝒞 (C* (D.natDegree:ℝ)/ (m:ℝ))=
        ∏f∈Y p m,(𝒞 (C* (f.natDegree:ℝ)/ (m:ℝ)))^
          ((UniqueFactorizationMonoid.normalizedFactors D).count f):=by
      rw [fF,ł,𝒪,𝔔,𝕬]
      apply 𝒰 rfl
      intro f _
      rw [←𝒯];congr 1;push_cast;ring
    have g8:o p D=
        ∏f∈Y p m,(o p f)^ ((UniqueFactorizationMonoid.normalizedFactors D).count f):=by
      rw [o,fF,←𝕗]
      apply 𝒰 rfl
      intro f _
      rw [o,←pow_mul,mul_comm]
    rw [g9,g8,←𝔎]
    exact 𝒰 rfl (fun f _=> (div_pow _ _ _).symm)
  have fL:∏f∈Y p m,U f≤𝒞 (𝒞 C+23)* (m:ℝ):=by
    have fR:∀f∈Y p m,
        U f≤𝒞 (𝒞 (C* (f.natDegree:ℝ)/ (m:ℝ))/o p f+
          4* (𝒞 (C* (f.natDegree:ℝ)/ (m:ℝ))/o p f)^2):=by
      intro f hf
      set x:=𝒞 (C* (f.natDegree:ℝ)/ (m:ℝ))/o p f
      have gE:0≤x:=div_nonneg (𝒺 _).le (af f)
      have gz:x≤3/4:=eS f hf
      have fB:0<1-x:=by linarith
      have hinv:U f=1/ (1-x):=by simp [U,x,one_div]
      rw [hinv,←𝓉 (div_pos one_pos fB)]
      apply 𝓋.mpr
      have gx:𝒝 (1/ (1-x))≤1/ (1-x)-1:=𝓚 (div_pos one_pos fB)
      have gw:1/ (1-x)-1≤x+4*x^2:=by
        have h1:1/ (1-x)-1=x/ (1-x):=by field_simp;ring
        rw [h1,div_le_iff₀ fB]
        nlinarith
      linarith
    have fJ:∏f∈Y p m,U f≤𝒞 (∑f∈Y p m,𝒞 (C* (f.natDegree:ℝ)/ (m:ℝ))/o p f+
          4*∑f∈Y p m,(𝒞 (C* (f.natDegree:ℝ)/ (m:ℝ))/o p f)^2):=by
      calc ∏f∈Y p m,U f
          ≤∏f∈Y p m,𝒞 (𝒞 (C* (f.natDegree:ℝ)/ (m:ℝ))/o p f+
              4* (𝒞 (C* (f.natDegree:ℝ)/ (m:ℝ))/o p f)^2):=𝓃 (fun f hf=>inv_nonneg.mpr (by linarith [eS f hf])) fR
        _=𝒞 (∑f∈Y p m,(𝒞 (C* (f.natDegree:ℝ)/ (m:ℝ))/o p f+
              4* (𝒞 (C* (f.natDegree:ℝ)/ (m:ℝ))/o p f)^2)):=(𝕬 _ _).symm
        _=_:=by rw [𝓇,𝒪]
    have gu:∑f∈Y p m,𝒞 (C* (f.natDegree:ℝ)/ (m:ℝ))/o p f≤𝒝 m+𝒞 C:=by
      have fy:Y p m⊆ar p m:=𝓦 _ _
      calc ∑f∈Y p m,𝒞 (C* (f.natDegree:ℝ)/ (m:ℝ))/o p f
          ≤∑f∈ar p m,𝒞 (C* (f.natDegree:ℝ)/ (m:ℝ))/o p f:=𝒭 fy (fun f _ _=>div_nonneg (𝒺 _).le (af f))
        _=∑d∈𝒵 1 m,∑f∈a9 p d,𝒞 (C* (d:ℝ)/ (m:ℝ))/o p f:=by
            rw [ar,𝓽]
            · apply 𝒠 rfl;intro d _
              exact 𝒠 rfl (fun f hf=>by rw [(ag.mp hf).2.1])
            · intro d₁ _ d₂ _ fD
              change Disjoint (a9 p d₁) (a9 p d₂)
              rw [𝓖]
              intro f h1 h2;exact fD ((ag.mp h1).2.1.symm.trans (ag.mp h2).2.1)
        _≤∑d∈𝒵 1 m,𝒞 (C* (d:ℝ)/ (m:ℝ))/ (d:ℝ):=by
            apply 𝒥;intro d hd
            have h1:∑f∈a9 p d,𝒞 (C* (d:ℝ)/ (m:ℝ))/o p f=𝒞 (C* (d:ℝ)/ (m:ℝ))*∑f∈a9 p d,1/o p f:=by
              rw [𝒪];exact 𝒠 rfl (fun f _=>by ring)
            rw [h1]
            have hmul:=mul_le_mul_of_nonneg_left (bU p d (𝓂.mp hd).1)
              (𝒺 (C* (d:ℝ)/ (m:ℝ))).le
            rwa [mul_one_div] at hmul
        _≤∑d∈𝒵 1 m,((1:ℝ)/ (d:ℝ)+ (𝒞 C-1)/ (m:ℝ)):=by
            apply 𝒥;intro d hd
            have bs:1≤d:=(𝓂.mp hd).1
            have gb:d≤ m:=(𝓂.mp hd).2
            have fT: (0:ℝ)<d:=𝒾.mpr bs
            have gg:0≤ (d:ℝ)/ (m:ℝ):=by positivity
            have gD: (d:ℝ)/ (m:ℝ)≤1:=(div_le_one cp).mpr (by exact_mod_cast gb)
            have fw:=convexOn_exp.2 (𝖈 (0:ℝ)) (𝖈 C)
              (show 0≤1- (d:ℝ)/ (m:ℝ) by linarith) gg (by ring)
            simp only [smul_eq_mul,mul_zero,zero_add,Ļ,mul_one] at fw
            have g7: (d:ℝ)/ (m:ℝ)*C=C* (d:ℝ)/ (m:ℝ):=by ring
            rw [g7] at fw
            have hdiv:=div_le_div_of_nonneg_right fw fT.le
            have gm: (1- (d:ℝ)/ (m:ℝ)+ (d:ℝ)/ (m:ℝ)*𝒞 C)/ (d:ℝ)=
                1/ (d:ℝ)+ (𝒞 C-1)/ (m:ℝ):=by field_simp;ring
            linarith
        _=(∑d∈𝒵 1 m,(1:ℝ)/ (d:ℝ))+ (𝒞 C-1):=by
            rw [𝓇,𝒼,Ě,𝖃,nsmul_eq_mul]
            field_simp
        _≤ (1+𝒝 m)+ (𝒞 C-1):=by linarith [harmonic_le_one_add_log m fH]
        _=𝒝 m+𝒞 C:=by ring
    have gv:4*∑f∈Y p m,(𝒞 (C* (f.natDegree:ℝ)/ (m:ℝ))/o p f)^2≤23:=by
      have fy:Y p m⊆ar p m:=𝓦 _ _
      have fE: (2:ℝ)≤p:=by exact_mod_cast (Fact.out:p.Prime).two_le
      have fS:𝒞 (2*C/ (m:ℝ))/ (p:ℝ)≤17/20:=by
        have fC:2*C/ (m:ℝ)≤1/2:=by rw [div_le_iff₀ cp];linarith
        have fW:𝒞 (2*C/ (m:ℝ))≤𝒞 (1/2:ℝ):=𝓋.mpr fC
        have fv:𝒞 (1/2:ℝ)≤17/10:=by
          have h2: (𝒞 (1/2:ℝ))^2=𝒞 1:=by rw [←𝒯];norm_num
          have he:𝒞 1<2.72:=lt_trans 𝓬 (by norm_num)
          nlinarith [𝒺 (1/2:ℝ)]
        calc 𝒞 (2*C/ (m:ℝ))/ (p:ℝ)
            ≤ (17/10)/2:=div_le_div₀ (by norm_num) (fW.trans fv) (by norm_num) fE
          _=17/20:=by norm_num
      have gn:∑f∈Y p m,(𝒞 (C* (f.natDegree:ℝ)/ (m:ℝ))/o p f)^2≤
          ∑d∈𝒵 1 m,(17/20:ℝ)^d:=by
        calc ∑f∈Y p m,(𝒞 (C* (f.natDegree:ℝ)/ (m:ℝ))/o p f)^2
            ≤∑f∈ar p m,(𝒞 (C* (f.natDegree:ℝ)/ (m:ℝ))/o p f)^2:=𝒭 fy (fun f _ _=>sq_nonneg _)
          _=∑d∈𝒵 1 m,∑f∈a9 p d,(𝒞 (C* (d:ℝ)/ (m:ℝ))/o p f)^2:=by
              rw [ar,𝓽]
              · apply 𝒠 rfl;intro d _
                exact 𝒠 rfl (fun f hf=>by rw [(ag.mp hf).2.1])
              · intro d₁ _ d₂ _ fD
                change Disjoint (a9 p d₁) (a9 p d₂)
                rw [𝓖]
                intro f h1 h2;exact fD ((ag.mp h1).2.1.symm.trans (ag.mp h2).2.1)
          _≤∑d∈𝒵 1 m,(17/20:ℝ)^d:=by
              apply 𝒥;intro d hd
              have bs:1≤d:=(𝓂.mp hd).1
              have gC: (0:ℝ)< (p:ℝ)^d:=pow_pos (by linarith) d
              have h1:∑f∈a9 p d,(𝒞 (C* (d:ℝ)/ (m:ℝ))/o p f)^2=
                  ((a9 p d).card:ℝ)* ((𝒞 (C* (d:ℝ)/ (m:ℝ)))^2/ ((p:ℝ)^d)^2):=by
                rw [←nsmul_eq_mul,←𝒼]
                apply 𝒠 rfl;intro f hf
                rw [div_pow,o,(ag.mp hf).2.1]
              rw [h1]
              have hc:=c6 p d bs
              have gp: (1:ℝ)≤d:=by exact_mod_cast bs
              have g2: (𝒞 (C* (d:ℝ)/ (m:ℝ)))^2/ (p:ℝ)^d=
                  (𝒞 (2*C/ (m:ℝ))/ (p:ℝ))^d:=by
                rw [div_pow,←𝒯,←𝒯];congr 2;push_cast;ring
              calc ((a9 p d).card:ℝ)* ((𝒞 (C* (d:ℝ)/ (m:ℝ)))^2/ ((p:ℝ)^d)^2)
                  ≤ ((p:ℝ)^d/ (d:ℝ))* ((𝒞 (C* (d:ℝ)/ (m:ℝ)))^2/ ((p:ℝ)^d)^2):=by gcongr
                _=((𝒞 (C* (d:ℝ)/ (m:ℝ)))^2/ (p:ℝ)^d)/ (d:ℝ):=by field_simp
                _≤ ((𝒞 (C* (d:ℝ)/ (m:ℝ)))^2/ (p:ℝ)^d)/1:=by gcongr
                _=(𝒞 (2*C/ (m:ℝ))/ (p:ℝ))^d:=by rw [div_one,g2]
                _≤ (17/20:ℝ)^d:=pow_le_pow_left₀ (by positivity) fS d
      have gr:∑d∈𝒵 1 m,(17/20:ℝ)^d≤17/3:=by
        have g3:∀k:ℕ,∑d∈𝒵 1 k,(17/20:ℝ)^d=
            (17/3:ℝ)* (1- (17/20:ℝ)^k):=by
          intro k
          induction k with
          | zero=>simp
          | succ k ih=>
            have gf:𝒵 1 (k+1)=insert (k+1) (𝒵 1 k):=by
              ext x;simp only [𝓂,𝓎];omega
            rw [gf,𝔁 (by simp),ih];ring
        rw [g3 m]
        nlinarith [pow_nonneg (by norm_num : (0:ℝ)≤17/20) m]
      linarith
    calc ∏f∈Y p m,U f
        ≤𝒞 (𝒝 m+𝒞 C+23):=
          fJ.trans (𝓋.mpr (by linarith))
      _=𝒞 (𝒞 C+23)*𝒞 (𝒝 m):=by rw [←𝓒];congr 1;ring
      _=𝒞 (𝒞 C+23)* (m:ℝ):=by rw [𝓉 cp]
  have gs:∑D∈S,1/o p D≤𝒞 (𝒞 C+C+23)* (m:ℝ)*𝒞 (-C*u):=by
    calc ∑D∈S,1/o p D
        ≤𝒞 (-C* (u-1))* (𝒞 (𝒞 C+23)* (m:ℝ)):=by
          rw [fY] at fG
          exact fG.trans (mul_le_mul_of_nonneg_left (fU.trans fL) (𝒺 _).le)
      _=𝒞 (𝒞 C+C+23)* (m:ℝ)*𝒞 (-C*u):=by
          calc 𝒞 (-C* (u-1))* (𝒞 (𝒞 C+23)* (m:ℝ))
              =(𝒞 (-C* (u-1))*𝒞 (𝒞 C+23))* (m:ℝ):=by ring
            _=(𝒞 (𝒞 C+C+23)*𝒞 (-C*u))* (m:ℝ):=by
                congr 1;rw [←𝓒,←𝓒];congr 1;ring
            _=𝒞 (𝒞 C+C+23)* (m:ℝ)*𝒞 (-C*u):=by ring
  linarith
lemma bK {p:ℕ} [Fact p.Prime] {f D: (ZMod p)[X]}
    (a0:f.Monic) (fw:Irreducible f) (eS:D.Monic) (cp:f∣D):
    f∈UniqueFactorizationMonoid.normalizedFactors D:=by
  rcases cp with ⟨Q,hQ⟩
  have fv:Q.Monic:=by
    have bs:=eS.leadingCoeff
    rw [hQ,𝓍,a0.leadingCoeff,one_mul] at bs
    exact bs
  rw [hQ,aF a0 fv,
    UniqueFactorizationMonoid.normalizedFactors_irreducible fw,a0.normalize_eq_self]
  exact 𝔹.mpr (Or.inl (Multiset.mem_singleton_self f))
lemma cw {p:ℕ} [Fact p.Prime] (D: (ZMod p)[X]) (hD:D.Monic)
    (T:Finset ((ZMod p)[X]×Finset (ZMod p)[X]))
    (hT:∀x∈T,x.1.Monic∧ (∀f∈x.2,f.Monic∧Irreducible f)∧x.1* (∏f∈x.2,f)=D):
    T.card≤2^a1 D:=by
  let S:=(UniqueFactorizationMonoid.normalizedFactors D).toFinset
  have fx:∀x∈T,x.2∈S.powerset:=by
    intro x hx
    rcases hT x hx with ⟨fE,fv,fC⟩
    rw [𝒧]
    intro f hf
    rw [𝒹]
    have fB:f∣D:=by
      rw [←fC]
      exact (𝓩 (fun g=>g) hf).trans (dvd_mul_left _ _)
    exact bK (fv f hf).1 (fv f hf).2 hD fB
  have hinj:∀x₁∈T,∀a0∈T,x₁.2=a0.2→x₁=a0:=by
    intro x₁ bs a0 cp eS
    rcases hT x₁ bs with ⟨_,fA,fy⟩
    rcases hT a0 cp with ⟨_,_,fw⟩
    have fD: (∏f∈x₁.2,f)≠0:=𝓿.mpr (fun f hf=> (fA f hf).1.ne_zero)
    have hB:x₁.1=a0.1:=mul_right_cancel₀ fD (fy.trans (eS▸fw).symm)
    exact Prod.ext hB eS
  calc T.card≤S.powerset.card:=𝕌 Prod.snd fx (fun x₁ bs a0 cp h=>hinj x₁ bs a0 cp h)
    _=2^a1 D:=by rw [Ė,a1]
lemma f3 {M n m K_deg K_tot:ℕ} (i₀:Fin 4)
    (hm:200≤ m)
    (hK:K_deg+2* ⌈(3:ℝ)/2+2*𝒝 ((max 11 (m/24):ℕ):ℝ)⌉₊* (m/24)≤K_tot):
    let p:=p4 i₀
    let K:=⌈3* (1+𝒝 m)⌉₊
    let fw (j:ℕ):Finset ((ZMod p)[X]× (ZMod p)[X]):=
      ((au p K_deg).filter (fun B=>IsSmooth j B∧a1 B=K-1)).product
        ((a9 p j).filter (fun J=>J.coeff 0≠0))
      |>.filter (fun BJ=> (BJ.1*BJ.2).natDegree≤K_deg)
    let v (j:ℕ):ℕ:=⌈(3:ℝ)/2+2*𝒝 ((max 11 ((j-1)/24):ℕ):ℝ)⌉₊
    ∑j∈𝒵 1 m,∑BJ∈fw j,
        ∑S∈ (Y p ((j-1)/24)).powerset.filter (fun S=>S.card≤2*v j),
          |W M n (fun a=>BJ.1*BJ.2* (∏f∈S,f)∣O p a)-1/o p (BJ.1*BJ.2*∏f∈S,f)| ≤
      ((2*m:ℝ)^8)*a8 M n K_tot:=by
  intro p K fw v
  have g8:1≤ m:=by omega
  have fB: (0:ℝ)< m:=𝒾.mpr g8
  have gD: (5:ℝ)≤𝒝 m:=by
    have fN:𝒞 5≤ (m:ℝ):=by
      have he:𝒞 1<2.72:=lt_trans 𝓬 (by norm_num)
      have h5:𝒞 5=(𝒞 1)^5:=by rw [←𝒯];norm_num
      have fX: (2.72:ℝ)^5<200:=by norm_num
      have hpow: (𝒞 1)^5< (2.72:ℝ)^5:=pow_lt_pow_left₀ he (𝒺 1).le (by norm_num)
      have fJ: (200:ℝ)≤ m:=by exact_mod_cast hm
      linarith
    calc (5:ℝ)=𝒝 (𝒞 5):=(𝔩 5).symm
      _≤𝒝 m:=𝓀 (𝒺 5) fN
  have gL:1≤K:=𝓁.mpr fun h=>by
    have hle:3* (1+𝒝 m)≤ (K:ℝ):=𝔘 _
    rw [h,𝔛] at hle;linarith
  have g6:∀j∈𝒵 1 m,
      ∑BJ∈fw j,∑S∈ (Y p ((j-1)/24)).powerset.filter (fun S=>S.card≤2*v j),
        |W M n (fun a=>BJ.1*BJ.2* (∏f∈S,f)∣O p a)-1/o p (BJ.1*BJ.2*∏f∈S,f)| ≤
      ((2*m:ℝ)^7)*a8 M n K_tot:=by
    intro j hj
    have gT:j≤ m:=(𝓂.mp hj).2
    let Pj:=(fw j).product ((Y p ((j-1)/24)).powerset.filter (fun S=>S.card≤2*v j))
    let a0: ((ZMod p)[X]× (ZMod p)[X])×Finset (ZMod p)[X]→ (ZMod p)[X]:=
      fun x=>x.1.1*x.1.2*∏f∈x.2,f
    rw [←𝔄]
    have g5:∑x∈Pj, |W M n (fun a=>a0 x∣O p a)-1/o p (a0 x)| =
        ∑D∈Pj.image a0,((Pj.filter (fun x=>a0 x=D)).card:ℝ)*
          |W M n (fun a=>D∣O p a)-1/o p D| :=by
      rw [←𝔺 (g:=a0) (fun x hx=>𝔱 a0 hx)]
      apply 𝒠 rfl;intro D _
      calc ∑x∈Pj.filter (fun x=>a0 x=D), |W M n (fun a=>a0 x∣O p a)-1/o p (a0 x)|
          =∑_x∈Pj.filter (fun x=>a0 x=D), |W M n (fun a=>D∣O p a)-1/o p D| :=𝒠 rfl (fun x hx=>by rw [(𝒜.mp hx).2])
        _=_:=by rw [𝒼,nsmul_eq_mul]
    change ∑x∈Pj, |W M n (fun a=>a0 x∣O p a)-1/o p (a0 x)| ≤_
    rw [g5]
    have fY:∀D∈Pj.image a0,((Pj.filter (fun x=>a0 x=D)).card:ℝ)≤ (2*m:ℝ)^7:=by
      intro D hD
      rcases 𝒳.mp hD with ⟨x0,gz,rfl⟩
      have fK:=𝒱.mp gz
      have fy:=𝒱.mp (𝒜.mp fK.1).1
      have fC:x0.1.1.Monic:=(𝒜.mp fy.1).2.1.1
      have gJ:a1 x0.1.1=K-1:=(𝒜.mp fy.1).2.2
      have fA:x0.1.2.Monic:=(ag.mp (𝒜.mp fy.2).1).1
      have gb:Irreducible x0.1.2:=(ag.mp (𝒜.mp fy.2).1).2.2
      have fI:=𝒜.mp fK.2
      have fG:∀f∈x0.2,f.Monic∧Irreducible f:=fun f hf=>
        ⟨(a2.mp (𝒧.mp fI.1 hf)).1,
         (a2.mp (𝒧.mp fI.1 hf)).2.2.2.1⟩
      have fH: (∏f∈x0.2,f).Monic:=monic_prod_of_monic _ _ (fun f hf=> (fG f hf).1)
      have fO: (a0 x0).Monic:=(fC.mul fA).mul fH
      have gN:a1 x0.1.2=1:=by
        unfold a1
        rw [UniqueFactorizationMonoid.normalizedFactors_irreducible gb,fA.normalize_eq_self]
        simp
      have gM:a1 (∏f∈x0.2,f)≤x0.2.card:=by
        unfold a1
        have gx:UniqueFactorizationMonoid.normalizedFactors (∏f∈x0.2,f)=x0.2.val:=by
          rw [𝔞,𝕟]
          exact aR x0.2.val (fun f hf=>fG f hf)
        rw [gx]
        exact 𝕖 x0.2.val
      have fZ:a1 (a0 x0)≤K+2*v j:=by
        change a1 (x0.1.1*x0.1.2*∏f∈x0.2,f)≤K+2*v j
        have h1:=bD (fC.mul fA) fH
        have h2:=bD fC fA
        omega
      have g4: (Pj.filter (fun x=>a0 x=a0 x0)).card≤a1 (a0 x0)*2^a1 (a0 x0):=by
        let fv:=(UniqueFactorizationMonoid.normalizedFactors (a0 x0)).toFinset
        let fD: (((ZMod p)[X]× (ZMod p)[X])×Finset (ZMod p)[X])→ (ZMod p)[X]×Finset (ZMod p)[X]:=
          fun x=> (x.1.2,x.2)
        have hinj:𝕼 fD (Pj.filter (fun x=>a0 x=a0 x0)):=by
          intro x₁ fL bs fM fW
          have h1:=(𝒜.mp fL).1
          have h2:=(𝒜.mp fM).1
          have gl:=(𝒜.mp fL).2
          have gm:=(𝒜.mp fM).2
          change (x₁.1.2,x₁.2)=(bs.1.2,bs.2) at fW
          rcases Prod.mk.inj fW with ⟨fR,fT⟩
          have gk:x₁.1.2.Monic:=(ag.mp (𝒜.mp (𝒱.mp (𝒜.mp (𝒱.mp h1).1).1).2).1).1
          have gj: (∏f∈x₁.2,f).Monic:=monic_prod_of_monic _ _ (fun f hf=>
            (a2.mp (𝒧.mp (𝒜.mp (𝒱.mp h1).2).1 hf)).1)
          have gw: (x₁.1.2*∏f∈x₁.2,f)≠0:=(gk.mul gj).ne_zero
          have gh:x₁.1.1=bs.1.1:=mul_right_cancel₀ gw (by
            calc x₁.1.1* (x₁.1.2*∏f∈x₁.2,f)=a0 x₁:=(mul_assoc _ _ _).symm
              _=a0 bs:=gl.trans gm.symm
              _=bs.1.1* (x₁.1.2*∏f∈x₁.2,f):=by change bs.1.1*bs.1.2*∏f∈bs.2,f=_;rw [←fR,←fT];exact mul_assoc _ _ _)
          exact Prod.ext (Prod.ext gh fR) fT
        have gf:∀x∈Pj.filter (fun x=>a0 x=a0 x0),fD x∈fv.product fv.powerset:=by
          intro x hx
          rcases 𝒜.mp hx with ⟨gA,fU⟩
          have cp:=𝒱.mp gA
          have eS:=𝒱.mp (𝒜.mp cp.1).1
          have gr:x.1.2.Monic:=(ag.mp (𝒜.mp eS.2).1).1
          have gq:Irreducible x.1.2:=(ag.mp (𝒜.mp eS.2).1).2.2
          refine 𝒱.mpr ⟨?_, ?_⟩
          · rw [𝒹]
            have fF:x.1.2∣a0 x0:=by rw [←fU];exact (dvd_mul_left _ _).trans (dvd_mul_right _ _)
            exact bK gr gq fO fF
          · rw [𝒧]
            intro f hf
            rw [𝒹]
            have gu:=(a2.mp (𝒧.mp (𝒜.mp cp.2).1 hf)).1
            have gs:=(a2.mp (𝒧.mp (𝒜.mp cp.2).1 hf)).2.2.2.1
            have fF:f∣a0 x0:=by rw [←fU];exact (𝓩 (fun g=>g) hf).trans (dvd_mul_left _ _)
            exact bK gu gs fO fF
        calc (Pj.filter (fun x=>a0 x=a0 x0)).card
            ≤ (fv.product fv.powerset).card:=𝕌 fD gf hinj
          _=a1 (a0 x0)*2^a1 (a0 x0):=by change (fv×ˢ fv.powerset).card=_;rw [Finset.card_product,Ė,a1]
      have gE: (a1 (a0 x0):ℝ)≤7*𝒝 m+9:=by
        have gO: (K:ℝ)<3* (1+𝒝 m)+1:=𝓮 (by linarith)
        have gB:0≤𝒝 ((max 11 ((j-1)/24):ℕ):ℝ):=𝓼 (by exact_mod_cast (le_max_left 11 ((j-1)/24) |>le_trans (by omega :1≤11)))
        have gQ: (v j:ℝ)<3/2+2*𝒝 ((max 11 ((j-1)/24):ℕ):ℝ)+1:=𝓮 (by linarith)
        have gC:𝒝 ((max 11 ((j-1)/24):ℕ):ℝ)≤𝒝 m:=𝓀 (by exact_mod_cast (lt_of_lt_of_le (by omega :0<11) (le_max_left 11 _))) (by exact_mod_cast (max_le (by omega) (by omega):max 11 ((j-1)/24)≤ m))
        have gI: (a1 (a0 x0):ℝ)≤ (K:ℝ)+2* (v j:ℝ):=by exact_mod_cast fZ
        linarith
      have g9: (2:ℝ)^a1 (a0 x0)≤2^9* (m:ℝ)^5:=by
        have gP:𝒝 2<0.7:=lt_trans 𝔳 (by norm_num)
        have gn: (2:ℝ)^a1 (a0 x0)=𝒞 ((a1 (a0 x0):ℝ)*𝒝 2):=by
          rw [𝒯,𝓉 (by norm_num)]
        have gp: (2:ℝ)^9* (m:ℝ)^5=𝒞 (9*𝒝 2+5*𝒝 m):=by
          rw [𝓒,show (9:ℝ)*𝒝 2=((9:ℕ):ℝ)*𝒝 2 by norm_num,
            show (5:ℝ)*𝒝 m=((5:ℕ):ℝ)*𝒝 m by norm_num,𝒯,𝒯,𝓉 (by norm_num),𝓉 fB]
        rw [gn,gp]
        apply 𝓋.mpr
        nlinarith [𝔝 (by norm_num : (1:ℝ)<2)]
      have g0: (a1 (a0 x0):ℝ)≤ (m:ℝ)/2:=by
        have gG:𝒝 m≤6+ (m:ℝ)/200:=by
          have h1:𝒝 ((m:ℝ)/200)≤ (m:ℝ)/200-1:=𝓚 (by positivity)
          rw [ŀ fB.ne' (by norm_num)] at h1
          have fN:𝒝 200≤6:=by
            have fX: (200:ℝ)≤𝒞 6:=by
              have gv: (2.71:ℝ)<𝒞 1:=lt_trans (by norm_num) 𝕛
              have h6:𝒞 6=(𝒞 1)^6:=by rw [←𝒯];norm_num
              have hpow: (2.71:ℝ)^6< (𝒞 1)^6:=pow_lt_pow_left₀ gv (by norm_num) (by norm_num)
              have gS: (200:ℝ)< (2.71:ℝ)^6:=by norm_num
              linarith
            calc 𝒝 200≤𝒝 (𝒞 6):=𝓀 (by norm_num) fX
              _=6:=𝔩 6
          linarith
        have fJ: (200:ℝ)≤ m:=by exact_mod_cast hm
        linarith
      have g7: ((Pj.filter (fun x=>a0 x=a0 x0)).card:ℝ)≤
          (a1 (a0 x0):ℝ)* (2:ℝ)^a1 (a0 x0):=by exact_mod_cast g4
      have fJ: (200:ℝ)≤ m:=by exact_mod_cast hm
      calc ((Pj.filter (fun x=>a0 x=a0 x0)).card:ℝ)
          ≤ (a1 (a0 x0):ℝ)* (2:ℝ)^a1 (a0 x0):=g7
        _≤ ((m:ℝ)/2)* (2^9* (m:ℝ)^5):=
            mul_le_mul g0 g9 (by positivity) (by positivity)
        _=256* (m:ℝ)^6:=by ring
        _≤ (128* (m:ℝ))* (m:ℝ)^6:=
            mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg fB.le 6)
        _=(2*m:ℝ)^7:=by ring
    have g2:∀D∈Pj.image a0,D.Monic∧D.natDegree≤K_tot∧D.coeff 0≠0:=by
      intro D hD
      rcases 𝒳.mp hD with ⟨x,hx,rfl⟩
      have cp:=𝒱.mp hx
      have eS:=𝒱.mp (𝒜.mp cp.1).1
      have fE:IsSmooth j x.1.1:=(𝒜.mp eS.1).2.1
      have fQ:x.1.2.Monic:=(ag.mp (𝒜.mp eS.2).1).1
      have gd:x.1.2.coeff 0≠0:=(𝒜.mp eS.2).2
      have gF: (x.1.1*x.1.2).natDegree≤K_deg:=(𝒜.mp cp.1).2
      have fS:=𝒜.mp cp.2
      have fx:x.2⊆Y p ((j-1)/24):=𝒧.mp fS.1
      have fP: (∏f∈x.2,f).Monic:=monic_prod_of_monic _ _ (fun f hf=> (a2.mp (fx hf)).1)
      have ga: (∏f∈x.2,f).coeff 0≠0:=by
        have g1: (∏f∈x.2,f).coeff 0=∏f∈x.2,f.coeff 0:=by
          induction x.2 using 𝔿 with
          | empty=>simp
          | cons a s ha ih=>rw [𝔒,𝔒,𝓊,ih]
        rw [g1]
        exact 𝓿.mpr (fun f hf=> (a2.mp (fx hf)).2.2.2.2)
      have gK: (∏f∈x.2,f).natDegree≤2*v j* ((j-1)/24):=by
        rw [𝔅 _ _ (fun f hf=> (a2.mp (fx hf)).1.ne_zero)]
        calc ∑f∈x.2,f.natDegree
            ≤∑_f∈x.2,((j-1)/24):=𝒥 (fun f hf=> (a2.mp (fx hf)).2.2.1)
          _=x.2.card* ((j-1)/24):=by simp
          _≤2*v j* ((j-1)/24):=𝔙 _ fS.2
      have gg:v j≤ ⌈(3:ℝ)/2+2*𝒝 ((max 11 (m/24):ℕ):ℝ)⌉₊:=by
        apply č
        have h1:max 11 ((j-1)/24)≤ max 11 (m/24):=max_le_max le_rfl (𝕎 (by omega))
        have gR:𝒝 ((max 11 ((j-1)/24):ℕ):ℝ)≤𝒝 ((max 11 (m/24):ℕ):ℝ):=𝓀 (by exact_mod_cast (lt_of_lt_of_le (by omega :0<11) (le_max_left 11 _))) (by exact_mod_cast h1)
        linarith
      refine ⟨(fE.1.mul fQ).mul fP, ?_, ?_⟩
      · rw [𝒲 (fE.1.mul fQ).ne_zero fP.ne_zero]
        have g3: (j-1)/24≤ m/24:=𝕎 (by omega)
        have gH:2*v j* ((j-1)/24)≤2* ⌈(3:ℝ)/2+2*𝒝 ((max 11 (m/24):ℕ):ℝ)⌉₊* (m/24):=ļ (𝔮 2 gg) g3
        omega
      · rw [𝓊,𝓊]
        exact mul_ne_zero (mul_ne_zero (bn fE) gd) ga
    calc ∑D∈Pj.image a0,((Pj.filter (fun x=>a0 x=D)).card:ℝ)*
            |W M n (fun a=>D∣O p a)-1/o p D|
        ≤∑D∈Pj.image a0,((2*m:ℝ)^7)* |W M n (fun a=>D∣O p a)-1/o p D| :=𝒥 (fun D hD=>mul_le_mul_of_nonneg_right (fY D hD) (abs_nonneg _))
      _=((2*m:ℝ)^7)*∑D∈Pj.image a0, |W M n (fun a=>D∣O p a)-1/o p D| :=
          (𝒪 _ _ _).symm
      _≤ ((2*m:ℝ)^7)*a8 M n K_tot:=
          mul_le_mul_of_nonneg_left (bJ M n K_tot i₀ (Pj.image a0) g2) (by positivity)
  calc ∑j∈𝒵 1 m,∑BJ∈fw j,
          ∑S∈ (Y p ((j-1)/24)).powerset.filter (fun S=>S.card≤2*v j),
            |W M n (fun a=>BJ.1*BJ.2* (∏f∈S,f)∣O p a)-1/o p (BJ.1*BJ.2*∏f∈S,f)|
      ≤∑_j∈𝒵 1 m,((2*m:ℝ)^7)*a8 M n K_tot:=𝒥 g6
    _=(m:ℝ)* (((2*m:ℝ)^7)*a8 M n K_tot):=by
        rw [𝒼,Ě,𝖃,nsmul_eq_mul]
    _≤ ((2*m:ℝ)^8)*a8 M n K_tot:=by
        have gy:0≤a8 M n K_tot:=𝒿 (fun d _=>𝒿 (fun c _=>b7 M n K_tot d c))
        have hpow: (m:ℝ)* (2*m:ℝ)^7≤ (2*m:ℝ)^8:=by
          have : (2*m:ℝ)^8=(2*m:ℝ)* (2*m:ℝ)^7:=by ring
          rw [this];exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        calc (m:ℝ)* (((2*m:ℝ)^7)*a8 M n K_tot)
            =((m:ℝ)* (2*m:ℝ)^7)*a8 M n K_tot:=by ring
          _≤ ((2*m:ℝ)^8)*a8 M n K_tot:=mul_le_mul_of_nonneg_right hpow gy
lemma dd {M n m K_deg K_tot:ℕ} (i₀:Fin 4)
    (hM:1≤M) (hn:1≤n) (hm:200≤ m)
    (hK:K_deg+2* ⌈(3:ℝ)/2+2*𝒝 ((max 11 (m/24):ℕ):ℝ)⌉₊* (m/24)≤K_tot):
    W M n (fun a=> (Z m (O (p4 i₀) a)).natDegree≤K_deg∧
        ⌈3* (1+𝒝 m)⌉₊≤a1 (Z m (O (p4 i₀) a)))≤𝒞 20/ (m:ℝ)+ ((2*m:ℝ)^8)*a8 M n K_tot:=by
  set p:=p4 i₀
  set K:=⌈3* (1+𝒝 m)⌉₊
  have g3:1≤ m:=by omega
  have g0: (0:ℝ)< m:=𝒾.mpr g3
  have hQ: (5:ℝ)≤𝒝 m:=by
    have gU:𝒞 5≤ (m:ℝ):=by
      have he:𝒞 1<2.72:=lt_trans 𝓬 (by norm_num)
      have h5:𝒞 5=(𝒞 1)^5:=by rw [←𝒯];norm_num
      have hz: (2.72:ℝ)^5<200:=by norm_num
      have hpow: (𝒞 1)^5< (2.72:ℝ)^5:=pow_lt_pow_left₀ he (𝒺 1).le (by norm_num)
      have i0: (200:ℝ)≤ m:=by exact_mod_cast hm
      linarith
    calc (5:ℝ)=𝒝 (𝒞 5):=(𝔩 5).symm
      _≤𝒝 m:=𝓀 (𝒺 5) gU
  have gA:1≤K:=𝓁.mpr fun h=>by
    have hle:3* (1+𝒝 m)≤ (K:ℝ):=𝔘 _
    rw [h,𝔛] at hle;linarith
  let bs (j:ℕ):Finset ((ZMod p)[X]× (ZMod p)[X]):=
    ((au p K_deg).filter (fun B=>IsSmooth j B∧a1 B=K-1)).product
      ((a9 p j).filter (fun J=>J.coeff 0≠0))
    |>.filter (fun BJ=> (BJ.1*BJ.2).natDegree≤K_deg)
  have gC:∀a∈a5 M n,
      ((Z m (O p a)).natDegree≤K_deg∧K≤a1 (Z m (O p a)))→
      ∃j∈𝒵 1 m,∃BJ∈bs j,
        BJ.1*BJ.2∣O p a∧∀f∈Y p ((j-1)/24),¬ (BJ.1*BJ.2*f∣O p a):=by
    intro a _ ⟨gs,gE⟩
    let A:=O p a
    have g7:A.Monic:=ba p a
    let js:=(𝒵 1 m).filter (fun j=>K≤a1 (Z j A))
    have g2:js.Nonempty:=⟨m,𝒜.mpr ⟨𝓂.mpr ⟨g3,le_rfl⟩,gE⟩⟩
    let j:=js.min' g2
    have g1:j∈js:=Finset.min'_mem js g2
    have fM:j∈𝒵 1 m:=(𝒜.mp g1).1
    have fD:1≤j:=(𝓂.mp fM).1
    have fU:j≤ m:=(𝓂.mp fM).2
    have gQ:K≤a1 (Z j A):=(𝒜.mp g1).2
    have gr:a1 (Z (j-1) A)<K:=by
      by_cases h7:j=1
      · rw [h7,Nat.sub_self]
        have h0:Z 0 A=1:=by
          unfold Z
          have fQ: (UniqueFactorizationMonoid.normalizedFactors A).filter
              (fun I=>I.coeff 0≠0∧I.natDegree≤0)=0:=by
            rw [𝕦]
            intro I hI ⟨_,h8⟩
            have ga:=UniqueFactorizationMonoid.irreducible_of_normalized_factor I hI
            have gS:IsUnit I:=by
              rw [𝔌]
              exact (𝓢 ga.ne_zero).trans (by simp [ě h8])
            exact ga.not_isUnit gS
          rw [fQ,𝕑]
        have :a1 (Z 0 A)=0:=by rw [h0,a1,UniqueFactorizationMonoid.normalizedFactors_one];simp
        omega
      · have gu:j-1∈𝒵 1 m:=𝓂.mpr ⟨by omega,by omega⟩
        by_contra gf
        push Not at gf
        have i7:=Finset.min'_le js (j-1) (𝒜.mpr ⟨gu,gf⟩)
        omega
    set fx:=(UniqueFactorizationMonoid.normalizedFactors (Z (j-1) A)).toFinset
    set fE:=(UniqueFactorizationMonoid.normalizedFactors (Z j A)).toFinset
    set fJ:=fE\fx
    have gH:fx⊆fE:=by
      intro f hf
      rw [𝒹,ax,𝓔] at hf⊢
      exact ⟨hf.1,hf.2.1,by omega⟩
    have hF:fx.card<K:=gr
    have hJ:K≤fE.card:=gQ
    have gn:K-fx.card≤fJ.card:=by
      have ia:fJ.card=fE.card-fx.card:=Finset.card_sdiff_of_subset gH
      omega
    obtain ⟨T,g4,gB⟩:=Finset.exists_subset_card_eq gn
    have gY:T.Nonempty:=𝖍.mp (by omega)
    obtain ⟨J,gb⟩:=gY
    let T':=T.erase J
    let cp:=UniqueFactorizationMonoid.normalizedFactors A
    let B:=Z (j-1) A*∏f∈T',f^ (cp.count f)
    have fY:J∈fJ:=g4 gb
    have fG:J∈fE:=(𝓭.mp fY).1
    have fX:J∉fx:=(𝓭.mp fY).2
    have fy:J∈cp∧J.coeff 0≠0∧J.natDegree≤j:=by
      rw [𝒹,ax,𝓔] at fG
      exact ⟨fG.1,fG.2.1,fG.2.2⟩
    have gz:J.natDegree=j:=by
      by_contra fK
      have hle:J.natDegree≤j-1:=by omega
      apply fX
      rw [𝒹,ax,𝓔]
      exact ⟨fy.1,fy.2.1,hle⟩
    have eS:J∈ (a9 p j).filter (fun J=>J.coeff 0≠0):=by
      rw [𝒜,ag]
      exact ⟨⟨aE fy.1,gz,
        UniqueFactorizationMonoid.irreducible_of_normalized_factor J fy.1⟩,fy.2.1⟩
    have fv:T'⊆fJ:=(ĝ J T).trans g4
    have fw:B.Monic:=
      (ay (j-1) A).mul (monic_prod_of_monic _ _ (fun f hf=>by
        have a0:=(𝓭.mp (fv hf)).1
        rw [𝒹,ax,𝓔] at a0
        exact (aE a0.1).pow _))
    have gh:UniqueFactorizationMonoid.normalizedFactors (∏f∈T',f^ (cp.count f))=
        ∑f∈T',𝒽 (cp.count f) f:=by
      have h1:∏f∈T',f^ (cp.count f)=(∑f∈T',𝒽 (cp.count f) f).prod:=by
        rw [𝔈];exact 𝒰 rfl (fun f _=>by simp)
      rw [h1]
      apply aR
      intro I hI
      rcases 𝔤.mp hI with ⟨f,hf,fS⟩
      rw [𝔊 fS]
      have a0:=(𝓭.mp (fv hf)).1
      rw [𝒹,ax,𝓔] at a0
      exact ⟨aE a0.1,UniqueFactorizationMonoid.irreducible_of_normalized_factor f a0.1⟩
    have fH:UniqueFactorizationMonoid.normalizedFactors B=
        UniqueFactorizationMonoid.normalizedFactors (Z (j-1) A)+
        ∑f∈T',𝒽 (cp.count f) f:=by
      rw [aF (ay (j-1) A)
        (monic_prod_of_monic _ _ (fun f hf=>by
          have a0:=(𝓭.mp (fv hf)).1
          rw [𝒹,ax,𝓔] at a0
          exact (aE a0.1).pow _)),gh]
    have gl:IsSmooth j B:=by
      refine ⟨fw,fun I hI=> ?_⟩
      rw [fH,𝔹] at hI
      rcases hI with g9 | ht
      · rw [ax,𝓔] at g9
        exact ⟨g9.2.1,by omega⟩
      · rcases 𝔤.mp ht with ⟨f,hf,fS⟩
        rw [𝔊 fS]
        have a0:=(𝓭.mp (fv hf)).1
        rw [𝒹,ax,𝓔] at a0
        exact a0.2
    have gL:a1 B=K-1:=by
      unfold a1
      rw [fH,𝕨]
      have hl: (∑f∈T',𝒽 (cp.count f) f).toFinset=T':=by
        ext f
        simp only [𝒹,𝔤,Multiset.mem_replicate]
        constructor
        · rintro ⟨g,hg,_,rfl⟩;exact hg
        · intro hf
          have a0:=(𝓭.mp (fv hf)).1
          rw [𝒹,ax,𝓔] at a0
          exact ⟨f,hf,𝔵.mpr a0.1,rfl⟩
      rw [hl,Finset.card_union_of_disjoint]
      · rw [𝓡 gb,gB]
        have :fx.card=(UniqueFactorizationMonoid.normalizedFactors (Z (j-1) A)).toFinset.card:=rfl
        omega
      · rw [Finset.disjoint_right]
        intro f hf;exact (𝓭.mp (fv hf)).2
    have gg:B*J∣Z j A:=by
      rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
        (fw.mul (ag.mp (𝒜.mp eS).1).1).ne_zero
        (ay j A).ne_zero]
      rw [aF fw (ag.mp (𝒜.mp eS).1).1,
        fH,UniqueFactorizationMonoid.normalizedFactors_irreducible
          (ag.mp (𝒜.mp eS).1).2.2,
        (ag.mp (𝒜.mp eS).1).1.normalize_eq_self,𝓷]
      intro f
      simp only [ē,𝓶,Multiset.count_singleton,ax]
      by_cases fA:f∈fx
      · have gp:f∉T':=fun h=> (𝓭.mp (fv h)).2 fA
        have fL:f≠J:=fun h=>fX (h▸fA)
        have fO:∑g∈T',𝕐 f (𝒽 (cp.count g) g)=0:=𝓧 (fun g hg=>by rw [𝒴,if_neg (fun (h:g=f)=>gp (h▸hg))])
        rw [fO,if_neg fL,add_zero,add_zero]
        rw [𝒹,ax,𝓔] at fA
        rw [𝔋 ⟨fA.2.1,fA.2.2⟩,𝔋 ⟨fA.2.1,by omega⟩]
      · have gF: (Multiset.filter (fun I=>I.coeff 0≠0∧I.natDegree≤j-1)
            (UniqueFactorizationMonoid.normalizedFactors A)).count f=0:=
          𝔏.mpr (fun h9=>fA (𝒹.mpr (by rw [ax];exact h9)))
        rw [gF,zero_add]
        by_cases fI:f∈T'
        · have fL:f≠J:=(𝓗.mp fI).1
          rw [𝒶 f (fun g _ fK=>by rw [𝒴,if_neg fK])
            (fun h=>absurd fI h),𝖄,if_neg fL,add_zero]
          have a0:=(𝓭.mp (fv fI)).1
          rw [𝒹,ax,𝓔] at a0
          rw [𝔋 ⟨a0.2.1,a0.2.2⟩]
        · have fO:∑g∈T',𝕐 f (𝒽 (cp.count g) g)=0:=𝓧 (fun g hg=>by rw [𝒴,if_neg (fun (h:g=f)=>fI (h▸hg))])
          rw [fO,zero_add]
          by_cases gd:f=J
          · subst gd
            rw [if_pos rfl,𝔋 ⟨fy.2.1,fy.2.2⟩]
            exact 𝓁.mpr (𝔵.mpr fy.1)
          · rw [if_neg gd];exact 𝕢 _
    have fW:B*J∣Z m A:=
      gg.trans (cz fU A)
    have fZ: (B*J).natDegree≤K_deg:=
      (𝒷 fW (ay m A).ne_zero).trans gs
    have gy:B.natDegree≤K_deg:=
      (𝒷 (dvd_mul_right B J) (fw.mul (ag.mp (𝒜.mp eS).1).1).ne_zero).trans fZ
    have gk:B*J∣A:=by
      calc B*J∣Z m A:=fW
        _∣A:=⟨ak m A,(b5 m g7).symm⟩
    have gq:∀f∈Y p ((j-1)/24),¬ (B*J*f∣A):=by
      intro f hf h3
      have gm:f.natDegree≤j-1:=(a2.mp hf).2.2.1.trans (𝔲 _ _)
      have h6:f.coeff 0≠0:=(a2.mp hf).2.2.2.2
      have fT:f.Monic:=(a2.mp hf).1
      have hu:Irreducible f:=(a2.mp hf).2.2.2.1
      have hle:=(UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
        ((fw.mul (ag.mp (𝒜.mp eS).1).1).mul fT).ne_zero g7.ne_zero).mp h3
      have fP:=𝓷.mp hle f
      rw [aF (fw.mul (ag.mp (𝒜.mp eS).1).1) fT,
        aF fw (ag.mp (𝒜.mp eS).1).1,
        fH,UniqueFactorizationMonoid.normalizedFactors_irreducible hu,fT.normalize_eq_self] at fP
      simp only [ē,Multiset.count_singleton_self,ax] at fP
      rw [𝔋 ⟨h6,gm⟩] at fP
      omega
    exact ⟨j,fM,(B,J),
      𝒜.mpr ⟨𝒱.mpr ⟨𝒜.mpr ⟨aL.mpr ⟨fw,gy⟩,gl,gL⟩,eS⟩,fZ⟩,
      gk,gq⟩
  let v (j:ℕ):ℕ:=⌈(3:ℝ)/2+2*𝒝 ((max 11 ((j-1)/24):ℕ):ℝ)⌉₊
  have gT:∀j:ℕ,4*∑f∈Y p ((j-1)/24),1/o p f≤ (2*v j+1:ℝ):=by
    intro j
    by_cases hj: (j-1)/24=0
    · have fQ:Y p ((j-1)/24)= ∅ :=by
        rw [hj];ext f;simp only [a2,𝔫,iff_false];omega
      rw [fQ,𝖆,mul_zero];positivity
    · have hsum:=b6 p ((j-1)/24) (𝓁.mpr hj)
      have gv:𝒝 (((j-1)/24:ℕ):ℝ)≤𝒝 (max (11:ℝ) (((j-1)/24:ℕ):ℝ)):=𝓀 (𝒾.mpr (𝓁.mpr hj)) (le_max_right _ _)
      have i2: (3:ℝ)/2+2*𝒝 ((max 11 ((j-1)/24):ℕ):ℝ)≤ (v j:ℝ):=𝔘 _
      have hcast:max (11:ℝ) (((j-1)/24:ℕ):ℝ)=((max 11 ((j-1)/24):ℕ):ℝ):=by
        push_cast;rfl
      rw [hcast] at gv
      linarith
  have hT:W M n (fun a=> (Z m (O p a)).natDegree≤K_deg∧K≤a1 (Z m (O p a)))≤
      ∑j∈𝒵 1 m,∑BJ∈bs j,
        W M n (fun a=>BJ.1*BJ.2∣O p a∧∀f∈Y p ((j-1)/24),¬ (BJ.1*BJ.2*f∣O p a)):=by
    calc _≤W M n (fun a=>∃j∈𝒵 1 m,∃BJ∈bs j,
              BJ.1*BJ.2∣O p a∧∀f∈Y p ((j-1)/24),¬ (BJ.1*BJ.2*f∣O p a)):=
            aZ M n gC
      _≤∑j∈𝒵 1 m,W M n (fun a=>∃BJ∈bs j,
              BJ.1*BJ.2∣O p a∧∀f∈Y p ((j-1)/24),¬ (BJ.1*BJ.2*f∣O p a)):=
            aT M n _ _
      _≤_:=𝒥 (fun j _=>aT M n (bs j) _)
  have hH:∑j∈𝒵 1 m,∑BJ∈bs j,
        W M n (fun a=>BJ.1*BJ.2∣O p a∧∀f∈Y p ((j-1)/24),¬ (BJ.1*BJ.2*f∣O p a))≤
      (∑j∈𝒵 1 m,∑BJ∈bs j,
        (2/o p (BJ.1*BJ.2))*∏f∈Y p ((j-1)/24),(1-1/o p f))+
      (∑j∈𝒵 1 m,∑BJ∈bs j,
        ∑S∈ (Y p ((j-1)/24)).powerset.filter (fun S=>S.card≤2*v j),
          |W M n (fun a=>BJ.1*BJ.2* (∏f∈S,f)∣O p a)-1/o p (BJ.1*BJ.2*∏f∈S,f)|):=by
    rw [←𝓇]
    apply 𝒥;intro j _
    rw [←𝓇]
    apply 𝒥;intro BJ fF
    have gV: (BJ.1*BJ.2).Monic:=by
      have hp:=𝒱.mp (𝒜.mp fF).1
      exact (𝒜.mp hp.1).2.1.1.mul (ag.mp (𝒜.mp hp.2).1).1
    exact cH hM hn gV (Y p ((j-1)/24)) 𝕱 (gT j)
  have hV:∑j∈𝒵 1 m,∑BJ∈bs j,
        (2/o p (BJ.1*BJ.2))*∏f∈Y p ((j-1)/24),(1-1/o p f)≤𝒞 20/ (m:ℝ):=by
    have gw:∀j∈𝒵 1 m,
        ∏f∈Y p ((j-1)/24),(1-1/o p f)≤48/ (j:ℝ):=by
      intro j hj
      have fD:1≤j:=(𝓂.mp hj).1
      have h1:=bV p ((j-1)/24)
      have h2: (j:ℝ)≤24* (((j-1)/24:ℕ)+1:ℝ):=by
        have :j≤24* ((j-1)/24+1):=by omega
        exact_mod_cast this
      have fN: (0:ℝ)<j:=𝒾.mpr fD
      have gP: (0:ℝ)< (((j-1)/24:ℕ)+1:ℝ):=by positivity
      calc _≤2/ (((j-1)/24:ℕ)+1:ℝ):=h1
        _≤48/ (j:ℝ):=by rw [div_le_div_iff₀ gP fN];linarith
    have gx:∀j∈𝒵 1 m,
        ∑B∈ (au p K_deg).filter (fun B=>IsSmooth j B∧a1 B=K-1),1/o p B≤𝒞 (-(3*𝒝 3)* (1+𝒝 m)+3*𝒝 j+11):=by
      intro j hj
      have fD:1≤j:=(𝓂.mp hj).1
      set SB:=(au p K_deg).filter (fun B=>IsSmooth j B∧a1 B=K-1)
      have g5:∑B∈SB,1/o p B≤
          (3:ℝ)^ (-((K-1:ℕ):ℤ))*∑B∈SB,(3:ℝ)^a1 B/o p B:=by
        rw [𝒪]
        apply 𝒥;intro B hB
        have hom:a1 B=K-1:=(𝒜.mp hB).2.2
        rw [hom,zpow_neg,zpow_natCast]
        have i4: ((3:ℝ)^ (K-1))≠0:=by positivity
        field_simp;rfl
      let fB: (ZMod p)[X]→ℕ→ℝ:=fun f k=>if k=0 then 1 else 3/ (o p f)^k
      let U: (ZMod p)[X]→ℝ:=fun f=>1+3/o p f+6/ (o p f)^2
      have h4:=bO (Y p j)
        (fun f hf=> ⟨(a2.mp hf).1,(a2.mp hf).2.2.2.1,(a2.mp hf).2.1⟩)
        SB (fun B hB=> ⟨(𝒜.mp hB).2.1.1,fun f hf=>aY (𝒜.mp hB).2.1 hf⟩)
        fB (fun _ _=>by simp [fB])
        (fun f _ k=>by dsimp only [fB];split_ifs <;> [norm_num;exact div_nonneg (by norm_num) (pow_nonneg (af f) k)])
        U (fun f hf N=>by
          have h2: (2:ℝ)≤o p f:=aH (a2.mp hf).2.1
          have hE:0≤1/o p f:=div_nonneg zero_le_one (af f)
          have ib:1/o p f≤1/2:=by rw [div_le_div_iff₀ (aJ f) (by norm_num)];linarith
          have gG:∑k∈𝒦 (N+1),fB f k=
              1+3*∑k∈𝓏 1 (N+1),(1/o p f)^k:=by
            rw [Finset.sum_range_succ']
            simp only [fB,↓reduceIte,add_comm (1:ℝ)]
            congr 1
            rw [𝒪]
            refine 𝓱 (fun k _=>k+1) ?_ ?_ ?_ ?_
            · intro k hk;rw [𝓙];rw [𝒸] at hk;omega
            · intro a _ b _ h;omega
            · intro b hb;rw [𝓙] at hb;exact ⟨b-1,𝒸.mpr (by omega),by omega⟩
            · intro k _;simp [div_eq_mul_inv]
          rw [gG]
          have hX:∑k∈𝓏 1 (N+1),(1/o p f)^k≤
              1/o p f+2* (1/o p f)^2:=by
            have h1:∑k∈𝓏 1 (N+1),(1/o p f)^k=
                (∑k∈𝒦 (N+1),(1/o p f)^k)-1:=by
              rw [Finset.sum_range_eq_add_Ico _ (Ę N)];simp
            rw [h1,geom_sum_eq (by linarith)]
            have hh:0<1-1/o p f:=by linarith
            have fC: ((1/o p f)^ (N+1)-1)/ (1/o p f-1)-1=
                ((1/o p f)- (1/o p f)^ (N+1))/ (1-1/o p f):=by
              set x:=1/o p f
              have i8:x-1≠0:=by linarith
              have i9:1-x≠0:=by linarith
              field_simp;ring
            rw [fC,div_le_iff₀ hh]
            have hS:0≤ (1/o p f)^ (N+1):=pow_nonneg hE _
            nlinarith
          have hC: (1/o p f)^2=1/ (o p f)^2:=by simp
          dsimp only [U]
          have i1:3* (1/o p f+2* (1/o p f)^2)=3/o p f+6/ (o p f)^2:=by rw [hC];ring
          linarith)
      have gI:∑B∈SB,(3:ℝ)^a1 B/o p B=
          ∑B∈SB,∏f∈Y p j,fB f ((UniqueFactorizationMonoid.normalizedFactors B).count f):=by
        apply 𝒠 rfl;intro B hB
        have g8:IsSmooth j B:=(𝒜.mp hB).2.1
        have fR: (3:ℝ)^a1 B=
            ∏f∈Y p j,if (UniqueFactorizationMonoid.normalizedFactors B).count f=0 then (1:ℝ) else 3:=by
          rw [𝕪,𝔟,one_mul,𝓑]
          congr 1
          unfold a1
          congr 1
          ext f
          simp only [𝒜,𝒹]
          constructor
          · intro hf;exact ⟨aY g8 hf,𝔵.mpr hf⟩
          · rintro ⟨_,fK⟩;exact 𝔵.mp fK
        have gZ:o p B=
            ∏f∈Y p j,(o p f)^ ((UniqueFactorizationMonoid.normalizedFactors B).count f):=by
          rw [o,bL g8,←𝕗]
          exact 𝒰 rfl (fun f _=>by rw [o,←pow_mul,mul_comm])
        rw [fR,gZ,←𝔎]
        apply 𝒰 rfl;intro f _
        dsimp only [fB]
        split_ifs with h0
        · simp [h0]
        · rfl
      have gO:∏f∈Y p j,U f≤𝒞 (3* (1+𝒝 j)+6):=by
        calc ∏f∈Y p j,U f
            ≤∏f∈Y p j,𝒞 (3/o p f+6/ (o p f)^2):=𝓃 (fun f _=>by
                dsimp only [U]
                have h1:0≤3/o p f:=div_nonneg (by norm_num) (af f)
                have h2:0≤6/ (o p f)^2:=div_nonneg (by norm_num) (sq_nonneg _)
                linarith)
                (fun f _=>by dsimp only [U];linarith [𝔐 (3/o p f+6/ (o p f)^2)])
          _=𝒞 (3*∑f∈Y p j,1/o p f+6*∑f∈Y p j,1/ (o p f)^2):=by
              rw [←𝕬,𝒪,𝒪,←𝓇]
              congr 1;apply 𝒠 rfl;intro f _;ring
          _≤𝒞 (3* (1+𝒝 j)+6):=by
              apply 𝓋.mpr
              linarith [b6 p j fD,bS p j]
      have gJ: (3:ℝ)^ (-((K-1:ℕ):ℤ))≤𝒞 (-(3*𝒝 3)* (1+𝒝 m)+2):=by
        have i5:3* (1+𝒝 m)-1≤ ((K-1:ℕ):ℝ):=by
          have h1:3* (1+𝒝 m)≤ (K:ℝ):=𝔘 _
          rw [𝕘 gA,ę];linarith
        have fC: (3:ℝ)^ (-((K-1:ℕ):ℤ))=𝒞 (-((K-1:ℕ):ℝ)*𝒝 3):=by
          rw [zpow_neg,zpow_natCast,neg_mul,Ł,𝒯,𝓉 (by norm_num)]
        rw [fC]
        apply 𝓋.mpr
        have hZ:𝒝 3≤2:=by
          have : (3:ℝ)≤𝒞 2:=by
            have h1:=𝔐 (2:ℝ);linarith
          calc 𝒝 3≤𝒝 (𝒞 2):=𝓀 (by norm_num) this
            _=2:=𝔩 2
        have hN:0<𝒝 3:=𝔝 (by norm_num)
        nlinarith
      calc ∑B∈SB,1/o p B
          ≤ (3:ℝ)^ (-((K-1:ℕ):ℤ))*𝒞 (3* (1+𝒝 j)+6):=by
            rw [gI] at g5
            exact g5.trans (mul_le_mul_of_nonneg_left (h4.trans gO) (by positivity))
        _≤𝒞 (-(3*𝒝 3)* (1+𝒝 m)+2)*𝒞 (3* (1+𝒝 j)+6):=
            mul_le_mul_of_nonneg_right gJ (𝒺 _).le
        _=𝒞 (-(3*𝒝 3)* (1+𝒝 m)+3*𝒝 j+11):=by
            rw [←𝓒];congr 1;ring
    have hO: (1.09:ℝ)<𝒝 3:=by
      have he:𝒞 1<2.72:=lt_trans 𝓬 (by norm_num)
      have ho:𝒞 12< (3:ℝ)^11:=by
        have hpow:𝒞 12=(𝒞 1)^12:=by rw [←𝒯];norm_num
        have hz: (𝒞 1)^12< (2.72:ℝ)^12:=pow_lt_pow_left₀ he (𝒺 1).le (by norm_num)
        have fR: (2.72:ℝ)^12< (3:ℝ)^11:=by norm_num
        linarith
      have g6:=Real.log_lt_log (𝒺 12) ho
      rw [𝔩,Ŀ] at g6
      push_cast at g6;linarith
    calc ∑j∈𝒵 1 m,∑BJ∈bs j,
            (2/o p (BJ.1*BJ.2))*∏f∈Y p ((j-1)/24),(1-1/o p f)
        ≤∑j∈𝒵 1 m,(96/ (j:ℝ))*
            ((∑B∈ (au p K_deg).filter (fun B=>IsSmooth j B∧a1 B=K-1),1/o p B)*
             (∑J∈a9 p j,1/o p J)):=by
          apply 𝒥;intro j hj
          have gj:bs j⊆
              ((au p K_deg).filter (fun B=>IsSmooth j B∧a1 B=K-1)).product (a9 p j):=by
            intro BJ fF
            have hp:=𝒱.mp (𝒜.mp fF).1
            exact 𝒱.mpr ⟨hp.1,(𝒜.mp hp.2).1⟩
          have h1:∑BJ∈bs j,(2/o p (BJ.1*BJ.2))*∏f∈Y p ((j-1)/24),(1-1/o p f)≤
              (96/ (j:ℝ))*∑BJ∈bs j,(1/o p BJ.1)* (1/o p BJ.2):=by
            rw [𝒪]
            apply 𝒥;intro BJ fF
            have hp:=𝒱.mp (𝒜.mp fF).1
            have gW:BJ.1≠0:=(𝒜.mp hp.1).2.1.1.ne_zero
            have gX:BJ.2≠0:=(ag.mp (𝒜.mp hp.2).1).1.ne_zero
            rw [bh gW gX]
            have hR:=gw j hj
            have fC: (2/ (o p BJ.1*o p BJ.2))*∏f∈Y p ((j-1)/24),(1-1/o p f)=
                (2*∏f∈Y p ((j-1)/24),(1-1/o p f))* ((1/o p BJ.1)* (1/o p BJ.2)):=by ring
            rw [fC]
            have i3:2* (48/ (j:ℝ))=96/ (j:ℝ):=by ring
            exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (div_nonneg zero_le_one (af _)) (div_nonneg zero_le_one (af _)))
          have h2:∑BJ∈bs j,(1/o p BJ.1)* (1/o p BJ.2)≤
              (∑B∈ (au p K_deg).filter (fun B=>IsSmooth j B∧a1 B=K-1),1/o p B)*
              (∑J∈a9 p j,1/o p J):=by
            rw [Finset.sum_mul_sum,←𝔄]
            exact 𝒭 gj
              (fun BJ _ _=>mul_nonneg (div_nonneg zero_le_one (af _)) (div_nonneg zero_le_one (af _)))
          exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _≤∑j∈𝒵 1 m,(96/ ((j:ℝ)^2))*𝒞 (-(3*𝒝 3)* (1+𝒝 m)+3*𝒝 j+11):=by
          apply 𝒥;intro j hj
          have gM:=bU p j (𝓂.mp hj).1
          have gK:=gx j hj
          have hU:0≤∑B∈ (au p K_deg).filter (fun B=>IsSmooth j B∧a1 B=K-1),1/o p B:=𝒿 (fun B _=>div_nonneg zero_le_one (af B))
          have gN:0≤∑J∈a9 p j,1/o p J:=𝒿 (fun J _=>div_nonneg zero_le_one (af J))
          have hmul: (∑B∈ (au p K_deg).filter (fun B=>IsSmooth j B∧a1 B=K-1),1/o p B)*
              (∑J∈a9 p j,1/o p J)≤𝒞 (-(3*𝒝 3)* (1+𝒝 m)+3*𝒝 j+11)* (1/ (j:ℝ)):=
            mul_le_mul gK gM gN (𝒺 _).le
          have fC: (96/ (j:ℝ))* (𝒞 (-(3*𝒝 3)* (1+𝒝 m)+3*𝒝 j+11)* (1/ (j:ℝ)))=
              (96/ ((j:ℝ)^2))*𝒞 (-(3*𝒝 3)* (1+𝒝 m)+3*𝒝 j+11):=by ring
          linarith [mul_le_mul_of_nonneg_left hmul (show 0≤96/ (j:ℝ) by positivity)]
      _≤∑j∈𝒵 1 m,(96* (m:ℝ))*𝒞 (-(3*𝒝 3)* (1+𝒝 m)+11):=by
          apply 𝒥;intro j hj
          have fD:1≤j:=(𝓂.mp hj).1
          have fU:j≤ m:=(𝓂.mp hj).2
          have fN: (0:ℝ)<j:=𝒾.mpr fD
          have gD:𝒞 (-(3*𝒝 3)* (1+𝒝 m)+3*𝒝 j+11)=
              ((j:ℝ)^3)*𝒞 (-(3*𝒝 3)* (1+𝒝 m)+11):=by
            have h1:𝒞 (3*𝒝 j)=(j:ℝ)^3:=by
              rw [show (3:ℝ)*𝒝 j=((3:ℕ):ℝ)*𝒝 j by norm_num,𝒯,𝓉 fN]
            rw [←h1,←𝓒];congr 1;ring
          rw [gD]
          have gR: (96/ (j:ℝ)^2)* ((j:ℝ)^3*𝒞 (-(3*𝒝 3)* (1+𝒝 m)+11))=
              (96* (j:ℝ))*𝒞 (-(3*𝒝 3)* (1+𝒝 m)+11):=by field_simp
          rw [gR]
          have hY: (j:ℝ)≤ m:=by exact_mod_cast fU
          exact mul_le_mul_of_nonneg_right (by linarith) (𝒺 _).le
      _=(96* (m:ℝ)^2)*𝒞 (-(3*𝒝 3)* (1+𝒝 m)+11):=by
          rw [𝒼,Ě,𝖃,nsmul_eq_mul];ring
      _≤𝒞 20/ (m:ℝ):=by
          rw [le_div_iff₀ g0]
          have hA: (m:ℝ)^3=𝒞 (3*𝒝 m):=by
            rw [show (3:ℝ)*𝒝 m=((3:ℕ):ℝ)*𝒝 m by norm_num,𝒯,𝓉 g0]
          have hr: (96:ℝ)≤𝒞 5:=by
            have h2:=𝔐 (1:ℝ)
            have h5:𝒞 5=(𝒞 1)^5:=by rw [←𝒯];norm_num
            have hv: (2.71:ℝ)<𝒞 1:=lt_trans (by norm_num) 𝕛
            have hpow: (2.71:ℝ)^5< (𝒞 1)^5:=pow_lt_pow_left₀ hv (by norm_num) (by norm_num)
            have fR: (96:ℝ)< (2.71:ℝ)^5:=by norm_num
            linarith
          calc 96* (m:ℝ)^2*𝒞 (-(3*𝒝 3)* (1+𝒝 m)+11)* (m:ℝ)
              =96* ((m:ℝ)^3*𝒞 (-(3*𝒝 3)* (1+𝒝 m)+11)):=by ring
            _≤𝒞 5* (𝒞 (3*𝒝 m)*𝒞 (-(3*𝒝 3)* (1+𝒝 m)+11)):=by
                rw [←hA];exact mul_le_mul_of_nonneg_right hr (by positivity)
            _=𝒞 (5+3*𝒝 m-3*𝒝 3* (1+𝒝 m)+11):=by
                rw [←𝓒,←𝓒];congr 1;ring
            _≤𝒞 20:=𝓋.mpr (by nlinarith)
  have i6:=f3 (M:=M) (n:=n) (m:=m) (K_deg:=K_deg) (K_tot:=K_tot) i₀ hm hK
  linarith
lemma dI (x:ℝ) {N:ℕ} (hN:2≤N):
    (1-x)* (∑k∈𝓏 2 (N+1),((k+1:ℕ):ℝ)*x^k)+ ((N+1:ℕ):ℝ)*x^ (N+1)=
      3*x^2+∑k∈𝓏 3 (N+1),x^k:=by
  induction N,hN using Nat.le_induction with
  | base=>
    have h2:𝓏 2 3={2}:=by ext k;simp
    have h3:𝓏 3 3= ∅ :=by simp
    rw [h2,h3];simp only [Finset.sum_singleton,𝖆,add_zero];ring
  | succ k hk ih=>
    have a0:𝓏 2 (k+1+1)=insert (k+1) (𝓏 2 (k+1)):=by
      ext j;simp only [𝓙,𝓎];omega
    have bs:𝓏 3 (k+1+1)=insert (k+1) (𝓏 3 (k+1)):=by
      ext j;simp only [𝓙,𝓎];omega
    rw [a0,𝔁 (by simp),bs,𝔁 (by simp)]
    have hpow:x^ (k+1+1)=x*x^ (k+1):=by rw [pow_succ']
    rw [hpow];push_cast at ih⊢;linarith
lemma dN {x:ℝ} (a0:0≤x) (fD:x≤1/2) (N:ℕ):
    ∑k∈𝓏 2 (N+1),((k+1:ℕ):ℝ)*x^k≤8*x^2:=by
  by_cases hN:N<2
  · have cp:𝓏 2 (N+1)= ∅ :=by ext k;simp;omega
    rw [cp,𝖆];positivity
  · have fw:2≤N:=not_lt.mp hN
    have fB:=dI x fw
    have fx:∑k∈𝓏 3 (N+1),x^k≤x^2:=by
      have fv:∑k∈𝓏 3 (N+1),x^k=
          x^3*∑j∈𝒦 (N-2),x^j:=by
        rw [𝒪]
        refine 𝓱 (fun k _=>k-3) ?_ ?_ ?_ ?_
        · intro k hk;rw [𝓙] at hk;exact 𝒸.mpr (by omega)
        · intro a ha b hb h;rw [𝓙] at ha hb;omega
        · intro j hj;rw [𝒸] at hj;exact ⟨j+3,𝓙.mpr (by omega),by omega⟩
        · intro k hk;rw [𝓙] at hk;rw [←pow_add,show 3+ (k-3)=k by omega]
      rw [fv]
      have bs:∑j∈𝒦 (N-2),x^j≤2:=by
        rw [geom_sum_eq (by linarith)]
        have eS: (x^ (N-2)-1)/ (x-1)=(1-x^ (N-2))/ (1-x):=by
          rw [←neg_div_neg_eq];congr 1<;>ring
        rw [eS,div_le_iff₀ (by linarith)]
        have fy:0≤x^ (N-2):=pow_nonneg a0 _
        nlinarith
      calc x^3*∑j∈𝒦 (N-2),x^j
          ≤x^3*2:=mul_le_mul_of_nonneg_left bs (pow_nonneg a0 3)
        _=(2*x)*x^2:=by ring
        _≤1*x^2:=mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg x)
        _=x^2:=one_mul _
    have fC: (1/2:ℝ)≤1-x:=by linarith
    have fA:0≤ ((N+1:ℕ):ℝ)*x^ (N+1):=by positivity
    nlinarith
lemma dM {M n m K_deg K_tot:ℕ} (i₀:Fin 4)
    (hM:1≤M) (hn:1≤n) (hm:200≤ m)
    (hK:K_deg+2* ⌈(3:ℝ)/2+2*𝒝 ((max 11 (m/24):ℕ):ℝ)⌉₊* (m/24)≤K_tot):
    W M n (fun a=>
        (Z m (O (p4 i₀) a)).natDegree≤K_deg∧
        a1 (Z m (O (p4 i₀) a))< ⌈3* (1+𝒝 m)⌉₊∧
        (m:ℝ)^ ((201/200:ℝ)*𝒝 2)< (ai (Z m (O (p4 i₀) a)):ℝ))≤𝒞 15* (m:ℝ)^ (-(1/160400:ℝ))+ ((2*m:ℝ)^7)*a8 M n K_tot:=by
  set p:=p4 i₀
  set K:=⌈3* (1+𝒝 m)⌉₊
  have fx:1≤ m:=by omega
  have cp: (0:ℝ)< m:=𝒾.mpr fx
  have gC: (5:ℝ)≤𝒝 m:=by
    have gh:𝒞 5≤ (m:ℝ):=by
      have he:𝒞 1<2.72:=lt_trans 𝓬 (by norm_num)
      have h5:𝒞 5=(𝒞 1)^5:=by rw [←𝒯];norm_num
      have gY: (2.72:ℝ)^5<200:=by norm_num
      have hpow: (𝒞 1)^5< (2.72:ℝ)^5:=pow_lt_pow_left₀ he (𝒺 1).le (by norm_num)
      have gd: (200:ℝ)≤ m:=by exact_mod_cast hm
      linarith
    calc (5:ℝ)=𝒝 (𝒞 5):=(𝔩 5).symm
      _≤𝒝 m:=𝓀 (𝒺 5) gh
  let SB:=(au p K_deg).filter (fun B=>
    IsSmooth m B∧a1 B<K∧ (m:ℝ)^ ((201/200:ℝ)*𝒝 2)< (ai B:ℝ))
  let v:ℕ:=⌈(3:ℝ)/2+2*𝒝 ((max 11 (m/24):ℕ):ℝ)⌉₊
  have gg:4*∑f∈Y p (m/24),1/o p f≤ (2*v+1:ℝ):=by
    have fP:1≤ m/24:=by omega
    have hsum:=b6 p (m/24) fP
    have g1:𝒝 ((m/24:ℕ):ℝ)≤𝒝 (max (11:ℝ) ((m/24:ℕ):ℝ)):=𝓀 (𝒾.mpr fP) (le_max_right _ _)
    have gR: (3:ℝ)/2+2*𝒝 ((max 11 (m/24):ℕ):ℝ)≤ (v:ℝ):=𝔘 _
    have hcast:max (11:ℝ) ((m/24:ℕ):ℝ)=((max 11 (m/24):ℕ):ℝ):=by push_cast;rfl
    rw [hcast] at g1
    linarith
  have g5:∀a∈a5 M n,
      ((Z m (O p a)).natDegree≤K_deg∧a1 (Z m (O p a))<K∧
        (m:ℝ)^ ((201/200:ℝ)*𝒝 2)< (ai (Z m (O p a)):ℝ))→
      ∃B∈SB,B∣O p a∧∀f∈Y p (m/24),¬ (B*f∣O p a):=by
    intro a _ ⟨gk,hom,fC⟩
    let A:=O p a
    have fR:=ba p a
    refine ⟨Z m A,𝒜.mpr ⟨aL.mpr ⟨ay m A,gk⟩,
      c3 m A,hom,fC⟩, ?_, ?_⟩
    · exact ⟨ak m A,(b5 m fR).symm⟩
    · intro f hf fO
      rw [←b5 m fR,mul_dvd_mul_iff_left (ay m A).ne_zero] at fO
      have gp:f∈Y p m:=by
        rcases a2.mp hf with ⟨h1,h2,h3,h4,h5⟩
        exact a2.mpr ⟨h1,h2,h3.trans (𝔲 m 24),h4,h5⟩
      exact (bR (bg m A)).mp (c7 m A) f gp fO
  have gI:W M n (fun a=>
        (Z m (O p a)).natDegree≤K_deg∧a1 (Z m (O p a))<K∧
        (m:ℝ)^ ((201/200:ℝ)*𝒝 2)< (ai (Z m (O p a)):ℝ))≤
      (∑B∈SB,(2/o p B)*∏f∈Y p (m/24),(1-1/o p f))+
      (∑B∈SB,∑S∈ (Y p (m/24)).powerset.filter (fun S=>S.card≤2*v),
          |W M n (fun a=>B* (∏f∈S,f)∣O p a)-1/o p (B*∏f∈S,f)|):=by
    rw [←𝓇]
    calc _≤∑B∈SB,W M n (fun a=>B∣O p a∧∀f∈Y p (m/24),¬ (B*f∣O p a)):=
            (aZ M n g5).trans (aT M n SB _)
      _≤_:=𝒥 (fun B hB=>
            cH hM hn (𝒜.mp hB).2.1.1 (Y p (m/24)) 𝕱 gg)
  have gM:∑B∈SB,(2/o p B)*∏f∈Y p (m/24),(1-1/o p f)≤𝒞 15* (m:ℝ)^ (-(1/160400:ℝ)):=by
    set t:ℝ:=401/400
    set s:ℝ:=𝒝 t
    set α:ℝ:=s/𝒝 2
    have fG:0<𝒝 2:=𝔝 (by norm_num)
    have g8:0<s:=𝔝 (by norm_num)
    have gP: (1/401:ℝ)≤ s:=by
      have h1:=𝓚 (show (0:ℝ)<400/401 by norm_num)
      have gV:-𝒝 (400/401:ℝ)=𝒝 (401/400:ℝ):=by rw [←Đ,inv_div]
      linarith
    have g3:0<α:=div_pos g8 fG
    have g2:α≤1:=by
      rw [div_le_one fG]
      exact 𝓀 (by norm_num) (by norm_num)
    have gE:∏f∈Y p (m/24),(1-1/o p f)≤48/ (m:ℝ):=by
      have h1:=bV p (m/24)
      have h2: (m:ℝ)≤24* ((m/24:ℕ)+1:ℝ):=by
        have :m≤24* (m/24+1):=by omega
        exact_mod_cast this
      calc _≤2/ ((m/24:ℕ)+1:ℝ):=h1
        _≤48/ (m:ℝ):=by rw [div_le_div_iff₀ (by positivity) cp];linarith
    have fI:∑B∈SB,1/o p B≤
        (m:ℝ)^ (-((201/200:ℝ)*s))*∑B∈SB,((ai B:ℝ)^α)/o p B:=by
      rw [𝒪]
      apply 𝒥;intro B hB
      have fC:=(𝒜.mp hB).2.2.2
      have hpow: (m:ℝ)^ ((201/200:ℝ)*s)≤ (ai B:ℝ)^α:=by
        have h1: (m:ℝ)^ ((201/200:ℝ)*s)=((m:ℝ)^ ((201/200:ℝ)*𝒝 2))^α:=by
          rw [←𝓻 cp.le];congr 1;simp only [α];field_simp
        rw [h1]
        exact 𝓹 (𝒩 cp.le _) fC.le g3.le
      have fB:1≤ (m:ℝ)^ (-((201/200:ℝ)*s))* (ai B:ℝ)^α:=by
        rw [𝔃 cp.le,←div_eq_inv_mul,one_le_div (𝓌 cp _)]
        exact hpow
      have hmul:=mul_le_mul_of_nonneg_right fB (div_nonneg zero_le_one (af B))
      have fw: (m:ℝ)^ (-((201/200:ℝ)*s))* (ai B:ℝ)^α* (1/o p B)=
          (m:ℝ)^ (-((201/200:ℝ)*s))* ((ai B:ℝ)^α/o p B):=by ring
      linarith
    let bs: (ZMod p)[X]→ℕ→ℝ:=fun f k=> ((k+1:ℕ):ℝ)^α/ (o p f)^k
    let U: (ZMod p)[X]→ℝ:=fun f=>1+t/o p f+8/ (o p f)^2
    have gm:=bO (Y p m)
      (fun f hf=> ⟨(a2.mp hf).1,(a2.mp hf).2.2.2.1,(a2.mp hf).2.1⟩)
      SB (fun B hB=> ⟨(𝒜.mp hB).2.1.1,fun f hf=>aY (𝒜.mp hB).2.1 hf⟩)
      bs (fun _ _=>by simp [bs])
      (fun f _ k=>div_nonneg (𝒩 (by positivity) α) (pow_nonneg (af f) k))
      U (fun f hf N=>by
        have h2: (2:ℝ)≤o p f:=aH (a2.mp hf).2.1
        have fF:0≤1/o p f:=div_nonneg zero_le_one (af f)
        have gy:1/o p f≤1/2:=by rw [div_le_div_iff₀ (aJ f) (by norm_num)];linarith
        have fy: ((2:ℕ):ℝ)^α=t:=by
          rw [𝕝,𝔉 (by norm_num)]
          have :𝒝 2*α=s:=by simp only [α];field_simp
          rw [this,𝓉 (by norm_num)]
        by_cases fT:N=0
        · subst fT
          simp only [Ĕ,bs,U,zero_add,ę,Real.one_rpow,pow_zero,div_one]
          have h1:0≤t/o p f:=div_nonneg (by positivity) (af f)
          have gW:0≤8/ (o p f)^2:=div_nonneg (by norm_num) (sq_nonneg _)
          linarith
        · have gX:1≤N:=𝓁.mpr fT
          have gx:∑k∈𝒦 (N+1),bs f k=
              bs f 0+bs f 1+∑k∈𝓏 2 (N+1),bs f k:=by
            rw [←𝖑 (bs f) (by omega :2≤N+1)]
            rw [𝕭,Ĕ]
          rw [gx]
          have gZ:bs f 0=1:=by simp [bs]
          have h0:bs f 1=t/o p f:=by
            dsimp only [bs];rw [pow_one];norm_num;rw [show (2:ℝ)^α=t by exact_mod_cast fy]
          have gF:∑k∈𝓏 2 (N+1),bs f k≤8/ (o p f)^2:=by
            calc ∑k∈𝓏 2 (N+1),bs f k
                ≤∑k∈𝓏 2 (N+1),((k+1:ℕ):ℝ)* (1/o p f)^k:=by
                  apply 𝒥;intro k _
                  dsimp only [bs]
                  rw [one_div_pow,div_eq_mul_inv,div_eq_mul_inv,one_mul]
                  apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (pow_nonneg (af f) k))
                  have fB: (1:ℝ)≤ ((k+1:ℕ):ℝ):=by exact_mod_cast Ę k
                  calc ((k+1:ℕ):ℝ)^α≤ ((k+1:ℕ):ℝ)^ (1:ℝ):=𝒻 fB g2
                    _=((k+1:ℕ):ℝ):=𝔂 _
              _≤8* (1/o p f)^2:=dN fF gy N
              _=8/ (o p f)^2:=by ring
          dsimp only [U]
          linarith)
    have g9:∑B∈SB,((ai B:ℝ)^α)/o p B=
        ∑B∈SB,∏f∈Y p m,bs f ((UniqueFactorizationMonoid.normalizedFactors B).count f):=by
      apply 𝒠 rfl;intro B hB
      have fS:IsSmooth m B:=(𝒜.mp hB).2.1
      have fW: (ai B:ℝ)=∏f∈Y p m,(((UniqueFactorizationMonoid.normalizedFactors B).count f+1:ℕ):ℝ):=by
        unfold ai
        rw [𝕧]
        apply Finset.prod_subset
        · intro f hf;exact aY fS (𝒹.mp hf)
        · intro f _ hf
          simp [𝔏.mpr (mt 𝒹.mpr hf)]
      have fQ: (ai B:ℝ)^α=
          ∏f∈Y p m,(((UniqueFactorizationMonoid.normalizedFactors B).count f+1:ℕ):ℝ)^α:=by
        rw [fW,Real.finsetProd_rpow _ _ (fun f _=>by positivity)]
      have gl:o p B=
          ∏f∈Y p m,(o p f)^ ((UniqueFactorizationMonoid.normalizedFactors B).count f):=by
        rw [o,bL fS,←𝕗]
        exact 𝒰 rfl (fun f _=>by rw [o,←pow_mul,mul_comm])
      rw [fQ,gl,←𝔎]
    have gb:∏f∈Y p m,U f≤𝒞 (t+8)* (m:ℝ)^t:=by
      calc ∏f∈Y p m,U f
          ≤∏f∈Y p m,𝒞 (t/o p f+8/ (o p f)^2):=𝓃 (fun f _=>by
              dsimp only [U]
              have h1:0≤t/o p f:=div_nonneg (by positivity) (af f)
              have h2:0≤8/ (o p f)^2:=div_nonneg (by norm_num) (sq_nonneg _)
              linarith)
              (fun f _=>by dsimp only [U];linarith [𝔐 (t/o p f+8/ (o p f)^2)])
        _=𝒞 (t*∑f∈Y p m,1/o p f+8*∑f∈Y p m,1/ (o p f)^2):=by
            rw [←𝕬,𝒪,𝒪,←𝓇]
            congr 1;apply 𝒠 rfl;intro f _;ring
        _≤𝒞 (t* (1+𝒝 m)+8):=by
            apply 𝓋.mpr
            have h1:=b6 p m fx
            have h2:=bS p m
            have gQ: (0:ℝ)<t:=by positivity
            nlinarith
        _=𝒞 (t+8)* (m:ℝ)^t:=by
            rw [𝔉 cp,←𝓒];congr 1;ring
    have gs: (96:ℝ)≤𝒞 5:=by
      have h5:𝒞 5=(𝒞 1)^5:=by rw [←𝒯];norm_num
      have gv: (2.71:ℝ)<𝒞 1:=lt_trans (by norm_num) 𝕛
      have hpow: (2.71:ℝ)^5< (𝒞 1)^5:=pow_lt_pow_left₀ gv (by norm_num) (by norm_num)
      have fQ: (96:ℝ)< (2.71:ℝ)^5:=by norm_num
      linarith
    calc ∑B∈SB,(2/o p B)*∏f∈Y p (m/24),(1-1/o p f)
        ≤ (96/ (m:ℝ))*∑B∈SB,1/o p B:=by
          rw [𝒪]
          apply 𝒥;intro B _
          have fw: (2/o p B)*∏f∈Y p (m/24),(1-1/o p f)=
              (2*∏f∈Y p (m/24),(1-1/o p f))* (1/o p B):=by ring
          rw [fw]
          have gT:2* (48/ (m:ℝ))=96/ (m:ℝ):=by ring
          exact mul_le_mul_of_nonneg_right (by linarith) (div_nonneg zero_le_one (af B))
      _≤ (96/ (m:ℝ))* ((m:ℝ)^ (-((201/200:ℝ)*s))* (𝒞 (t+8)* (m:ℝ)^t)):=by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [g9] at fI
          exact fI.trans (mul_le_mul_of_nonneg_left (gm.trans gb) (𝒩 cp.le _))
      _=(96*𝒞 (t+8))* (m:ℝ)^ (t-1- (201/200:ℝ)*s):=by
          have fE: (m:ℝ)^ (-1:ℝ)=1/ (m:ℝ):=by rw [𝖅,one_div]
          have gf: (m:ℝ)^ (t-1- (201/200:ℝ)*s)=
              (1/ (m:ℝ))* (m:ℝ)^ (-((201/200:ℝ)*s))* (m:ℝ)^t:=by
            rw [←fE,←𝓓 cp,←𝓓 cp];congr 1;ring
          rw [gf];ring
      _≤𝒞 15* (m:ℝ)^ (-(1/160400:ℝ)):=by
          have hconst:96*𝒞 (t+8)≤𝒞 15:=by
            calc 96*𝒞 (t+8)≤𝒞 5*𝒞 (t+8):=
                  mul_le_mul_of_nonneg_right gs (𝒺 _).le
              _=𝒞 (5+t+8):=by rw [←𝓒];congr 1;ring
              _≤𝒞 15:=𝓋.mpr (by norm_num [t])
          have gn:t-1- (201/200:ℝ)*s≤-(1/160400:ℝ):=by
            norm_num [t];linarith
          have fE: (1:ℝ)≤ m:=by exact_mod_cast fx
          exact mul_le_mul hconst (𝒻 fE gn)
            (𝒩 cp.le _) (𝒺 _).le
  have gU:∑B∈SB,∑S∈ (Y p (m/24)).powerset.filter (fun S=>S.card≤2*v),
        |W M n (fun a=>B* (∏f∈S,f)∣O p a)-1/o p (B*∏f∈S,f)| ≤
      ((2*m:ℝ)^7)*a8 M n K_tot:=by
    let P:=SB.product ((Y p (m/24)).powerset.filter (fun S=>S.card≤2*v))
    let a0: (ZMod p)[X]×Finset (ZMod p)[X]→ (ZMod p)[X]:=fun x=>x.1*∏f∈x.2,f
    rw [←𝔄]
    have g7:∑x∈P, |W M n (fun a=>a0 x∣O p a)-1/o p (a0 x)| =
        ∑D∈P.image a0,((P.filter (fun x=>a0 x=D)).card:ℝ)*
          |W M n (fun a=>D∣O p a)-1/o p D| :=by
      rw [←𝔺 (g:=a0) (fun x hx=>𝔱 a0 hx)]
      apply 𝒠 rfl;intro D _
      calc ∑x∈P.filter (fun x=>a0 x=D), |W M n (fun a=>a0 x∣O p a)-1/o p (a0 x)|
          =∑_x∈P.filter (fun x=>a0 x=D), |W M n (fun a=>D∣O p a)-1/o p D| :=𝒠 rfl (fun x hx=>by rw [(𝒜.mp hx).2])
        _=_:=by rw [𝒼,nsmul_eq_mul]
    change ∑x∈P, |W M n (fun a=>a0 x∣O p a)-1/o p (a0 x)| ≤_
    rw [g7]
    have fU:∀D∈P.image a0,((P.filter (fun x=>a0 x=D)).card:ℝ)≤ (2*m:ℝ)^7:=by
      intro D hD
      rcases 𝒳.mp hD with ⟨x0,fF,rfl⟩
      have fD:=𝒱.mp fF
      have fJ:x0.1.Monic:=(𝒜.mp fD.1).2.1.1
      have gJ:a1 x0.1<K:=(𝒜.mp fD.1).2.2.1
      have fM:=𝒜.mp fD.2
      have fH:∀f∈x0.2,f.Monic∧Irreducible f:=fun f hf=>
        ⟨(a2.mp (𝒧.mp fM.1 hf)).1,
         (a2.mp (𝒧.mp fM.1 hf)).2.2.2.1⟩
      have fK: (∏f∈x0.2,f).Monic:=monic_prod_of_monic _ _ (fun f hf=> (fH f hf).1)
      have gu: (a0 x0).Monic:=fJ.mul fK
      have g0: (P.filter (fun x=>a0 x=a0 x0)).card≤2^a1 (a0 x0):=by
        apply cw (a0 x0) gu
        intro x hx
        rcases 𝒜.mp hx with ⟨gz,gr⟩
        have eS:=𝒱.mp gz
        exact ⟨(𝒜.mp eS.1).2.1.1,
          fun f hf=> ⟨(a2.mp (𝒧.mp (𝒜.mp eS.2).1 hf)).1,
                       (a2.mp (𝒧.mp (𝒜.mp eS.2).1 hf)).2.2.2.1⟩,
          gr⟩
      have gH:a1 (∏f∈x0.2,f)≤x0.2.card:=by
        unfold a1
        have gw:UniqueFactorizationMonoid.normalizedFactors (∏f∈x0.2,f)=x0.2.val:=by
          rw [𝔞,𝕟]
          exact aR x0.2.val (fun f hf=>fH f hf)
        rw [gw]
        exact 𝕖 x0.2.val
      have fX:a1 (a0 x0)≤K+2*v:=by
        change a1 (x0.1*∏f∈x0.2,f)≤K+2*v
        have h1:=bD fJ fK
        omega
      have gD: (a1 (a0 x0):ℝ)≤7*𝒝 m+9:=by
        have gL: (K:ℝ)<3* (1+𝒝 m)+1:=𝓮 (by linarith)
        have gA:0≤𝒝 ((max 11 (m/24):ℕ):ℝ):=𝓼 (by exact_mod_cast (le_max_left 11 (m/24) |>le_trans (by omega :1≤11)))
        have gS: (v:ℝ)<3/2+2*𝒝 ((max 11 (m/24):ℕ):ℝ)+1:=𝓮 (by linarith)
        have gB:𝒝 ((max 11 (m/24):ℕ):ℝ)≤𝒝 m:=𝓀 (by exact_mod_cast (lt_of_lt_of_le (by omega :0<11) (le_max_left 11 _))) (by exact_mod_cast (max_le (by omega) (by omega):max 11 (m/24)≤ m))
        have gG: (a1 (a0 x0):ℝ)≤ (K:ℝ)+2* (v:ℝ):=by exact_mod_cast fX
        linarith
      have fy: (2:ℝ)^a1 (a0 x0)≤2^9* (m:ℝ)^5:=by
        have gO:𝒝 2<0.7:=lt_trans 𝔳 (by norm_num)
        have fw: (2:ℝ)^a1 (a0 x0)=𝒞 ((a1 (a0 x0):ℝ)*𝒝 2):=by
          rw [𝒯,𝓉 (by norm_num)]
        have gq: (2:ℝ)^9* (m:ℝ)^5=𝒞 (9*𝒝 2+5*𝒝 m):=by
          rw [𝓒,show (9:ℝ)*𝒝 2=((9:ℕ):ℝ)*𝒝 2 by norm_num,
            show (5:ℝ)*𝒝 m=((5:ℕ):ℝ)*𝒝 m by norm_num,𝒯,𝒯,𝓉 (by norm_num),𝓉 cp]
        rw [fw,gq]
        apply 𝓋.mpr
        nlinarith [𝔝 (by norm_num : (1:ℝ)<2)]
      have g6: ((P.filter (fun x=>a0 x=a0 x0)).card:ℝ)≤ (2:ℝ)^a1 (a0 x0):=by
        exact_mod_cast g0
      have gd: (200:ℝ)≤ m:=by exact_mod_cast hm
      calc ((P.filter (fun x=>a0 x=a0 x0)).card:ℝ)
          ≤2^9* (m:ℝ)^5:=g6.trans fy
        _≤128* (m:ℝ)^7:=by
            have gN: (2:ℝ)^9≤128* (m:ℝ)^2:=by nlinarith
            nlinarith [pow_pos cp 5]
        _=(2*m:ℝ)^7:=by ring
    have fZ:∀D∈P.image a0,D.Monic∧D.natDegree≤K_tot∧D.coeff 0≠0:=by
      intro D hD
      rcases 𝒳.mp hD with ⟨x,hx,rfl⟩
      have eS:=𝒱.mp hx
      have gj:x.1∈au p K_deg:=(𝒜.mp eS.1).1
      have fA:IsSmooth m x.1:=(𝒜.mp eS.1).2.1
      have fN:=𝒜.mp eS.2
      have fv:x.2⊆Y p (m/24):=𝒧.mp fN.1
      have fL: (∏f∈x.2,f).Monic:=monic_prod_of_monic _ _ (fun f hf=> (a2.mp (fv hf)).1)
      have ga: (∏f∈x.2,f).coeff 0≠0:=by
        have fY: (∏f∈x.2,f).coeff 0=∏f∈x.2,f.coeff 0:=by
          induction x.2 using 𝔿 with
          | empty=>simp
          | cons a s ha ih=>rw [𝔒,𝔒,𝓊,ih]
        rw [fY]
        exact 𝓿.mpr (fun f hf=> (a2.mp (fv hf)).2.2.2.2)
      have g4: (∏f∈x.2,f).natDegree≤2*v* (m/24):=by
        rw [𝔅 _ _ (fun f hf=> (a2.mp (fv hf)).1.ne_zero)]
        calc ∑f∈x.2,f.natDegree
            ≤∑_f∈x.2,(m/24):=𝒥 (fun f hf=> (a2.mp (fv hf)).2.2.1)
          _=x.2.card* (m/24):=by simp
          _≤2*v* (m/24):=𝔙 _ fN.2
      refine ⟨fA.1.mul fL, ?_, ?_⟩
      · rw [𝒲 fA.1.ne_zero fL.ne_zero]
        have gK:=(aL.mp gj).2
        dsimp only [v] at g4
        omega
      · rw [𝓊]
        exact mul_ne_zero (bn fA) ga
    calc ∑D∈P.image a0,((P.filter (fun x=>a0 x=D)).card:ℝ)*
            |W M n (fun a=>D∣O p a)-1/o p D|
        ≤∑D∈P.image a0,((2*m:ℝ)^7)* |W M n (fun a=>D∣O p a)-1/o p D| :=𝒥 (fun D hD=>mul_le_mul_of_nonneg_right (fU D hD) (abs_nonneg _))
      _=((2*m:ℝ)^7)*∑D∈P.image a0, |W M n (fun a=>D∣O p a)-1/o p D| :=
          (𝒪 _ _ _).symm
      _≤ ((2*m:ℝ)^7)*a8 M n K_tot:=
          mul_le_mul_of_nonneg_left (bJ M n K_tot i₀ (P.image a0) fZ) (by positivity)
  linarith
lemma dZ {p:ℕ} [Fact p.Prime] {B C: (ZMod p)[X]}
    (a0:B.Monic) (eS:C.Monic) (cp:B∣C):a1 B≤a1 C:=by
  rcases cp with ⟨Q,hQ⟩
  have fv:Q.Monic:=by
    have bs:=eS.leadingCoeff
    rw [hQ,𝓍,a0.leadingCoeff,one_mul] at bs
    exact bs
  unfold a1
  rw [hQ,aF a0 fv,𝕨]
  exact 𝓣 ā
lemma ej {p:ℕ} [Fact p.Prime] {B C: (ZMod p)[X]}
    (a0:B.Monic) (bs:C.Monic) (cp:B∣C):ai B≤ai C:=by
  rw [←bT a0,←bT bs]
  apply 𝓣
  intro D hD
  rw [aV a0] at hD
  rw [aV bs]
  exact ⟨hD.1,hD.2.trans cp⟩
def aA {M n:ℕ} (m_min m_max:ℕ) (a:Fin n→Fin (M+1)):Prop:=
  ∀i:Fin 4,∀m:ℕ,m_min≤ m→m≤ m_max→
    (((Z m (O (p4 i) a)).natDegree:ℝ)≤8* (m:ℝ)*𝒝 (2* (m:ℝ)))∧
    (a1 (Z m (O (p4 i) a))< ⌈3* (1+𝒝 (2* (m:ℝ)))⌉₊)∧
    ((ai (Z m (O (p4 i) a)):ℝ)≤2* (m:ℝ)^ ((201/200:ℝ)*𝒝 2))
lemma e3 {M n m K_deg K_tot:ℕ} (i₀:Fin 4)
    (hM:1≤M) (hn:1≤n) (hm:200≤ m)
    (cp:4*𝒝 m* (m:ℝ)≤ (K_deg:ℝ))
    (hK:K_deg+2* ⌈(3:ℝ)/2+2*𝒝 ((max 11 (m/24):ℕ):ℝ)⌉₊* (m/24)≤K_tot):
    W M n (fun a=>¬ (
        (((Z m (O (p4 i₀) a)).natDegree:ℝ)≤4*𝒝 m* (m:ℝ))∧
        (a1 (Z m (O (p4 i₀) a))< ⌈3* (1+𝒝 m)⌉₊)∧
        ((ai (Z m (O (p4 i₀) a)):ℝ)≤ (m:ℝ)^ ((201/200:ℝ)*𝒝 2))))≤𝒞 28* (m:ℝ)^ (-(1/160400:ℝ))+3* ((2*m:ℝ)^8)*a8 M n K_tot:=by
  set p:=p4 i₀
  have fv:1≤ m:=by omega
  have a0: (0:ℝ)< m:=𝒾.mpr fv
  have eS: (1:ℝ)≤ m:=by exact_mod_cast fv
  have fI: (5:ℝ)≤𝒝 m:=by
    have fx:𝒞 5≤ (m:ℝ):=by
      have he:𝒞 1<2.72:=lt_trans 𝓬 (by norm_num)
      have h5:𝒞 5=(𝒞 1)^5:=by rw [←𝒯];norm_num
      have g1: (2.72:ℝ)^5<200:=by norm_num
      have hpow: (𝒞 1)^5< (2.72:ℝ)^5:=pow_lt_pow_left₀ he (𝒺 1).le (by norm_num)
      have fN: (200:ℝ)≤ m:=by exact_mod_cast hm
      linarith
    calc (5:ℝ)=𝒝 (𝒞 5):=(𝔩 5).symm
      _≤𝒝 m:=𝓀 (𝒺 5) fx
  let E1 (a:Fin n→Fin (M+1)):Prop:=
    4*𝒝 m* (m:ℝ)< ((Z m (O p a)).natDegree:ℝ)
  let E2 (a:Fin n→Fin (M+1)):Prop:=
    (Z m (O p a)).natDegree≤K_deg∧
      ⌈3* (1+𝒝 m)⌉₊≤a1 (Z m (O p a))
  let E3 (a:Fin n→Fin (M+1)):Prop:=
    (Z m (O p a)).natDegree≤K_deg∧
      a1 (Z m (O p a))< ⌈3* (1+𝒝 m)⌉₊∧
      (m:ℝ)^ ((201/200:ℝ)*𝒝 2)< (ai (Z m (O p a)):ℝ)
  have fF:∀a∈a5 M n,
      ¬ ((((Z m (O p a)).natDegree:ℝ)≤4*𝒝 m* (m:ℝ))∧
         (a1 (Z m (O p a))< ⌈3* (1+𝒝 m)⌉₊)∧
         ((ai (Z m (O p a)):ℝ)≤ (m:ℝ)^ ((201/200:ℝ)*𝒝 2)))→
      E1 a∨E2 a∨E3 a:=by
    intro a _ hnot
    by_cases h1:4*𝒝 m* (m:ℝ)< ((Z m (O p a)).natDegree:ℝ)
    · exact Or.inl h1
    · push Not at h1
      have fw: (Z m (O p a)).natDegree≤K_deg:=by
        exact_mod_cast h1.trans cp
      by_cases h2: ⌈3* (1+𝒝 m)⌉₊≤a1 (Z m (O p a))
      · exact Or.inr (Or.inl ⟨fw,h2⟩)
      · push Not at h2
        have h3: (m:ℝ)^ ((201/200:ℝ)*𝒝 2)< (ai (Z m (O p a)):ℝ):=by
          by_contra hle;push Not at hle;exact hnot ⟨h1,h2,hle⟩
        exact Or.inr (Or.inr ⟨fw,h2,h3⟩)
  have fM:W M n (fun a=>¬ (
        (((Z m (O p a)).natDegree:ℝ)≤4*𝒝 m* (m:ℝ))∧
        (a1 (Z m (O p a))< ⌈3* (1+𝒝 m)⌉₊)∧
        ((ai (Z m (O p a)):ℝ)≤ (m:ℝ)^ ((201/200:ℝ)*𝒝 2))))≤
      W M n E1+W M n E2+W M n E3:=by
    calc _≤W M n (fun a=>E1 a∨ (E2 a∨E3 a)):=aZ M n fF
      _≤W M n E1+W M n (fun a=>E2 a∨E3 a):=bE M n E1 (fun a=>E2 a∨E3 a)
      _≤W M n E1+ (W M n E2+W M n E3):=add_le_add le_rfl (bE M n E2 E3)
      _=W M n E1+W M n E2+W M n E3:=by ring
  have fY:W M n E1≤𝒞 27* (m:ℝ)^ (-(1/160400:ℝ))+a8 M n K_tot:=by
    have fW:=dL (M:=M) (n:=n) (m:=m) i₀
      (C:=1) (u:=4*𝒝 m) le_rfl (by have fx: (200:ℝ)≤ m:=ģ.mpr hm;linarith) (by linarith)
    have fB: ⌊4*𝒝 m* (m:ℝ)⌋₊≤K_tot:=by
      have h1: ⌊4*𝒝 m* (m:ℝ)⌋₊≤K_deg:=Nat.floor_le_of_le cp
      omega
    have fQ:a8 M n ⌊4*𝒝 m* (m:ℝ)⌋₊≤a8 M n K_tot:=f1 M n fB
    have fK:𝒞 (𝒞 1+1+23)* (m:ℝ)*𝒞 (-1* (4*𝒝 m))≤𝒞 27* (m:ℝ)^ (-(1/160400:ℝ)):=by
      have fC:𝒞 (𝒞 1+1+23)≤𝒞 27:=by
        apply 𝓋.mpr
        have he:𝒞 1<3:=lt_trans 𝓬 (by norm_num)
        linarith
      have fE: (m:ℝ)*𝒞 (-1* (4*𝒝 m))=(m:ℝ)^ (-3:ℝ):=by
        calc (m:ℝ)*𝒞 (-1* (4*𝒝 m))
            =𝒞 (𝒝 m)*𝒞 (-1* (4*𝒝 m)):=by rw [𝓉 a0]
          _=𝒞 (𝒝 m*-3):=by rw [←𝓒];congr 1;ring
          _=(m:ℝ)^ (-3:ℝ):=(𝔉 a0 _).symm
      have fA: (m:ℝ)^ (-3:ℝ)≤ (m:ℝ)^ (-(1/160400:ℝ)):=𝒻 eS (by norm_num)
      calc 𝒞 (𝒞 1+1+23)* (m:ℝ)*𝒞 (-1* (4*𝒝 m))
          =𝒞 (𝒞 1+1+23)* ((m:ℝ)*𝒞 (-1* (4*𝒝 m))):=by ring
        _=𝒞 (𝒞 1+1+23)* (m:ℝ)^ (-3:ℝ):=by rw [fE]
        _≤𝒞 27* (m:ℝ)^ (-(1/160400:ℝ)):=
            mul_le_mul fC fA (𝒩 a0.le _) (𝒺 _).le
    linarith
  have fZ:W M n E2≤𝒞 20* (m:ℝ)^ (-(1/160400:ℝ))+ ((2*m:ℝ)^8)*a8 M n K_tot:=by
    have fX:=dd (M:=M) (n:=n) (m:=m) (K_deg:=K_deg) (K_tot:=K_tot)
      i₀ hM hn hm hK
    have fD:1/ (m:ℝ)≤ (m:ℝ)^ (-(1/160400:ℝ)):=by
      rw [one_div,←𝖅]
      exact 𝒻 eS (by norm_num)
    have fL:𝒞 20/ (m:ℝ)≤𝒞 20* (m:ℝ)^ (-(1/160400:ℝ)):=by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left fD (𝒺 _).le
    linarith
  have g0:W M n E3≤𝒞 15* (m:ℝ)^ (-(1/160400:ℝ))+ ((2*m:ℝ)^7)*a8 M n K_tot:=
    dM i₀ hM hn hm hK
  have fy:𝒞 27+𝒞 20+𝒞 15≤𝒞 28:=by
    have h2: (2:ℝ)≤𝒞 1:=by linarith [𝔐 (1:ℝ)]
    have fT:𝒞 20≤ (1/2:ℝ)*𝒞 27:=by
      have h7: (2:ℝ)≤𝒞 7:=by linarith [𝔐 (7:ℝ)]
      have hmul:𝒞 20*𝒞 7=𝒞 27:=by rw [←𝓒];norm_num
      nlinarith [𝒺 20]
    have fS:𝒞 15≤ (1/2:ℝ)*𝒞 27:=by
      have fR: (2:ℝ)≤𝒞 12:=by linarith [𝔐 (12:ℝ)]
      have hmul:𝒞 15*𝒞 12=𝒞 27:=by rw [←𝓒];norm_num
      nlinarith [𝒺 15]
    have fU:2*𝒞 27≤𝒞 28:=by
      have hmul:𝒞 1*𝒞 27=𝒞 28:=by rw [←𝓒];norm_num
      nlinarith [𝒺 27]
    linarith
  have fJ:0≤a8 M n K_tot:=𝒿 (fun d _=>𝒿 (fun c _=>b7 M n K_tot d c))
  have bs: (1:ℝ)≤2*m:=by linarith
  have fO: (1:ℝ)≤ (2*m:ℝ)^8:=one_le_pow₀ bs
  have fP: ((2*m:ℝ)^7)≤ (2*m:ℝ)^8:=by
    calc (2*m:ℝ)^7=(2*m:ℝ)^7*1:=(mul_one _).symm
      _≤ (2*m:ℝ)^7* (2*m:ℝ):=mul_le_mul_of_nonneg_left bs (by positivity)
      _=(2*m:ℝ)^8:=by ring
  have fH:a8 M n K_tot+ ((2*m:ℝ)^8)*a8 M n K_tot+ ((2*m:ℝ)^7)*a8 M n K_tot≤
      3* ((2*m:ℝ)^8)*a8 M n K_tot:=by
    nlinarith
  have fG:𝒞 27* (m:ℝ)^ (-(1/160400:ℝ))+𝒞 20* (m:ℝ)^ (-(1/160400:ℝ))+𝒞 15* (m:ℝ)^ (-(1/160400:ℝ))≤𝒞 28* (m:ℝ)^ (-(1/160400:ℝ)):=by
    have h1:=mul_le_mul_of_nonneg_right fy (𝒩 a0.le (-(1/160400:ℝ)))
    linarith
  linarith
lemma eo {M n m_min m_max K_deg K_tot:ℕ}
    (hM:1≤M) (hn:1≤n) (fI:200≤ m_min) (fY:m_min≤ m_max)
    (ga:4*𝒝 (2* (m_max:ℝ))* (2* (m_max:ℝ))≤ (K_deg:ℝ))
    (hK:K_deg+2* ⌈(3:ℝ)/2+2*𝒝 ((max 11 (2*m_max/24):ℕ):ℝ)⌉₊* (2*m_max/24)≤K_tot):
    W M n (fun a=>¬aA (M:=M) (n:=n) m_min m_max a)≤
      4* ((Nat.log 2 (m_max/m_min)+2:ℕ):ℝ)*
        (𝒞 28* (m_min:ℝ)^ (-(1/160400:ℝ))+
         3* ((4*m_max:ℝ)^8)*a8 M n K_tot):=by
  set J:=Nat.log 2 (m_max/m_min)+2
  let cp (j:ℕ):ℕ:=m_min*2^j
  have a0:0< m_min:=by omega
  have fw:∀j∈𝒦 J,m_min≤cp j∧cp j≤2*m_max:=by
    intro j hj
    rw [𝒸] at hj
    constructor
    · exact Nat.le_mul_of_pos_right m_min (by positivity)
    · by_cases g7:j=0
      · subst g7;simp [cp];omega
      · have hle:j-1≤Nat.log 2 (m_max/m_min):=by omega
        have hpow:2^ (j-1)≤ m_max/m_min:=
          (Nat.pow_le_pow_right (by omega :1≤2) hle).trans
            (𝖀 2 (Ģ fY a0).ne')
        have hmul:m_min*2^ (j-1)≤ m_max:=by
          calc m_min*2^ (j-1)≤ m_min* (m_max/m_min):=𝔮 _ hpow
            _≤ m_max:=Ľ m_max m_min
        have g5:2^j=2*2^ (j-1):=by
          conv_lhs=>rw [show j=(j-1)+1 by omega,pow_succ,mul_comm]
        dsimp only [cp];rw [g5,←mul_assoc,mul_comm m_min 2,mul_assoc];omega
  have fT:∀a∈a5 M n,¬aA (M:=M) (n:=n) m_min m_max a→
      ∃i:Fin 4,∃j∈𝒦 J,¬ (
        (((Z (cp j) (O (p4 i) a)).natDegree:ℝ)≤4*𝒝 (cp j)* (cp j:ℝ))∧
        (a1 (Z (cp j) (O (p4 i) a))< ⌈3* (1+𝒝 (cp j))⌉₊)∧
        ((ai (Z (cp j) (O (p4 i) a)):ℝ)≤ (cp j:ℝ)^ ((201/200:ℝ)*𝒝 2))):=by
    intro a _ hnot
    by_contra fL
    push Not at fL
    apply hnot
    intro i m fM g9
    let j:=Nat.log 2 (m/m_min)+1
    have fB:j∈𝒦 J:=by
      rw [𝒸]
      have hdiv:m/m_min≤ m_max/m_min:=𝕎 g9
      have g3:Nat.log 2 (m/m_min)≤Nat.log 2 (m_max/m_min):=Nat.log_mono_right hdiv
      omega
    have fQ:m≤cp j:=by
      have g8:m/m_min<2^j:=Nat.lt_pow_succ_log_self (by omega :1<2) (m/m_min)
      have h1:m< m_min* (m/m_min+1):=by
        have :=Nat.lt_div_mul_add (a:=m) a0
        linarith [Nat.mul_comm (m/m_min) m_min]
      have h2:m_min* (m/m_min+1)≤ m_min*2^j:=𝔮 _ g8
      dsimp only [cp];omega
    have fN:cp j≤2*m:=by
      have hpow:2^ (Nat.log 2 (m/m_min))≤ m/m_min:=𝖀 2 (Ģ fM a0).ne'
      have hmul:m_min*2^ (Nat.log 2 (m/m_min))≤ m:=
        (𝔮 _ hpow).trans (Ľ m m_min)
      dsimp only [cp,j];rw [pow_succ,mul_comm _ 2,←mul_assoc,mul_comm m_min 2,mul_assoc];omega
    obtain ⟨fA,gd,fU⟩:=fL i j fB
    have fD:Z m (O (p4 i) a)∣Z (cp j) (O (p4 i) a):=
      cz fQ _
    have fK:=ay m (O (p4 i) a)
    have fC:=ay (cp j) (O (p4 i) a)
    have bs: (0:ℝ)< (cp j:ℝ):=by exact_mod_cast (lt_of_lt_of_le a0 (fw j fB).1)
    have fF: (0:ℝ)< (m:ℝ):=by exact_mod_cast (lt_of_lt_of_le a0 fM)
    have fv: (cp j:ℝ)≤2* (m:ℝ):=by exact_mod_cast fN
    have eS:𝒝 (cp j:ℝ)≤𝒝 (2* (m:ℝ)):=𝓀 bs fv
    have fy:0≤𝒝 (cp j:ℝ):=𝓼 (by exact_mod_cast (le_trans (by omega :1≤200) (le_trans fI (fw j fB).1)))
    refine ⟨?_, ?_, ?_⟩
    · have h1: ((Z m (O (p4 i) a)).natDegree:ℝ)≤ ((Z (cp j) (O (p4 i) a)).natDegree:ℝ):=by
        exact_mod_cast 𝒷 fD fC.ne_zero
      calc ((Z m (O (p4 i) a)).natDegree:ℝ)
          ≤4*𝒝 (cp j:ℝ)* (cp j:ℝ):=h1.trans fA
        _≤4*𝒝 (2* (m:ℝ))* (2* (m:ℝ)):=by
            have hmul:=mul_le_mul eS fv bs.le (fy.trans eS)
            linarith
        _=8* (m:ℝ)*𝒝 (2* (m:ℝ)):=by ring
    · have h1:a1 (Z m (O (p4 i) a))≤a1 (Z (cp j) (O (p4 i) a)):=
        dZ fK fC fD
      have fJ: ⌈3* (1+𝒝 (cp j:ℝ))⌉₊≤ ⌈3* (1+𝒝 (2* (m:ℝ)))⌉₊:=č (by linarith)
      omega
    · have h1: (ai (Z m (O (p4 i) a)):ℝ)≤ (ai (Z (cp j) (O (p4 i) a)):ℝ):=by
        exact_mod_cast ej fK fC fD
      have fP: (0:ℝ)≤ (201/200:ℝ)*𝒝 2:=by
        have :=𝔝 (by norm_num : (1:ℝ)<2);positivity
      have fO: (201/200:ℝ)*𝒝 2≤1:=by
        have gb:=𝔳
        linarith
      have fX: (2:ℝ)^ ((201/200:ℝ)*𝒝 2)≤2:=by
        calc (2:ℝ)^ ((201/200:ℝ)*𝒝 2)≤ (2:ℝ)^ (1:ℝ):=𝒻 (by norm_num) fO
          _=2:=𝔂 2
      calc (ai (Z m (O (p4 i) a)):ℝ)
          ≤ (cp j:ℝ)^ ((201/200:ℝ)*𝒝 2):=h1.trans fU
        _≤ (2* (m:ℝ))^ ((201/200:ℝ)*𝒝 2):=𝓹 bs.le fv fP
        _=(2:ℝ)^ ((201/200:ℝ)*𝒝 2)* (m:ℝ)^ ((201/200:ℝ)*𝒝 2):=𝔆 (by norm_num) fF.le
        _≤2* (m:ℝ)^ ((201/200:ℝ)*𝒝 2):=
            mul_le_mul_of_nonneg_right fX (𝒩 fF.le _)
  have fW:W M n (fun a=>¬aA (M:=M) (n:=n) m_min m_max a)≤
      ∑i:Fin 4,∑j∈𝒦 J,W M n (fun a=>¬ (
        (((Z (cp j) (O (p4 i) a)).natDegree:ℝ)≤4*𝒝 (cp j)* (cp j:ℝ))∧
        (a1 (Z (cp j) (O (p4 i) a))< ⌈3* (1+𝒝 (cp j))⌉₊)∧
        ((ai (Z (cp j) (O (p4 i) a)):ℝ)≤ (cp j:ℝ)^ ((201/200:ℝ)*𝒝 2)))):=by
    calc _≤W M n (fun a=>∃i∈ (𝒤:Finset (Fin 4)),∃j∈𝒦 J,¬ (
              (((Z (cp j) (O (p4 i) a)).natDegree:ℝ)≤4*𝒝 (cp j)* (cp j:ℝ))∧
              (a1 (Z (cp j) (O (p4 i) a))< ⌈3* (1+𝒝 (cp j))⌉₊)∧
              ((ai (Z (cp j) (O (p4 i) a)):ℝ)≤ (cp j:ℝ)^ ((201/200:ℝ)*𝒝 2)))):=
            aZ M n (fun a ha h=>by obtain ⟨i,j,hj,g2⟩:=fT a ha h;exact ⟨i,𝒡 i,j,hj,g2⟩)
      _≤∑i:Fin 4,W M n (fun a=>∃j∈𝒦 J,¬ (
              (((Z (cp j) (O (p4 i) a)).natDegree:ℝ)≤4*𝒝 (cp j)* (cp j:ℝ))∧
              (a1 (Z (cp j) (O (p4 i) a))< ⌈3* (1+𝒝 (cp j))⌉₊)∧
              ((ai (Z (cp j) (O (p4 i) a)):ℝ)≤ (cp j:ℝ)^ ((201/200:ℝ)*𝒝 2)))):=
            aT M n 𝒤 _
      _≤_:=𝒥 (fun i _=>aT M n (𝒦 J) _)
  have g0:∀i:Fin 4,∀j∈𝒦 J,
      W M n (fun a=>¬ (
        (((Z (cp j) (O (p4 i) a)).natDegree:ℝ)≤4*𝒝 (cp j)* (cp j:ℝ))∧
        (a1 (Z (cp j) (O (p4 i) a))< ⌈3* (1+𝒝 (cp j))⌉₊)∧
        ((ai (Z (cp j) (O (p4 i) a)):ℝ)≤ (cp j:ℝ)^ ((201/200:ℝ)*𝒝 2))))≤𝒞 28* (m_min:ℝ)^ (-(1/160400:ℝ))+3* ((4*m_max:ℝ)^8)*a8 M n K_tot:=by
    intro i j hj
    obtain ⟨fG,fH⟩:=fw j hj
    have fx:200≤cp j:=le_trans fI fG
    have bs: (0:ℝ)< (cp j:ℝ):=by exact_mod_cast (lt_of_lt_of_le (by omega :0<200) fx)
    have fE: (cp j:ℝ)≤2* (m_max:ℝ):=by exact_mod_cast fH
    have fA:4*𝒝 (cp j:ℝ)* (cp j:ℝ)≤ (K_deg:ℝ):=by
      have eS:𝒝 (cp j:ℝ)≤𝒝 (2* (m_max:ℝ)):=𝓀 bs fE
      have fy:0≤𝒝 (cp j:ℝ):=𝓼 (by exact_mod_cast (le_trans (by omega :1≤200) fx))
      have hmul:=mul_le_mul eS fE bs.le (fy.trans eS)
      linarith
    have g1:K_deg+2* ⌈(3:ℝ)/2+2*𝒝 ((max 11 (cp j/24):ℕ):ℝ)⌉₊* (cp j/24)≤K_tot:=by
      have hdiv:cp j/24≤2*m_max/24:=𝕎 fH
      have g4:max 11 (cp j/24)≤ max 11 (2*m_max/24):=max_le_max le_rfl hdiv
      have fJ: ⌈(3:ℝ)/2+2*𝒝 ((max 11 (cp j/24):ℕ):ℝ)⌉₊≤
          ⌈(3:ℝ)/2+2*𝒝 ((max 11 (2*m_max/24):ℕ):ℝ)⌉₊:=by
        apply č
        have g3:𝒝 ((max 11 (cp j/24):ℕ):ℝ)≤𝒝 ((max 11 (2*m_max/24):ℕ):ℝ):=𝓀 (by exact_mod_cast (lt_of_lt_of_le (by omega :0<11) (le_max_left 11 _)))
            (by exact_mod_cast g4)
        linarith
      have hmul:2* ⌈(3:ℝ)/2+2*𝒝 ((max 11 (cp j/24):ℕ):ℝ)⌉₊* (cp j/24)≤
          2* ⌈(3:ℝ)/2+2*𝒝 ((max 11 (2*m_max/24):ℕ):ℝ)⌉₊* (2*m_max/24):=ļ (𝔮 2 fJ) hdiv
      omega
    have g6:=e3 (M:=M) (n:=n) (m:=cp j) (K_deg:=K_deg) (K_tot:=K_tot)
      i hM hn fx fA g1
    have fR: (cp j:ℝ)^ (-(1/160400:ℝ))≤ (m_min:ℝ)^ (-(1/160400:ℝ)):=by
      rw [𝔃 bs.le,𝔃 (by exact_mod_cast a0.le)]
      apply inv_anti₀ (𝓌 (by exact_mod_cast a0) _)
      exact 𝓹 (by exact_mod_cast a0.le) (by exact_mod_cast fG) (by norm_num)
    have fZ: ((2* (cp j:ℝ))^8)≤ (4* (m_max:ℝ))^8:=
      pow_le_pow_left₀ (by positivity) (by linarith) 8
    have fS:0≤a8 M n K_tot:=𝒿 (fun d _=>𝒿 (fun c _=>b7 M n K_tot d c))
    calc _≤𝒞 28* (cp j:ℝ)^ (-(1/160400:ℝ))+3* ((2* (cp j:ℝ))^8)*a8 M n K_tot:=g6
      _≤𝒞 28* (m_min:ℝ)^ (-(1/160400:ℝ))+3* ((4* (m_max:ℝ))^8)*a8 M n K_tot:=by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left fR (𝒺 _).le
          · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left fZ (by norm_num)) fS
  calc W M n (fun a=>¬aA (M:=M) (n:=n) m_min m_max a)
      ≤∑i:Fin 4,∑j∈𝒦 J,
          (𝒞 28* (m_min:ℝ)^ (-(1/160400:ℝ))+3* ((4*m_max:ℝ)^8)*a8 M n K_tot):=
        fW.trans (𝒥 (fun i _=>𝒥 (g0 i)))
    _=4* (J:ℝ)* (𝒞 28* (m_min:ℝ)^ (-(1/160400:ℝ))+3* ((4*m_max:ℝ)^8)*a8 M n K_tot):=by
        simp [𝒼,nsmul_eq_mul];ring
lemma dy {p m:ℕ} [Fact p.Prime] {E A: (ZMod p)[X]}
    (a0:E.Monic) (eS:A.Monic) (cp:E∣A):
    Z m E∣Z m A:=by
  rcases cp with ⟨Q,hQ⟩
  have fv:Q.Monic:=by
    have bs:=eS.leadingCoeff
    rw [hQ,𝓍,a0.leadingCoeff,one_mul] at bs
    exact bs
  unfold Z
  rw [hQ,aF a0 fv,𝕆,𝔴]
  exact dvd_mul_right _ _
lemma dH {p m:ℕ} [Fact p.Prime] {E A: (ZMod p)[X]}
    (a0:E.Monic) (eS:A.Monic) (cp:E∣A):
    ak m E∣ak m A:=by
  rcases cp with ⟨Q,hQ⟩
  have fv:Q.Monic:=by
    have bs:=eS.leadingCoeff
    rw [hQ,𝓍,a0.leadingCoeff,one_mul] at bs
    exact bs
  unfold ak
  rw [hQ,aF a0 fv,𝕆,𝔴]
  exact dvd_mul_right _ _
lemma da {p m:ℕ} [Fact p.Prime] {B E: (ZMod p)[X]}
    (hB:IsSmooth m B) (hE:aq m E):
    Z m (B*E)=B∧ak m (B*E)=E:=by
  have cp:Z m (B*E)=Z m B*Z m E:=by
    unfold Z
    rw [aF hB.1 hE.1,𝕆,𝔴]
  have hr:ak m (B*E)=ak m B*ak m E:=by
    unfold ak
    rw [aF hB.1 hE.1,𝕆,𝔴]
  have a0:Z m E=1:=by
    unfold Z
    have h0: (UniqueFactorizationMonoid.normalizedFactors E).filter
        (fun I=>I.coeff 0≠0∧I.natDegree≤ m)=0:=
      𝕦.mpr (fun I hI h=>hE.2 I hI h)
    rw [h0,𝕑]
  have bs:ak m B=1:=by
    unfold ak
    have h0: (UniqueFactorizationMonoid.normalizedFactors B).filter
        (fun I=>¬ (I.coeff 0≠0∧I.natDegree≤ m))=0:=
      𝕦.mpr (fun I hI hnot=>hnot (hB.2 I hI))
    rw [h0,𝕑]
  rw [cp,dg hB,a0,mul_one,
      hr,bs,one_mul,dn hE]
  exact ⟨rfl,rfl⟩
lemma f2 {p m₁ m₂:ℕ} [Fact p.Prime] {E: (ZMod p)[X]}
    (hm:m₁≤ m₂) (hE:aq m₂ E):aq m₁ E:=
  ⟨hE.1,fun I hI ⟨hc0,hdeg⟩=>hE.2 I hI ⟨hc0,hdeg.trans hm⟩⟩
lemma dB {p:ℕ} [Fact p.Prime] {E D: (ZMod p)[X]}
    (bs:D.coeff 0≠0) (a0:E∣D):E.coeff 0≠0:=by
  rcases a0 with ⟨Q,hQ⟩
  intro cp
  apply bs
  rw [hQ,𝓊,cp,zero_mul]
lemma dV {p m:ℕ} [Fact p.Prime] (hm:1≤ m)
    (S:Finset (ZMod p)[X]) (hS:∀B∈S,IsSmooth m B):
    ∑B∈S,1/o p B≤𝒞 3* (m:ℝ):=by
  have eS:=cy (Y p m)
    (fun f hf=> ⟨(a2.mp hf).1,(a2.mp hf).2.2.2.1,(a2.mp hf).2.1⟩)
    S (fun B hB=> ⟨(hS B hB).1,fun f hf=>aY (hS B hB) hf⟩)
  have cp: (0:ℝ)< m:=𝒾.mpr hm
  have bs: (∏f∈Y p m,(1-1/o p f))⁻¹≤𝒞 3* (m:ℝ):=by
    rw [←𝔀]
    have fv:∀f∈Y p m,(1-1/o p f)⁻¹≤𝒞 (1/o p f+2/ (o p f)^2):=by
      intro f hf
      set x:=1/o p f
      have h2: (2:ℝ)≤o p f:=aH (a2.mp hf).2.1
      have fA:0≤x:=div_nonneg zero_le_one (af f)
      have fB:x≤1/2:=by rw [div_le_div_iff₀ (aJ f) (by norm_num)];linarith
      have a0:0<1-x:=by linarith
      rw [←𝓉 (inv_pos.mpr a0)]
      apply 𝓋.mpr
      have fx:𝒝 (1-x)⁻¹≤ (1-x)⁻¹-1:=𝓚 (inv_pos.mpr a0)
      have fw: (1-x)⁻¹-1≤x+2*x^2:=by
        rw [inv_eq_one_div]
        have h1:1/ (1-x)-1=x/ (1-x):=by field_simp;ring
        rw [h1,div_le_iff₀ a0]
        nlinarith
      have fy:2*x^2=2/ (o p f)^2:=by simp [x];ring
      linarith
    calc ∏f∈Y p m,(1-1/o p f)⁻¹
        ≤∏f∈Y p m,𝒞 (1/o p f+2/ (o p f)^2):=𝓃 (fun f hf=>inv_nonneg.mpr (by
            have h2:=aH (a2.mp hf).2.1
            have :1/o p f≤1/2:=by rw [div_le_div_iff₀ (aJ f) (by norm_num)];linarith
            linarith)) fv
      _=𝒞 (∑f∈Y p m,1/o p f+2*∑f∈Y p m,1/ (o p f)^2):=by
          rw [←𝕬,𝒪,←𝓇]
          congr 1;apply 𝒠 rfl;intro f _;ring
      _≤𝒞 ((1+𝒝 m)+2):=by
          apply 𝓋.mpr
          linarith [b6 p m hm,bS p m]
      _=𝒞 3*𝒞 (𝒝 m):=by rw [←𝓒];congr 1;ring
      _=𝒞 3* (m:ℝ):=by rw [𝓉 cp]
  exact eS.trans bs
lemma dr {p m K_deg a0 v:ℕ} [Fact p.Prime]
    (hm:200≤ m)
    (hv:4*∑f∈Y p (m/24),1/o p f≤ (2*v+1:ℝ))
    (fO:K_deg+2*v* (m/24)≤a0)
    (SB:Finset (ZMod p)[X])
    (bs:∀B∈SB,IsSmooth m B∧B.natDegree≤K_deg∧
      (ai B:ℝ)≤2* (m:ℝ)^ ((201/200:ℝ)*𝒝 2))
    (SE: (ZMod p)[X]→Finset (ZMod p)[X])
    (fx:∀B∈SB,∀E∈SE B,aq m E∧
      ∃E'∈aI B,E'.natDegree+E.natDegree=a0):
    (2*∏f∈Y p (m/24),(1-1/o p f))*
      (∑x∈SB.sigma SE,1/o p (x.1*x.2))≤𝒞 13* (m:ℝ)^ ((201/200:ℝ)*𝒝 2-1):=by
  have fv:1≤ m:=by omega
  have cp: (0:ℝ)< m:=𝒾.mpr fv
  have fP:∏f∈Y p (m/24),(1-1/o p f)≤48/ (m:ℝ):=by
    have h1:=bV p (m/24)
    have h2: (m:ℝ)≤24* ((m/24:ℕ)+1:ℝ):=by
      have :m≤24* (m/24+1):=by omega
      exact_mod_cast this
    calc _≤2/ ((m/24:ℕ)+1:ℝ):=h1
      _≤48/ (m:ℝ):=by rw [div_le_div_iff₀ (by positivity) cp];linarith
  have fQ:0≤∏f∈Y p (m/24),(1-1/o p f):=𝓄 (fun f hf=>by
      have h2:=aH (a2.mp hf).2.1
      have :1/o p f≤1/2:=by rw [div_le_div_iff₀ (aJ f) (by norm_num)];linarith
      linarith)
  have fG:∀B∈SB,∑E∈SE B,1/o p E≤
      192* (m:ℝ)^ ((201/200:ℝ)*𝒝 2-1):=by
    intro B hB
    have eS:=(bs B hB).1
    have fA:=(bs B hB).2.1
    have fB:=(bs B hB).2.2
    let U:=(aI B).biUnion (fun E'=> (an p (a0-E'.natDegree)).filter (aq (m/24)))
    have fK:SE B⊆U:=by
      intro E hE
      obtain ⟨fw,E',fC,fR⟩:=fx B hB E hE
      refine 𝓠.mpr ⟨E',fC,𝒜.mpr ⟨?_,f2 (𝔲 m 24) fw⟩⟩
      exact aM.mpr ⟨fw.1,by omega⟩
    have fH:∑E∈SE B,1/o p E≤
        ∑E'∈aI B,∑E∈ (an p (a0-E'.natDegree)).filter (aq (m/24)),1/o p E:=by
      refine (𝒭 fK (fun E _ _=>div_nonneg zero_le_one (af E))).trans ?_
      have fM:∀s:Finset (ZMod p)[X],∑E∈s.biUnion (fun E'=> (an p (a0-E'.natDegree)).filter (aq (m/24))),1/o p E≤
          ∑E'∈s,∑E∈ (an p (a0-E'.natDegree)).filter (aq (m/24)),1/o p E:=by
        intro s;induction s using 𝕻 with
        | empty=>simp
        | insert a s ha ih=>
          rw [Finset.biUnion_insert,𝔁 ha]
          set A1:=(an p (a0-a.natDegree)).filter (aq (m/24))
          set A2:=s.biUnion (fun E'=> (an p (a0-E'.natDegree)).filter (aq (m/24)))
          have fZ:=Finset.sum_union_inter (s₁:=A1) (s₂:=A2) (f:=fun E=>1/o p E)
          have fY:0≤∑E∈A1∩A2,1/o p E:=𝒿 (fun E _=>div_nonneg zero_le_one (af E))
          linarith
      exact fM (aI B)
    have fD:∀E'∈aI B,
        ∑E∈ (an p (a0-E'.natDegree)).filter (aq (m/24)),1/o p E≤96/ (m:ℝ):=by
      intro E' fL
      have fS:E'.natDegree≤K_deg:=
        (𝒷 ((aV eS.1).mp fL).2 eS.1.ne_zero).trans fA
      set j:=a0-E'.natDegree
      have fF:2*v* (m/24)≤j:=by omega
      have fy:∑E∈ (an p j).filter (aq (m/24)),1/o p E=
          (((an p j).filter (aq (m/24))).card:ℝ)/ (p:ℝ)^j:=by
        have hconst:∑E∈ (an p j).filter (aq (m/24)),1/o p E=
            ∑_E∈ (an p j).filter (aq (m/24)),(1/ (p:ℝ)^j):=𝒠 rfl (fun E hE=>by
            rw [o,(aM.mp (𝒜.mp hE).1).2])
        rw [hconst,𝒼,nsmul_eq_mul,mul_one_div]
      rw [fy]
      have fX:=dQ hv fF
      have fI:2* (48/ (m:ℝ))=96/ (m:ℝ):=by ring
      linarith
    calc ∑E∈SE B,1/o p E
        ≤∑_E'∈aI B,(96/ (m:ℝ)):=fH.trans (𝒥 fD)
      _=((aI B).card:ℝ)* (96/ (m:ℝ)):=by rw [𝒼,nsmul_eq_mul]
      _=(ai B:ℝ)* (96/ (m:ℝ)):=by rw [bT eS.1]
      _≤ (2* (m:ℝ)^ ((201/200:ℝ)*𝒝 2))* (96/ (m:ℝ)):=
          mul_le_mul_of_nonneg_right fB (by positivity)
      _=192* (m:ℝ)^ ((201/200:ℝ)*𝒝 2-1):=by
          rw [ĺ cp,𝔂];ring
  have fJ:∑x∈SB.sigma SE,1/o p (x.1*x.2)≤
      (𝒞 3* (m:ℝ))* (192* (m:ℝ)^ ((201/200:ℝ)*𝒝 2-1)):=by
    rw [𝕣]
    have fE:∑B∈SB,∑E∈SE B,1/o p (B*E)=
        ∑B∈SB,(1/o p B)*∑E∈SE B,1/o p E:=by
      apply 𝒠 rfl;intro B hB
      rw [𝒪]
      apply 𝒠 rfl;intro E hE
      rw [bh (bs B hB).1.1.ne_zero (fx B hB E hE).1.1.ne_zero,one_div_mul_one_div]
    rw [fE]
    calc ∑B∈SB,(1/o p B)*∑E∈SE B,1/o p E
        ≤∑B∈SB,(1/o p B)* (192* (m:ℝ)^ ((201/200:ℝ)*𝒝 2-1)):=𝒥 (fun B hB=>mul_le_mul_of_nonneg_left (fG B hB) (div_nonneg zero_le_one (af B)))
      _=(∑B∈SB,1/o p B)* (192* (m:ℝ)^ ((201/200:ℝ)*𝒝 2-1)):=
          (𝕓 _ _ _).symm
      _≤ (𝒞 3* (m:ℝ))* (192* (m:ℝ)^ ((201/200:ℝ)*𝒝 2-1)):=
          mul_le_mul_of_nonneg_right (dV fv SB (fun B hB=> (bs B hB).1)) (by positivity)
  have hconst: (96:ℝ)*192*𝒞 3≤𝒞 13:=by
    have fN: (2.71:ℝ)<𝒞 1:=lt_trans (by norm_num) 𝕛
    have fU:𝒞 10=(𝒞 1)^10:=by rw [←𝒯];norm_num
    have hpow: (2.71:ℝ)^10< (𝒞 1)^10:=pow_lt_pow_left₀ fN (by norm_num) (by norm_num)
    have fT: (96:ℝ)*192< (2.71:ℝ)^10:=by norm_num
    have fW:𝒞 10*𝒞 3=𝒞 13:=by rw [←𝓒];norm_num
    nlinarith [𝒺 3]
  have fI:2* (48/ (m:ℝ))=96/ (m:ℝ):=by ring
  calc (2*∏f∈Y p (m/24),(1-1/o p f))* (∑x∈SB.sigma SE,1/o p (x.1*x.2))
      ≤ (96/ (m:ℝ))* ((𝒞 3* (m:ℝ))* (192* (m:ℝ)^ ((201/200:ℝ)*𝒝 2-1))):=
        mul_le_mul (by linarith) fJ (𝒿 (fun _ _=>div_nonneg zero_le_one (af _))) (by positivity)
    _=((96:ℝ)*192*𝒞 3)* (m:ℝ)^ ((201/200:ℝ)*𝒝 2-1):=by
        field_simp
    _≤𝒞 13* (m:ℝ)^ ((201/200:ℝ)*𝒝 2-1):=
        mul_le_mul_of_nonneg_right hconst (𝒩 cp.le _)
lemma df {M n m_min m_max m k K_tot:ℕ}
    (hM:1≤M) (hn:1≤n) (gH:200≤ m) (gJ:m_min≤ m) (gI:m≤ m_max)
    (fw:Fin 4→ℕ)
    (gG:∀i,⌊8* (m:ℝ)*𝒝 (2* (m:ℝ))⌋₊+
      2* ⌈(3:ℝ)/2+2*𝒝 ((max 11 (m/24):ℕ):ℝ)⌉₊* (m/24)≤fw i)
    (gF:∀i,fw i≤k)
    (hu:k+ ⌊8* (m:ℝ)*𝒝 (2* (m:ℝ))⌋₊+
      2* ⌈(3:ℝ)/2+2*𝒝 ((max 11 (m/24):ℕ):ℝ)⌉₊* (m/24)≤K_tot):
    W M n (fun a=>aA (M:=M) (n:=n) m_min m_max a∧
        ∀i:Fin 4,∃E: (ZMod (p4 i))[X],E.Monic∧E.coeff 0≠0∧E.natDegree=fw i∧E∣O (p4 i) a)≤
      (𝒞 13* (m:ℝ)^ ((201/200:ℝ)*𝒝 2-1))^4+
      ((2^12:ℝ)* (m:ℝ)^5)^4*a8 M n K_tot:=by
  set K_deg:=⌊8* (m:ℝ)*𝒝 (2* (m:ℝ))⌋₊
  set v:=⌈(3:ℝ)/2+2*𝒝 ((max 11 (m/24):ℕ):ℝ)⌉₊
  have fR:1≤ m:=by omega
  have fP: (0:ℝ)< m:=𝒾.mpr fR
  have fT:∀i:Fin 4,4*∑f∈Y (p4 i) (m/24),1/o (p4 i) f≤ (2*v+1:ℝ):=by
    intro i
    have fW:1≤ m/24:=by omega
    have hsum:=b6 (p4 i) (m/24) fW
    have hr:𝒝 ((m/24:ℕ):ℝ)≤𝒝 ((max 11 (m/24):ℕ):ℝ):=𝓀 (𝒾.mpr fW) (by exact_mod_cast le_max_right 11 (m/24))
    have hO: (3:ℝ)/2+2*𝒝 ((max 11 (m/24):ℕ):ℝ)≤ (v:ℝ):=𝔘 _
    linarith
  let SB (i:Fin 4):Finset (ZMod (p4 i))[X]:=
    (au (p4 i) K_deg).filter (fun B=>
      IsSmooth m B∧
      a1 B< ⌈3* (1+𝒝 (2* (m:ℝ)))⌉₊∧
      (ai B:ℝ)≤2* (m:ℝ)^ ((201/200:ℝ)*𝒝 2))
  let SE (i:Fin 4) (B: (ZMod (p4 i))[X]):Finset (ZMod (p4 i))[X]:=
    (au (p4 i) (fw i)).filter (fun E=>
      aq m E∧E.coeff 0≠0∧∃E'∈aI B,E'.natDegree+E.natDegree=fw i)
  let fy (i:Fin 4):Finset (Σ _: (ZMod (p4 i))[X],(ZMod (p4 i))[X]):=(SB i).sigma (SE i)
  let C:Finset ((i:Fin 4)→Σ _: (ZMod (p4 i))[X],(ZMod (p4 i))[X]):=𝒢 fy
  have gs:∀a∈a5 M n,
      (aA (M:=M) (n:=n) m_min m_max a∧
        ∀i:Fin 4,∃E: (ZMod (p4 i))[X],E.Monic∧E.coeff 0≠0∧E.natDegree=fw i∧E∣O (p4 i) a)→
      ∃x∈C,∀i:Fin 4,(x i).1* (x i).2∣O (p4 i) a∧
        ∀f∈Y (p4 i) (m/24),¬ ((x i).1* (x i).2*f∣O (p4 i) a):=by
    intro a _ ⟨gE,hex⟩
    choose E fK gQ gD fS using hex
    let x: (i:Fin 4)→Σ _: (ZMod (p4 i))[X],(ZMod (p4 i))[X]:=
      fun i=> ⟨Z m (O (p4 i) a),ak m (E i)⟩
    refine ⟨x,𝒣.mpr (fun i=> ?_),fun i=> ?_⟩
    · obtain ⟨gu,gL,gy⟩:=gE i m gJ gI
      have fQ: (Z m (O (p4 i) a)).natDegree≤K_deg:=𝖉 gu
      have gq:Z m (O (p4 i) a)∈SB i:=
        𝒜.mpr ⟨aL.mpr ⟨ay m _,fQ⟩,
          c3 m _,gL,gy⟩
      have fO:=b5 m (fK i)
      have gh:Z m (E i)∣Z m (O (p4 i) a):=
        dy (fK i) (ba (p4 i) a) (fS i)
      have gj:Z m (E i)∈aI (Z m (O (p4 i) a)):=
        (aV (ay m _)).mpr ⟨ay m _,gh⟩
      have gd: (Z m (E i)).natDegree+ (ak m (E i)).natDegree=fw i:=by
        rw [←𝒲 (ay m _).ne_zero (bg m _).ne_zero,
          fO,gD i]
      have gg: (ak m (E i)).coeff 0≠0:=
        dB (gQ i) ⟨Z m (E i),by rw [mul_comm,fO]⟩
      have ga:ak m (E i)∈SE i (Z m (O (p4 i) a)):=
        𝒜.mpr ⟨aL.mpr ⟨bg m _,by omega⟩,
          c7 m _,gg,Z m (E i),gj,gd⟩
      exact 𝓜.mpr ⟨gq,ga⟩
    · have fZ:=ba (p4 i) a
      have fN:=b5 m fZ
      have g8:ak m (E i)∣ak m (O (p4 i) a):=
        dH (fK i) fZ (fS i)
      constructor
      · rw [←fN]
        exact mul_dvd_mul_left _ g8
      · intro f hf fU
        rw [←fN,mul_assoc,mul_dvd_mul_iff_left (ay m _).ne_zero] at fU
        have gv:f∣ak m (O (p4 i) a):=(dvd_mul_left _ _).trans fU
        have gW:f∈Y (p4 i) m:=by
          rcases a2.mp hf with ⟨h1,h2,h3,h4,h5⟩
          exact a2.mpr ⟨h1,h2,h3.trans (𝔲 m 24),h4,h5⟩
        exact (bR (bg m _)).mp (c7 m _) f gW gv
  let fG:Finset ((i:Fin 4)→Finset (ZMod (p4 i))[X]):=𝒢 (fun i:Fin 4=> (Y (p4 i) (m/24)).powerset.filter (fun s=>s.card≤2*v))
  have hC:W M n (fun a=>aA (M:=M) (n:=n) m_min m_max a∧
        ∀i:Fin 4,∃E: (ZMod (p4 i))[X],E.Monic∧E.coeff 0≠0∧E.natDegree=fw i∧E∣O (p4 i) a)≤
      (∑x∈C,(16/∏i,o (p4 i) ((x i).1* (x i).2))*
        (∏i,∏f∈Y (p4 i) (m/24),(1-1/o (p4 i) f)))+
      (∑x∈C,∑S∈fG,
        |W M n (fun a=>∀i,(x i).1* (x i).2* (∏f∈S i,f)∣O (p4 i) a)-
          1/∏i,o (p4 i) ((x i).1* (x i).2*∏f∈S i,f)|):=by
    rw [←𝓇]
    calc _≤∑x∈C,W M n (fun a=>∀i:Fin 4,(x i).1* (x i).2∣O (p4 i) a∧
              ∀f∈Y (p4 i) (m/24),¬ ((x i).1* (x i).2*f∣O (p4 i) a)):=
            (aZ M n gs).trans (aT M n C _)
      _≤_:=𝒥 (fun x hx=>by
            have h0:∀i:Fin 4,((x i).1* (x i).2).Monic:=fun i=>by
              have eS:=𝓜.mp (𝒣.mp hx i)
              exact (𝒜.mp eS.1).2.1.1.mul (𝒜.mp eS.2).2.1.1
            exact eV hM hn h0 (fun i=>Y (p4 i) (m/24)) (fun _=>𝕱) fT)
  have hK:∑x∈C,(16/∏i,o (p4 i) ((x i).1* (x i).2))*
        (∏i,∏f∈Y (p4 i) (m/24),(1-1/o (p4 i) f))≤
      (𝒞 13* (m:ℝ)^ ((201/200:ℝ)*𝒝 2-1))^4:=by
    have gl:∑x∈C,(16/∏i,o (p4 i) ((x i).1* (x i).2))*
          (∏i,∏f∈Y (p4 i) (m/24),(1-1/o (p4 i) f))=
        ∏i:Fin 4,((2*∏f∈Y (p4 i) (m/24),(1-1/o (p4 i) f))*
          ∑y∈fy i,1/o (p4 i) (y.1*y.2)):=by
      rw [𝓰,𝓰,𝓑,𝓅,𝓈]
      rw [𝔥 fy (fun i y=>1/o (p4 i) (y.1*y.2))]
      have gZ: (2:ℝ)^4=16:=by norm_num
      rw [gZ,𝒪]
      apply 𝒠 rfl;intro x _
      rw [𝔎,𝔟]
      ring
    rw [gl]
    have gm:∀i:Fin 4,
        (2*∏f∈Y (p4 i) (m/24),(1-1/o (p4 i) f))*
          (∑y∈fy i,1/o (p4 i) (y.1*y.2))≤𝒞 13* (m:ℝ)^ ((201/200:ℝ)*𝒝 2-1):=by
      intro i
      exact dr gH (fT i) (gG i) (SB i)
        (fun B hB=> ⟨(𝒜.mp hB).2.1,(aL.mp (𝒜.mp hB).1).2,
          (𝒜.mp hB).2.2.2⟩)
        (SE i) (fun B _ E hE=> ⟨(𝒜.mp hE).2.1,(𝒜.mp hE).2.2.2⟩)
    calc ∏i:Fin 4,((2*∏f∈Y (p4 i) (m/24),(1-1/o (p4 i) f))*
            ∑y∈fy i,1/o (p4 i) (y.1*y.2))
        ≤∏_i:Fin 4,(𝒞 13* (m:ℝ)^ ((201/200:ℝ)*𝒝 2-1)):=𝓃 (fun i _=>mul_nonneg
            (mul_nonneg (by norm_num) (𝓄 (fun f hf=>by
              have h2:=aH (a2.mp hf).2.1
              have :1/o (p4 i) f≤1/2:=by rw [div_le_div_iff₀ (aJ f) (by norm_num)];linarith
              linarith)))
            (𝒿 (fun _ _=>div_nonneg zero_le_one (af _))))
            (fun i _=>gm i)
      _=(𝒞 13* (m:ℝ)^ ((201/200:ℝ)*𝒝 2-1))^4:=by
          rw [𝓑,𝓅,𝓈]
  have hR:∑x∈C,∑S∈fG,
        |W M n (fun a=>∀i,(x i).1* (x i).2* (∏f∈S i,f)∣O (p4 i) a)-
          1/∏i,o (p4 i) ((x i).1* (x i).2*∏f∈S i,f)| ≤
      ((2^12:ℝ)* (m:ℝ)^5)^4*a8 M n K_tot:=by
    let P:=C×ˢ fG
    let a0: (((i:Fin 4)→Σ _: (ZMod (p4 i))[X],(ZMod (p4 i))[X])×
        ((i:Fin 4)→Finset (ZMod (p4 i))[X]))→ ((i:Fin 4)→ (ZMod (p4 i))[X]):=
      fun z i=> (z.1 i).1* (z.1 i).2*∏f∈z.2 i,f
    rw [←𝔄]
    have gw:∑z∈P, |W M n (fun a=>∀i,a0 z i∣O (p4 i) a)-1/∏i,o (p4 i) (a0 z i)| =
        ∑D∈P.image a0,((P.filter (fun z=>a0 z=D)).card:ℝ)*
          |W M n (fun a=>∀i,D i∣O (p4 i) a)-1/∏i,o (p4 i) (D i)| :=by
      rw [←𝔺 (g:=a0) (fun z hz=>𝔱 a0 hz)]
      apply 𝒠 rfl;intro D _
      calc ∑z∈P.filter (fun z=>a0 z=D),
              |W M n (fun a=>∀i,a0 z i∣O (p4 i) a)-1/∏i,o (p4 i) (a0 z i)|
          =∑_z∈P.filter (fun z=>a0 z=D),
              |W M n (fun a=>∀i,D i∣O (p4 i) a)-1/∏i,o (p4 i) (D i)| :=𝒠 rfl (fun z hz=>by rw [(𝒜.mp hz).2])
        _=_:=by rw [𝒼,nsmul_eq_mul]
    change ∑z∈P, |W M n (fun a=>∀i,a0 z i∣O (p4 i) a)-1/∏i,o (p4 i) (a0 z i)| ≤_
    rw [gw]
    have g7:∀D∈P.image a0,
        ((P.filter (fun z=>a0 z=D)).card:ℝ)≤ ((2^12:ℝ)* (m:ℝ)^5)^4:=by
      intro D hD
      rcases 𝒳.mp hD with ⟨z0,g5,rfl⟩
      let fv (i:Fin 4):Finset ((ZMod (p4 i))[X]×Finset (ZMod (p4 i))[X]):=
        ((SB i)×ˢ ((Y (p4 i) (m/24)).powerset.filter (fun s=>s.card≤2*v))).filter
          (fun bs=>bs.1* (∏f∈bs.2,f)=Z m (a0 z0 i))
      let proj: (((i:Fin 4)→Σ _: (ZMod (p4 i))[X],(ZMod (p4 i))[X])×
          ((i:Fin 4)→Finset (ZMod (p4 i))[X]))→
          ((i:Fin 4)→ (ZMod (p4 i))[X]×Finset (ZMod (p4 i))[X]):=
        fun z i=> ((z.1 i).1,z.2 i)
      have fA:∀z∈P,∀i:Fin 4,
          Z m (a0 z i)=(z.1 i).1*∏f∈z.2 i,f∧
          ak m (a0 z i)=(z.1 i).2:=by
        intro z hz i
        have fx:=𝒱.mp hz
        have eS:=𝓜.mp (𝒣.mp fx.1 i)
        have fJ:IsSmooth m (z.1 i).1:=(𝒜.mp eS.1).2.1
        have h6:aq m (z.1 i).2:=(𝒜.mp eS.2).2.1
        have cp:z.2 i⊆Y (p4 i) (m/24):=
          𝒧.mp (𝒜.mp (𝒣.mp fx.2 i)).1
        have fL:IsSmooth m (∏f∈z.2 i,f):=by
          have fE: (∏f∈z.2 i,f).Monic:=
            monic_prod_of_monic _ _ (fun f hf=> (a2.mp (cp hf)).1)
          refine ⟨fE,fun f hf=> ?_⟩
          have fM:UniqueFactorizationMonoid.normalizedFactors (∏g∈z.2 i,g)=(z.2 i).val:=by
            rw [𝔞,𝕟]
            exact aR _ (fun g hg=>
              ⟨(a2.mp (cp hg)).1,(a2.mp (cp hg)).2.2.2.1⟩)
          rw [fM] at hf
          exact ⟨(a2.mp (cp hf)).2.2.2.2,(a2.mp (cp hf)).2.2.1.trans (𝔲 m 24)⟩
        have gP:IsSmooth m ((z.1 i).1*∏f∈z.2 i,f):=by
          refine ⟨fJ.1.mul fL.1,fun f hf=> ?_⟩
          rw [aF fJ.1 fL.1,𝔹] at hf
          rcases hf with h1 | h2
          · exact fJ.2 f h1
          · exact fL.2 f h2
        have fI:a0 z i=((z.1 i).1*∏f∈z.2 i,f)* (z.1 i).2:=by
          dsimp only [a0];ring
        rw [fI]
        exact da gP h6
      have gK:∀z∈P.filter (fun z=>a0 z=a0 z0),proj z∈𝒢 fv:=by
        intro z hz
        rcases 𝒜.mp hz with ⟨g6,gY⟩
        rw [𝒣]
        intro i
        have fx:=𝒱.mp g6
        have eS:=𝓜.mp (𝒣.mp fx.1 i)
        refine 𝒜.mpr ⟨𝒱.mpr ⟨eS.1,𝒣.mp fx.2 i⟩, ?_⟩
        have h1:=(fA z g6 i).1
        rw [gY] at h1
        exact h1.symm
      have hinj:𝕼 proj (P.filter (fun z=>a0 z=a0 z0)):=by
        intro fC gM fD gN g0
        rcases 𝒜.mp gM with ⟨gz,gn⟩
        rcases 𝒜.mp gN with ⟨gA,gp⟩
        have h1:∀i,(fC.1 i).1=(fD.1 i).1:=fun i=>congr_arg Prod.fst (congr_fun g0 i)
        have hS:fC.2=fD.2:=funext (fun i=>congr_arg Prod.snd (congr_fun g0 i))
        have h2:∀i,(fC.1 i).2=(fD.1 i).2:=fun i=>by
          have g3:=(fA fC gz i).2
          have g4:=(fA fD gA i).2
          rw [gn] at g3;rw [gp] at g4
          exact g3.symm.trans g4
        refine Prod.ext (funext (fun i=> ?_)) hS
        exact Sigma.ext (h1 i) (heq_of_eq (h2 i))
      have gb: (P.filter (fun z=>a0 z=a0 z0)).card≤∏i:Fin 4,(fv i).card:=by
        calc (P.filter (fun z=>a0 z=a0 z0)).card
            ≤ (𝒢 fv).card:=𝕌 proj gK hinj
          _=∏i:Fin 4,(fv i).card:=𝓸 fv
      have g9:∀i:Fin 4,((fv i).card:ℝ)≤ (2^12:ℝ)* (m:ℝ)^5:=by
        intro i
        have gr: (fv i).card≤2^a1 (Z m (a0 z0 i)):=by
          apply cw _ (ay m _)
          intro bs h7
          rcases 𝒜.mp h7 with ⟨gV,gU⟩
          have g2:=𝒱.mp gV
          have cp:=𝒧.mp (𝒜.mp g2.2).1
          exact ⟨(𝒜.mp g2.1).2.1.1,
            fun f hf=> ⟨(a2.mp (cp hf)).1,(a2.mp (cp hf)).2.2.2.1⟩,
            gU⟩
        have fY:=𝒱.mp g5
        have fX:=𝓜.mp (𝒣.mp fY.1 i)
        have gO: (z0.1 i).1.Monic:=(𝒜.mp fX.1).2.1.1
        have hF:a1 (z0.1 i).1< ⌈3* (1+𝒝 (2* (m:ℝ)))⌉₊:=(𝒜.mp fX.1).2.2.1
        have gT:=𝒜.mp (𝒣.mp fY.2 i)
        have fF:=𝒧.mp gT.1
        have gR: (∏f∈z0.2 i,f).Monic:=
          monic_prod_of_monic _ _ (fun f hf=> (a2.mp (fF hf)).1)
        have hA:a1 (∏f∈z0.2 i,f)≤ (z0.2 i).card:=by
          unfold a1
          have fM:UniqueFactorizationMonoid.normalizedFactors (∏f∈z0.2 i,f)=(z0.2 i).val:=by
            rw [𝔞,𝕟]
            exact aR _ (fun f hf=>
              ⟨(a2.mp (fF hf)).1,(a2.mp (fF hf)).2.2.2.1⟩)
          rw [fM];exact 𝕖 _
        have gx:a1 (Z m (a0 z0 i))≤
            ⌈3* (1+𝒝 (2* (m:ℝ)))⌉₊+2*v:=by
          rw [(fA z0 g5 i).1]
          have h1:=bD gO gR
          omega
        have hl:0≤𝒝 m:=𝓼 (by exact_mod_cast fR)
        have hN:𝒝 2<0.7:=lt_trans 𝔳 (by norm_num)
        have hv:𝒝 (2* (m:ℝ))=𝒝 2+𝒝 m:=
          Real.log_mul (by norm_num) fP.ne'
        have h9:0≤𝒝 ((max 11 (m/24):ℕ):ℝ):=𝓼 (by exact_mod_cast (le_trans (by omega :1≤11) (le_max_left 11 (m/24))))
        have hh:𝒝 ((max 11 (m/24):ℕ):ℝ)≤𝒝 m:=𝓀 (by exact_mod_cast (lt_of_lt_of_le (by omega :0<11) (le_max_left 11 _)))
            (by exact_mod_cast (max_le (by omega) (by omega):max 11 (m/24)≤ m))
        have hJ: (⌈3* (1+𝒝 (2* (m:ℝ)))⌉₊:ℝ)<3* (1+𝒝 (2* (m:ℝ)))+1:=𝓮 (by linarith [𝔝 (by norm_num : (1:ℝ)<2)])
        have hQ: (v:ℝ)<3/2+2*𝒝 ((max 11 (m/24):ℕ):ℝ)+1:=𝓮 (by linarith)
        have ho: (a1 (Z m (a0 z0 i)):ℝ)≤7*𝒝 m+12:=by
          have h1: (a1 (Z m (a0 z0 i)):ℝ)≤
              (⌈3* (1+𝒝 (2* (m:ℝ)))⌉₊:ℝ)+2* (v:ℝ):=by exact_mod_cast gx
          linarith
        have gB: (2:ℝ)^a1 (Z m (a0 z0 i))≤ (2^12:ℝ)* (m:ℝ)^5:=by
          have fI: (2:ℝ)^a1 (Z m (a0 z0 i))=𝒞 ((a1 (Z m (a0 z0 i)):ℝ)*𝒝 2):=by
            rw [𝒯,𝓉 (by norm_num)]
          have gX: (2^12:ℝ)* (m:ℝ)^5=𝒞 (12*𝒝 2+5*𝒝 m):=by
            rw [𝓒,show (12:ℝ)*𝒝 2=((12:ℕ):ℝ)*𝒝 2 by norm_num,
              show (5:ℝ)*𝒝 m=((5:ℕ):ℝ)*𝒝 m by norm_num,𝒯,𝒯,𝓉 (by norm_num),𝓉 fP]
          rw [fI,gX]
          apply 𝓋.mpr
          nlinarith [𝔝 (by norm_num : (1:ℝ)<2)]
        have h8: ((fv i).card:ℝ)≤ (2:ℝ)^a1 (Z m (a0 z0 i)):=by exact_mod_cast gr
        exact h8.trans gB
      calc ((P.filter (fun z=>a0 z=a0 z0)).card:ℝ)
          ≤∏i:Fin 4,((fv i).card:ℝ):=by
            have h1: ((P.filter (fun z=>a0 z=a0 z0)).card:ℝ)≤ ((∏i:Fin 4,(fv i).card:ℕ):ℝ):=by
              exact_mod_cast gb
            rwa [𝕧] at h1
        _≤∏_i:Fin 4,((2^12:ℝ)* (m:ℝ)^5):=𝓃 (fun i _=>𝒨 _) (fun i _=>g9 i)
        _=((2^12:ℝ)* (m:ℝ)^5)^4:=by
            rw [𝓑,𝓅,𝓈]
    have gk:∀D∈P.image a0,∀i:Fin 4,(D i).Monic∧ (D i).natDegree≤K_tot∧ (D i).coeff 0≠0:=by
      intro D hD i
      rcases 𝒳.mp hD with ⟨z,hz,rfl⟩
      have fx:=𝒱.mp hz
      have eS:=𝓜.mp (𝒣.mp fx.1 i)
      have fB:IsSmooth m (z.1 i).1:=(𝒜.mp eS.1).2.1
      have fQ: (z.1 i).1.natDegree≤K_deg:=(aL.mp (𝒜.mp eS.1).1).2
      have fH:aq m (z.1 i).2:=(𝒜.mp eS.2).2.1
      have gC: (z.1 i).2.coeff 0≠0:=(𝒜.mp eS.2).2.2.1
      have ht: (z.1 i).2.natDegree≤fw i:=(aL.mp (𝒜.mp eS.2).1).2
      have g1:=𝒜.mp (𝒣.mp fx.2 i)
      have cp:=𝒧.mp g1.1
      have fE: (∏f∈z.2 i,f).Monic:=monic_prod_of_monic _ _ (fun f hf=> (a2.mp (cp hf)).1)
      have gS: (∏f∈z.2 i,f).coeff 0≠0:=by
        have gf: (∏f∈z.2 i,f).coeff 0=∏f∈z.2 i,f.coeff 0:=by
          induction (z.2 i) using 𝔿 with
          | empty=>simp
          | cons a s ha ih=>rw [𝔒,𝔒,𝓊,ih]
        rw [gf]
        exact 𝓿.mpr (fun f hf=> (a2.mp (cp hf)).2.2.2.2)
      have hH: (∏f∈z.2 i,f).natDegree≤2*v* (m/24):=by
        rw [𝔅 _ _ (fun f hf=> (a2.mp (cp hf)).1.ne_zero)]
        calc ∑f∈z.2 i,f.natDegree
            ≤∑_f∈z.2 i,(m/24):=𝒥 (fun f hf=> (a2.mp (cp hf)).2.2.1)
          _=(z.2 i).card* (m/24):=by simp
          _≤2*v* (m/24):=𝔙 _ g1.2
      refine ⟨(fB.1.mul fH.1).mul fE, ?_, ?_⟩
      · dsimp only [a0]
        rw [𝒲 (fB.1.mul fH.1).ne_zero fE.ne_zero,𝒲 fB.1.ne_zero fH.1.ne_zero]
        have :=gF i
        omega
      · dsimp only [a0]
        rw [𝓊,𝓊]
        exact mul_ne_zero (mul_ne_zero (bn fB) gC) gS
    calc ∑D∈P.image a0,((P.filter (fun z=>a0 z=D)).card:ℝ)*
            |W M n (fun a=>∀i,D i∣O (p4 i) a)-1/∏i,o (p4 i) (D i)|
        ≤∑D∈P.image a0,(((2^12:ℝ)* (m:ℝ)^5)^4)*
            |W M n (fun a=>∀i,D i∣O (p4 i) a)-1/∏i,o (p4 i) (D i)| :=𝒥 (fun D hD=>mul_le_mul_of_nonneg_right (g7 D hD) (abs_nonneg _))
      _=(((2^12:ℝ)* (m:ℝ)^5)^4)*
            ∑D∈P.image a0, |W M n (fun a=>∀i,D i∣O (p4 i) a)-1/∏i,o (p4 i) (D i)| :=
          (𝒪 _ _ _).symm
      _≤ (((2^12:ℝ)* (m:ℝ)^5)^4)*a8 M n K_tot:=
          mul_le_mul_of_nonneg_left (cv M n K_tot (P.image a0) gk) (by positivity)
  linarith
lemma de {p:ℕ} [Fact p.Prime] (g: (ZMod p)[X]) (hg:g.Monic):
    ∃ (r:ℕ) (E: (ZMod p)[X]),E.Monic∧E.coeff 0≠0∧g=X^r*E:=by
  induction hd:g.natDegree using Nat.strong_induction_on generalizing g with
  | h d ih=>
    by_cases h0:g.coeff 0=0
    · have cp: (X: (ZMod p)[X])∣g:=Ā.mpr h0
      rcases cp with ⟨q,hq⟩
      have bs:q.Monic:=by
        have a0:=hg.leadingCoeff
        rw [hq,𝓍,𝔪.leadingCoeff,one_mul] at a0
        exact a0
      have eS:q.natDegree<d:=by
        have h1:g.natDegree=1+q.natDegree:=by
          rw [hq,𝒲 𝔪.ne_zero bs.ne_zero,𝖗]
        omega
      obtain ⟨r,E,fx,fv,fw⟩:=ih q.natDegree eS q bs rfl
      refine ⟨r+1,E,fx,fv, ?_⟩
      rw [hq,fw,pow_succ',mul_assoc]
    · exact ⟨0,g,hg,h0,by simp⟩
lemma br {ε:ℝ} (hε:0<ε) (A:ℝ):
    ∀ᶠ n:ℕ in 𝓺,A*𝒝 (n:ℝ)≤ (n:ℝ)^ε:=by
  have h0:𝕵 (fun x:ℝ=>𝒝 x/x^ε) 𝓺 (nhds 0):=
    (isLittleO_log_rpow_atTop hε).tendsto_div_nhds_zero
  have cp:𝕵 (fun n:ℕ=>𝒝 (n:ℝ)/ (n:ℝ)^ε) 𝓺 (nhds 0):=
    h0.comp tendsto_natCast_atTop_atTop
  have hmul:𝕵 (fun n:ℕ=>A* (𝒝 (n:ℝ)/ (n:ℝ)^ε)) 𝓺 (nhds 0):=by
    simpa using cp.const_mul A
  filter_upwards [hmul.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),𝓥 (1:ℕ)] with n hn eS
  have bs: (0:ℝ)<n:=𝒾.mpr eS
  have a0: (0:ℝ)< (n:ℝ)^ε:=𝓌 bs ε
  have h1:A*𝒝 (n:ℝ)/ (n:ℝ)^ε<1:=by
    rwa [←mul_div_assoc] at hn
  exact ((div_lt_one a0).mp h1).le
lemma aO {a b:ℝ} (hab:a<b) (A:ℝ):
    ∀ᶠ n:ℕ in 𝓺,A* (n:ℝ)^a≤ (n:ℝ)^b:=by
  have cp:0<b-a:=by linarith
  have h0:𝕵 (fun n:ℕ=>A* (n:ℝ)^ (-(b-a))) 𝓺 (nhds 0):=by
    have h:=(tendsto_rpow_neg_atTop cp).comp tendsto_natCast_atTop_atTop
    simpa using h.const_mul A
  filter_upwards [h0.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),𝓥 (1:ℕ)] with n hn fv
  have a0: (0:ℝ)<n:=𝒾.mpr fv
  have bs: (0:ℝ)< (n:ℝ)^b:=𝓌 a0 b
  have eS:A* (n:ℝ)^a=(A* (n:ℝ)^ (-(b-a)))* (n:ℝ)^b:=by
    rw [mul_assoc,←𝓓 a0];congr 2;ring
  rw [eS]
  calc (A* (n:ℝ)^ (-(b-a)))* (n:ℝ)^b≤1* (n:ℝ)^b:=
        mul_le_mul_of_nonneg_right hn.le bs.le
    _=(n:ℝ)^b:=one_mul _
lemma bW {ε:ℝ} (hε:0<ε) (A:ℝ):
    ∀ᶠ n:ℕ in 𝓺,A≤ (n:ℝ)^ε:=by
  filter_upwards [aO (a:=0) (b:=ε) hε A,𝓥 (1:ℕ)] with n hn _
  simpa using hn
lemma bq:∀ᶠ n:ℕ in 𝓺,(5:ℝ)≤𝒝 n:=by
  filter_upwards [𝓥 (200:ℕ)] with n hn
  have he:𝒞 1<2.72:=lt_trans 𝓬 (by norm_num)
  have h5:𝒞 5=(𝒞 1)^5:=by rw [←𝒯];norm_num
  have hpow: (𝒞 1)^5< (2.72:ℝ)^5:=pow_lt_pow_left₀ he (𝒺 1).le (by norm_num)
  have bs: (2.72:ℝ)^5<200:=by norm_num
  have a0:𝒞 5≤ (n:ℝ):=by
    have : (200:ℝ)≤n:=by exact_mod_cast hn
    linarith
  calc (5:ℝ)=𝒝 (𝒞 5):=(𝔩 5).symm
    _≤𝒝 n:=𝓀 (𝒺 5) a0
end cu
open scoped BigOperators Classical
open Polynomial
namespace d2
open cu
lemma cB (fv:ℕ):
    ∀ᶠ n:ℕ in 𝓺,
      let K_tot:=⌊(1/2:ℝ)* (n:ℝ)+ (n:ℝ)^ (88/100:ℝ)⌋₊
      let m_min:=⌊(n:ℝ)^ (1/20:ℝ)⌋₊
      let m_max:=⌊(1/2:ℝ)* (n:ℝ)/ (20*𝒝 n)⌋₊
      let bs:=⌊(1/2:ℝ)* (n:ℝ)/2⌋₊
      let ν:=⌈10*𝒝 n⌉₊
      fv≤n∧100≤n∧ (5:ℝ)≤𝒝 n∧
      200≤ m_min∧m_min≤ m_max∧ (m_max:ℝ)≤ (n:ℝ)/2∧
      4*𝒝 (2* (m_max:ℝ))* (2* (m_max:ℝ))≤ (bs:ℝ)∧
      bs+2* ⌈(3:ℝ)/2+2*𝒝 ((max 11 (2*m_max/24):ℕ):ℝ)⌉₊* (2*m_max/24)≤K_tot∧
      (n:ℝ)^ (1/20:ℝ)+1≤ (n:ℝ)^ (88/1000:ℝ)/ (20*𝒝 n)∧
      (n:ℝ)^ (88/100:ℝ)≤ (1/2:ℝ)* (n:ℝ)∧
      (ν:ℝ)≤ (1/2:ℝ)* (n:ℝ)^ (1/10:ℝ):=by
  have h1:=𝓥 (max fv 200)
  have h2:=bW (ε:=1/20) (by norm_num) 201
  have h3:=br (ε:=1/100) (by norm_num) 1
  have h4:=aO (a:=1/20) (b:=99/100) (by norm_num) 80
  have h5:=bW (ε:=1) (by norm_num) 20
  have h6:=aO (a:=1/20) (b:=78/1000) (by norm_num) 40
  have h7:=aO (a:=88/100) (b:=1) (by norm_num) 2
  have h9:=aO (a:=1/100) (b:=1/10) (by norm_num) 22
  filter_upwards [h1,bq,h2,h3,h4,h5,h6,h7,h9]
    with n hn fO g6 g0 g2 fQ fR fS g8
  set K_tot:=⌊(1/2:ℝ)* (n:ℝ)+ (n:ℝ)^ (88/100:ℝ)⌋₊
  set m_min:=⌊(n:ℝ)^ (1/20:ℝ)⌋₊
  set m_max:=⌊(1/2:ℝ)* (n:ℝ)/ (20*𝒝 n)⌋₊
  set bs:=⌊(1/2:ℝ)* (n:ℝ)/2⌋₊
  set ν:=⌈10*𝒝 n⌉₊
  have fU:fv≤n:=le_trans (le_max_left _ _) hn
  have g4:200≤n:=le_trans (le_max_right _ _) hn
  have a0: (0:ℝ)<n:=by exact_mod_cast (show 0<n by omega)
  have fE: (0:ℝ)<𝒝 n:=by linarith
  have fW:𝒝 n≤ (n:ℝ)^ (1/100:ℝ):=by linarith
  have eS:200≤ m_min:=𝖉 (by linarith)
  have fy: (m_max:ℝ)≤ (1/2:ℝ)* (n:ℝ)/ (20*𝒝 n):=𝔬 (by positivity)
  have fx: (m_max:ℝ)≤ (n:ℝ)/2:=by
    calc (m_max:ℝ)≤ (1/2:ℝ)* (n:ℝ)/ (20*𝒝 n):=fy
      _≤ (1/2:ℝ)* (n:ℝ)/1:=div_le_div₀ (by positivity) le_rfl one_pos (by linarith)
      _=(n:ℝ)/2:=by ring
  have cp:m_min≤ m_max:=by
    apply ă
    have h1:20*𝒝 n≤20* (n:ℝ)^ (1/100:ℝ):=by linarith
    have h2: (n:ℝ)^ (1/20:ℝ)* (20*𝒝 n)≤ (1/2:ℝ)* (n:ℝ):=by
      calc (n:ℝ)^ (1/20:ℝ)* (20*𝒝 n)
          ≤ (n:ℝ)^ (1/20:ℝ)* (20* (n:ℝ)^ (1/100:ℝ)):=
            mul_le_mul_of_nonneg_left h1 (𝒩 a0.le _)
        _=20* ((n:ℝ)^ (1/20:ℝ)* (n:ℝ)^ (1/100:ℝ)):=by ring
        _≤ (1/4:ℝ)* ((n:ℝ)^ (99/100:ℝ)* (n:ℝ)^ (1/100:ℝ)):=by
            have fw:0≤ (n:ℝ)^ (1/100:ℝ):=𝒩 a0.le _
            nlinarith
        _=(1/4:ℝ)* (n:ℝ):=by rw [←𝓓 a0];norm_num
        _≤ (1/2:ℝ)* (n:ℝ):=mul_le_mul_of_nonneg_right (by norm_num) a0.le
    exact (le_div_iff₀ (by positivity)).mpr h2
  have fG:4*𝒝 (2* (m_max:ℝ))* (2* (m_max:ℝ))≤ (bs:ℝ):=by
    have fY: (0:ℝ)< m_max:=by exact_mod_cast (lt_of_lt_of_le (by omega :0<200) (eS.trans cp))
    have fI:𝒝 (2* (m_max:ℝ))≤𝒝 n:=𝓀 (by positivity) (by linarith)
    have fJ:2* (m_max:ℝ)≤ (1/2:ℝ)* (n:ℝ)/ (10*𝒝 n):=by
      calc 2* (m_max:ℝ)≤2* ((1/2:ℝ)* (n:ℝ)/ (20*𝒝 n)):=by linarith
        _=(1/2:ℝ)* (n:ℝ)/ (10*𝒝 n):=by ring
    have g5:4*𝒝 (2* (m_max:ℝ))* (2* (m_max:ℝ))≤ (1/5:ℝ)* (n:ℝ):=by
      calc 4*𝒝 (2* (m_max:ℝ))* (2* (m_max:ℝ))
          ≤4*𝒝 n* ((1/2:ℝ)* (n:ℝ)/ (10*𝒝 n)):=by
            have fw:0≤𝒝 (2* (m_max:ℝ)):=𝓼 (by
              have : (200:ℝ)≤ m_max:=by exact_mod_cast (eS.trans cp)
              linarith)
            have hmul:=mul_le_mul fI fJ (by positivity) fE.le
            linarith
        _=(1/5:ℝ)* (n:ℝ):=by field_simp;norm_num
    have g3: (1/2:ℝ)* (n:ℝ)/2-1< (bs:ℝ):=by linarith [𝔚 ((1/2:ℝ)* (n:ℝ)/2)]
    rw [𝔂] at fQ
    linarith
  have fN:bs+2* ⌈(3:ℝ)/2+2*𝒝 ((max 11 (2*m_max/24):ℕ):ℝ)⌉₊* (2*m_max/24)≤K_tot:=by
    have fD: (⌈(3:ℝ)/2+2*𝒝 ((max 11 (2*m_max/24):ℕ):ℝ)⌉₊:ℝ)≤4*𝒝 n:=by
      have fC: ((max 11 (2*m_max/24):ℕ):ℝ)≤n:=by
        have :max 11 (2*m_max/24)≤n:=max_le (by omega) (by
          have g9:2*m_max≤n:=by exact_mod_cast (show (2*m_max:ℝ)≤n by linarith)
          omega)
        exact_mod_cast this
      have g1:𝒝 ((max 11 (2*m_max/24):ℕ):ℝ)≤𝒝 n:=𝓀 (by exact_mod_cast (lt_of_lt_of_le (by omega :0<11) (le_max_left 11 _))) fC
      have fX:0≤𝒝 ((max 11 (2*m_max/24):ℕ):ℝ):=𝓼 (by exact_mod_cast (le_trans (by omega :1≤11) (le_max_left 11 _)))
      have fT:=𝓮 (show 0≤ (3:ℝ)/2+2*𝒝 ((max 11 (2*m_max/24):ℕ):ℝ) by linarith)
      linarith
    have fH: ((2*m_max/24:ℕ):ℝ)≤ (1/2:ℝ)* (n:ℝ)/ (240*𝒝 n):=by
      have h1: ((2*m_max/24:ℕ):ℝ)≤ (2* (m_max:ℝ))/24:=by
        rw [le_div_iff₀ (by norm_num)]
        exact_mod_cast 𝕔 (2*m_max) 24
      calc ((2*m_max/24:ℕ):ℝ)≤ (2* (m_max:ℝ))/24:=h1
        _≤ (2* ((1/2:ℝ)* (n:ℝ)/ (20*𝒝 n)))/24:=by linarith
        _=(1/2:ℝ)* (n:ℝ)/ (240*𝒝 n):=by ring
    have fM: ((2* ⌈(3:ℝ)/2+2*𝒝 ((max 11 (2*m_max/24):ℕ):ℝ)⌉₊* (2*m_max/24):ℕ):ℝ)≤
        (1/60:ℝ)* (n:ℝ):=by
      have hmul:=mul_le_mul fD fH (𝒨 _) (by positivity)
      have g7:4*𝒝 n* ((1/2:ℝ)* (n:ℝ)/ (240*𝒝 n))=(1/120:ℝ)* (n:ℝ):=by
        field_simp;norm_num
      rw [𝔾,𝔾,𝕝]
      linarith
    have fB: (bs:ℝ)≤ (1/4:ℝ)* (n:ℝ):=by
      have :=𝔬 (show 0≤ (1/2:ℝ)* (n:ℝ)/2 by positivity)
      linarith
    apply 𝖉
    rw [𝕰]
    have fw: (0:ℝ)≤ (n:ℝ)^ (88/100:ℝ):=𝒩 a0.le _
    have fL: (1/4:ℝ)* (n:ℝ)+ (1/60:ℝ)* (n:ℝ)≤ (1/2:ℝ)* (n:ℝ):=by
      have fP: (1/4:ℝ)* (n:ℝ)+ (1/60:ℝ)* (n:ℝ)=(4/15:ℝ)* (n:ℝ):=by ring
      rw [fP]
      exact mul_le_mul_of_nonneg_right (by norm_num) a0.le
    exact (add_le_add fB fM).trans (fL.trans (le_add_of_nonneg_right fw))
  have fA: (n:ℝ)^ (1/20:ℝ)+1≤ (n:ℝ)^ (88/1000:ℝ)/ (20*𝒝 n):=by
    rw [le_div_iff₀ (by positivity)]
    have h1: (n:ℝ)^ (1/20:ℝ)+1≤2* (n:ℝ)^ (1/20:ℝ):=by linarith
    calc ((n:ℝ)^ (1/20:ℝ)+1)* (20*𝒝 n)
        ≤ (2* (n:ℝ)^ (1/20:ℝ))* (20* (n:ℝ)^ (1/100:ℝ)):=
          mul_le_mul h1 (by linarith) (by positivity) (by positivity)
      _=(40* (n:ℝ)^ (1/20:ℝ))* (n:ℝ)^ (1/100:ℝ):=by ring
      _≤ (n:ℝ)^ (78/1000:ℝ)* (n:ℝ)^ (1/100:ℝ):=
          mul_le_mul_of_nonneg_right fR (𝒩 a0.le _)
      _=(n:ℝ)^ (88/1000:ℝ):=by rw [←𝓓 a0];norm_num
  have fK: (n:ℝ)^ (88/100:ℝ)≤ (1/2:ℝ)* (n:ℝ):=by
    rw [𝔂] at fS;linarith
  have fZ: (ν:ℝ)≤11*𝒝 n:=by
    have fT:=𝓮 (show 0≤10*𝒝 n by positivity)
    linarith
  have fF: (ν:ℝ)≤ (1/2:ℝ)* (n:ℝ)^ (1/10:ℝ):=by linarith
  exact ⟨fU,by omega,fO,eS,cp,fx,fG,fN,
    fA,fK,fF⟩
lemma ed:
    ∀ᶠ n:ℕ in 𝓺,
      4* (2/3:ℝ)^ (⌈10*𝒝 n⌉₊-1)≤ (1/4:ℝ)* (n:ℝ)^ (-(1/10000000:ℝ)):=by
  have h1:=𝓥 (200:ℕ)
  have fw:=aO (a:=-(3:ℝ)) (b:=-(1/10000000:ℝ)) (by norm_num) 24
  filter_upwards [h1,bq,fw] with n hn fC fA
  set ν:=⌈10*𝒝 n⌉₊
  have bs: (0:ℝ)<n:=by exact_mod_cast (show 0<n by omega)
  have fB:10*𝒝 n-1≤ ((ν-1:ℕ):ℝ):=by
    have a0:10*𝒝 n≤ (ν:ℝ):=𝔘 _
    have fv:1≤ν:=𝓁.mpr (fun h=>by rw [h,𝔛] at a0;linarith)
    rw [𝕘 fv,ę];linarith
  have fy: (1/3:ℝ)≤𝒝 (3/2:ℝ):=by
    have a0:=𝓚 (show (0:ℝ)<2/3 by norm_num)
    have fD:-𝒝 (2/3:ℝ)=𝒝 (3/2:ℝ):=by rw [←Đ,inv_div]
    linarith
  have fx: (2/3:ℝ)^ (ν-1)≤ (3/2:ℝ)* (n:ℝ)^ (-3:ℝ):=by
    have cp: (2/3:ℝ)^ (ν-1)=𝒞 (-((ν-1:ℕ):ℝ)*𝒝 (3/2:ℝ)):=by
      rw [neg_mul,Ł,𝒯,𝓉 (by norm_num),←inv_pow,inv_div]
    have eS: (3/2:ℝ)* (n:ℝ)^ (-3:ℝ)=𝒞 (𝒝 (3/2:ℝ)-3*𝒝 n):=by
      rw [𝔉 bs]
      conv_lhs=>rw [←𝓉 (by norm_num : (0:ℝ)<3/2)]
      rw [←𝓒];congr 1;ring
    rw [cp,eS]
    apply 𝓋.mpr
    nlinarith
  linarith
lemma ee:
    ∀ᶠ n:ℕ in 𝓺,
      let m_min:=⌊(n:ℝ)^ (1/20:ℝ)⌋₊
      let m_max:=⌊(1/2:ℝ)* (n:ℝ)/ (20*𝒝 n)⌋₊
      4* ((Nat.log 2 (m_max/m_min)+2:ℕ):ℝ)*
        (𝒞 28* (m_min:ℝ)^ (-(1/160400:ℝ))+
         3* ((4* (m_max:ℝ))^8)* (n:ℝ)^ (-30:ℝ))≤ (1/4:ℝ)* (n:ℝ)^ (-(1/10000000:ℝ)):=by
  have hp:=cB 0
  have h2:=bW (ε:=1/20) (by norm_num) 201
  have fA:=aO (a:=-(1/3208000:ℝ)+1/100000000) (b:=-(1/10000000:ℝ)) (by norm_num) (300*𝒞 28)
  have fB:=aO (a:=-(21:ℝ)) (b:=-(1/10000000:ℝ)) (by norm_num) (400* (4:ℝ)^8)
  have fC:=br (ε:=1/100000000) (by norm_num) 1
  filter_upwards [hp,h2,fA,fB,fC] with n fE fU fL fM fI
  obtain ⟨_,fT,fS,fG,cp,fF,_,_,_,_,_⟩:=fE
  set m_min:=⌊(n:ℝ)^ (1/20:ℝ)⌋₊
  set m_max:=⌊(1/2:ℝ)* (n:ℝ)/ (20*𝒝 n)⌋₊
  have a0: (0:ℝ)<n:=by exact_mod_cast (show 0<n by omega)
  have bs: (1/2:ℝ)* (n:ℝ)^ (1/20:ℝ)≤ (m_min:ℝ):=by
    have h1: (n:ℝ)^ (1/20:ℝ)-1< (m_min:ℝ):=by linarith [𝔚 ((n:ℝ)^ (1/20:ℝ))]
    linarith
  have fQ: ((Nat.log 2 (m_max/m_min)+2:ℕ):ℝ)≤4*𝒝 n:=by
    have fx: (2:ℝ)^Nat.log 2 (m_max/m_min)≤ (n:ℝ):=by
      have h1:2^Nat.log 2 (m_max/m_min)≤ m_max/m_min:=𝖀 2 (Ģ cp (by omega)).ne'
      have h2:m_max/m_min≤ m_max:=𝔲 _ _
      have h3: (m_max:ℝ)≤n:=by linarith
      have h4: ((2^Nat.log 2 (m_max/m_min):ℕ):ℝ)≤ (m_max:ℝ):=by exact_mod_cast h1.trans h2
      push_cast at h4;linarith
    have fK: (Nat.log 2 (m_max/m_min):ℝ)*𝒝 2≤𝒝 n:=by
      have :=𝓀 (by positivity) fx
      rwa [Ŀ] at this
    have fJ: (1/2:ℝ)≤𝒝 2:=by linarith [Real.log_two_gt_d9]
    push_cast;nlinarith
  have fv:4* ((Nat.log 2 (m_max/m_min)+2:ℕ):ℝ)≤16*𝒝 n:=by linarith
  have eS: (m_min:ℝ)^ (-(1/160400:ℝ))≤2* (n:ℝ)^ (-(1/3208000:ℝ)):=by
    have h1: (m_min:ℝ)^ (-(1/160400:ℝ))≤ ((1/2:ℝ)* (n:ℝ)^ (1/20:ℝ))^ (-(1/160400:ℝ)):=by
      rw [𝔃 (𝒨 _),𝔃 (by positivity)]
      apply inv_anti₀ (𝓌 (by positivity) _)
      exact 𝓹 (by positivity) bs (by norm_num)
    have h2: ((1/2:ℝ)* (n:ℝ)^ (1/20:ℝ))^ (-(1/160400:ℝ))=
        (2:ℝ)^ (1/160400:ℝ)* (n:ℝ)^ (-(1/3208000:ℝ)):=by
      rw [𝔆 (by norm_num) (𝒩 a0.le _),
        ←𝓻 a0.le,one_div,Real.inv_rpow (by norm_num),𝔃 (by norm_num),inv_inv]
      norm_num
    have fy: (2:ℝ)^ (1/160400:ℝ)≤2:=by
      calc (2:ℝ)^ (1/160400:ℝ)≤ (2:ℝ)^ (1:ℝ):=𝒻 (by norm_num) (by norm_num)
        _=2:=𝔂 2
    calc (m_min:ℝ)^ (-(1/160400:ℝ))
        ≤ (2:ℝ)^ (1/160400:ℝ)* (n:ℝ)^ (-(1/3208000:ℝ)):=h2▸h1
      _≤2* (n:ℝ)^ (-(1/3208000:ℝ)):=mul_le_mul_of_nonneg_right fy (𝒩 a0.le _)
  have fN:16*𝒝 n* (𝒞 28* (m_min:ℝ)^ (-(1/160400:ℝ)))≤ (1/8:ℝ)* (n:ℝ)^ (-(1/10000000:ℝ)):=by
    have fP:𝒝 n≤ (n:ℝ)^ (1/100000000:ℝ):=by linarith
    calc 16*𝒝 n* (𝒞 28* (m_min:ℝ)^ (-(1/160400:ℝ)))
        ≤16* (n:ℝ)^ (1/100000000:ℝ)* (𝒞 28* (2* (n:ℝ)^ (-(1/3208000:ℝ)))):=
          mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left eS (𝒺 _).le) (by positivity) (by positivity)
      _=32*𝒞 28* (n:ℝ)^ (-(1/3208000:ℝ)+1/100000000):=by
          rw [𝓓 a0];ring
      _≤ (1/8:ℝ)* (n:ℝ)^ (-(1/10000000:ℝ)):=by
          have fD:0≤𝒞 28* (n:ℝ)^ (-(1/3208000:ℝ)+1/100000000):=by positivity
          linarith
  have fO:16*𝒝 n* (3* ((4* (m_max:ℝ))^8)* (n:ℝ)^ (-30:ℝ))≤ (1/8:ℝ)* (n:ℝ)^ (-(1/10000000:ℝ)):=by
    have fw: (4* (m_max:ℝ))^8≤ (4:ℝ)^8* (n:ℝ)^8:=by
      rw [←mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) 8
    have fH:𝒝 n≤ (n:ℝ):=by linarith [𝓚 a0]
    calc 16*𝒝 n* (3* ((4* (m_max:ℝ))^8)* (n:ℝ)^ (-30:ℝ))
        ≤16* (n:ℝ)* (3* ((4:ℝ)^8* (n:ℝ)^8)* (n:ℝ)^ (-30:ℝ)):=
          mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left fw (by norm_num)) (𝒩 a0.le _)) (by positivity) (by positivity)
      _=48* (4:ℝ)^8* (n:ℝ)^ (-21:ℝ):=by
          have h9: (n:ℝ)* (n:ℝ)^8* (n:ℝ)^ (-30:ℝ)=(n:ℝ)^ (-21:ℝ):=by
            rw [show (n:ℝ)* (n:ℝ)^8=(n:ℝ)^ (9:ℝ) by rw [←pow_succ',←𝓘];norm_num,
              ←𝓓 a0];norm_num
          linarith [show 16* (n:ℝ)* (3* ((4:ℝ)^8* (n:ℝ)^8)* (n:ℝ)^ (-30:ℝ))=
            48* (4:ℝ)^8* ((n:ℝ)* (n:ℝ)^8* (n:ℝ)^ (-30:ℝ)) by ring]
      _≤ (1/8:ℝ)* (n:ℝ)^ (-(1/10000000:ℝ)):=by
          have fD:0≤ (4:ℝ)^8* (n:ℝ)^ (-21:ℝ):=by positivity
          linarith
  have fR:=mul_le_mul_of_nonneg_right fv (show 0≤𝒞 28* (m_min:ℝ)^ (-(1/160400:ℝ))+
    3* ((4* (m_max:ℝ))^8)* (n:ℝ)^ (-30:ℝ) by positivity)
  linarith
lemma ef:
    ∀ᶠ n:ℕ in 𝓺,𝒞 52* ((11*𝒝 n)^4)* (40*𝒝 n)^2* (2*𝒝 n)* (n:ℝ)^ (-(6/1000:ℝ))≤
        (1/4:ℝ)* (n:ℝ)^ (-(1/10000000:ℝ)):=by
  have h1:=𝓥 (200:ℕ)
  have fv:=br (ε:=1/10000) (by norm_num) 1
  have fw:=aO (a:=-(6/1000:ℝ)+7/10000) (b:=-(1/10000000:ℝ)) (by norm_num)
    (4*𝒞 52* (11:ℝ)^4*40^2*2)
  filter_upwards [h1,bq,fv,fw] with n hn fA fx fy
  have a0: (0:ℝ)<n:=by exact_mod_cast (show 0<n by omega)
  have bs: (0:ℝ)<𝒝 n:=by linarith
  have cp: (𝒝 n)^7≤ (n:ℝ)^ (7/10000:ℝ):=by
    calc (𝒝 n)^7≤ ((n:ℝ)^ (1/10000:ℝ))^7:=pow_le_pow_left₀ bs.le (by linarith) 7
      _=(n:ℝ)^ (7/10000:ℝ):=by rw [←𝓘,←𝓻 a0.le];norm_num
  have eS:𝒞 52* ((11*𝒝 n)^4)* (40*𝒝 n)^2* (2*𝒝 n)* (n:ℝ)^ (-(6/1000:ℝ))=
      (𝒞 52* (11:ℝ)^4*40^2*2)* ((𝒝 n)^7* (n:ℝ)^ (-(6/1000:ℝ))):=by ring
  rw [eS]
  calc (𝒞 52* (11:ℝ)^4*40^2*2)* ((𝒝 n)^7* (n:ℝ)^ (-(6/1000:ℝ)))
      ≤ (𝒞 52* (11:ℝ)^4*40^2*2)* ((n:ℝ)^ (7/10000:ℝ)* (n:ℝ)^ (-(6/1000:ℝ))):=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right cp (𝒩 a0.le _)) (by positivity)
    _=(𝒞 52* (11:ℝ)^4*40^2*2)* (n:ℝ)^ (-(6/1000:ℝ)+7/10000):=by
        rw [←𝓓 a0];congr 2;ring
    _≤ (1/4:ℝ)* (n:ℝ)^ (-(1/10000000:ℝ)):=by linarith
lemma eg:
    ∀ᶠ n:ℕ in 𝓺,
      (n:ℝ)* ((11*𝒝 n)^4)* (((2^12:ℝ)* ((n:ℝ)^ (88/100:ℝ))^5)^4)* (n:ℝ)^ (-30:ℝ)≤
        (1/4:ℝ)* (n:ℝ)^ (-(1/10000000:ℝ)):=by
  have h1:=𝓥 (200:ℕ)
  have h3:=br (ε:=1/100) (by norm_num) 1
  have fB:=aO (a:=-(11:ℝ)) (b:=-(1/10000000:ℝ)) (by norm_num)
    (4* (11:ℝ)^4* ((2^12:ℝ)^4))
  filter_upwards [h1,bq,h3,fB] with n hn fE fC fD
  have a0: (0:ℝ)<n:=by exact_mod_cast (show 0<n by omega)
  have eS: (1:ℝ)≤n:=by exact_mod_cast (show 1≤n by omega)
  have cp: (0:ℝ)<𝒝 n:=by linarith
  have bs:𝒝 n≤ (n:ℝ)^ (1/100:ℝ):=by linarith
  have fw: (𝒝 n)^4≤ (n:ℝ)^ (4/100:ℝ):=by
    calc (𝒝 n)^4≤ ((n:ℝ)^ (1/100:ℝ))^4:=pow_le_pow_left₀ cp.le bs 4
      _=(n:ℝ)^ (4/100:ℝ):=by rw [←𝓘,←𝓻 a0.le];norm_num
  have fv: (((n:ℝ)^ (88/100:ℝ))^5)^4=(n:ℝ)^ (88/5:ℝ):=by
    rw [←pow_mul,←𝓘,←𝓻 a0.le];norm_num
  have fy: (n:ℝ)* ((11*𝒝 n)^4)* (((2^12:ℝ)* ((n:ℝ)^ (88/100:ℝ))^5)^4)* (n:ℝ)^ (-30:ℝ)=
      ((11:ℝ)^4* (2^12:ℝ)^4)* ((𝒝 n)^4* ((n:ℝ)* (((n:ℝ)^ (88/100:ℝ))^5)^4* (n:ℝ)^ (-30:ℝ))):=by ring
  rw [fy,fv]
  have fx: (n:ℝ)^ (4/100:ℝ)* ((n:ℝ)* (n:ℝ)^ (88/5:ℝ)* (n:ℝ)^ (-30:ℝ))≤ (n:ℝ)^ (-11:ℝ):=by
    have fA: (n:ℝ)^ (4/100:ℝ)* ((n:ℝ)* (n:ℝ)^ (88/5:ℝ)* (n:ℝ)^ (-30:ℝ))=
        (n:ℝ)^ (4/100+1+88/5-30:ℝ):=by
      calc (n:ℝ)^ (4/100:ℝ)* ((n:ℝ)* (n:ℝ)^ (88/5:ℝ)* (n:ℝ)^ (-30:ℝ))
          =(n:ℝ)^ (4/100:ℝ)* ((n:ℝ)^ (1:ℝ)* (n:ℝ)^ (88/5:ℝ)* (n:ℝ)^ (-30:ℝ)):=by
            rw [𝔂]
        _=(n:ℝ)^ (4/100+1+88/5-30:ℝ):=by
            rw [←𝓓 a0,←𝓓 a0,←𝓓 a0];congr 1;ring
    rw [fA]
    exact 𝒻 eS (by norm_num)
  calc ((11:ℝ)^4* (2^12:ℝ)^4)* ((𝒝 n)^4* ((n:ℝ)* (n:ℝ)^ (88/5:ℝ)* (n:ℝ)^ (-30:ℝ)))
      ≤ ((11:ℝ)^4* (2^12:ℝ)^4)* ((n:ℝ)^ (4/100:ℝ)* ((n:ℝ)* (n:ℝ)^ (88/5:ℝ)* (n:ℝ)^ (-30:ℝ))):=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right fw (by positivity)) (by positivity)
    _≤ ((11:ℝ)^4* (2^12:ℝ)^4)* (n:ℝ)^ (-11:ℝ):=
        mul_le_mul_of_nonneg_left fx (by positivity)
    _≤ (1/4:ℝ)* (n:ℝ)^ (-(1/10000000:ℝ)):=by linarith
lemma dv {M n m_min m_max a0 k K_tot:ℕ}
    (hM:1≤M) (fw:1≤n) (fY: (5:ℝ)≤𝒝 n)
    (fv: (n:ℝ)^ (1/10:ℝ)< (k:ℝ))
    (fI:200≤a0) (fO:m_min≤a0) (fN:a0≤ m_max)
    (fy: (a0:ℝ)≤ (k:ℝ)^ (88/100:ℝ)/ (20*𝒝 n))
    (fx: (k:ℝ)^ (88/100:ℝ)/ (40*𝒝 n)≤ (a0:ℝ))
    (fH: (k:ℝ)^ (88/100:ℝ)≤ (n:ℝ)^ (88/100:ℝ))
    (fC:k+ ⌊8* (a0:ℝ)*𝒝 (2* (a0:ℝ))⌋₊+
        2* ⌈(3:ℝ)/2+2*𝒝 ((max 11 (a0/24):ℕ):ℝ)⌉₊* (a0/24)≤K_tot)
    (fS:a8 M n K_tot≤ (n:ℝ)^ (-30:ℝ))
    (kt:Fin 4→ℕ)
    (fE:∀i:Fin 4,⌊8* (a0:ℝ)*𝒝 (2* (a0:ℝ))⌋₊+
        2* ⌈(3:ℝ)/2+2*𝒝 ((max 11 (a0/24):ℕ):ℝ)⌉₊* (a0/24)≤kt i)
    (fD:∀i:Fin 4,kt i≤k):
    W M n (fun a=>aA (M:=M) (n:=n) m_min m_max a∧
        ∀i:Fin 4,∃E: (ZMod (p4 i))[X],E.Monic∧E.coeff 0≠0∧E.natDegree=kt i∧E∣O (p4 i) a)≤𝒞 52* (40*𝒝 n)^2* (n:ℝ)^ (-(6/1000:ℝ))* (1/ (k:ℝ))+
      (((2^12:ℝ)* ((n:ℝ)^ (88/100:ℝ))^5)^4)* (n:ℝ)^ (-30:ℝ):=by
  have cp: (0:ℝ)<n:=by exact_mod_cast fw
  have fU: (0:ℝ)<𝒝 n:=by linarith
  have bs: (0:ℝ)<k:=lt_trans (𝓌 cp _) fv
  have fM: (1:ℝ)≤k:=by
    have :1≤k:=by exact_mod_cast (𝔷 (fun h=>by rw [h,𝔛] at bs;exact lt_irrefl 0 bs))
    exact_mod_cast this
  have eS: (0:ℝ)<a0:=by exact_mod_cast (show 0<a0 by omega)
  have fJ: (1:ℝ)≤a0:=by exact_mod_cast (show 1≤a0 by omega)
  have fZ:=df (M:=M) (n:=n) (m_min:=m_min) (m_max:=m_max)
    (m:=a0) (k:=k) (K_tot:=K_tot) hM fw fI fO fN kt fE fD fC
  have fW: (𝒞 13* (a0:ℝ)^ ((201/200:ℝ)*𝒝 2-1))^4≤𝒞 52* (40*𝒝 n)^2* (n:ℝ)^ (-(6/1000:ℝ))* (1/ (k:ℝ)):=by
    have fG:4* ((201/200:ℝ)*𝒝 2-1)≤-(121/100:ℝ):=by
      have fX:=𝔳;linarith
    have fR: (𝒞 13* (a0:ℝ)^ ((201/200:ℝ)*𝒝 2-1))^4=𝒞 52* (a0:ℝ)^ (4* ((201/200:ℝ)*𝒝 2-1)):=by
      rw [mul_pow,←𝒯,←𝓘,←𝓻 eS.le]
      congr 1<;> [congr 1;congr 1]<;>ring
    rw [fR]
    have fP: (a0:ℝ)^ (4* ((201/200:ℝ)*𝒝 2-1))≤ (a0:ℝ)^ (-(121/100:ℝ)):=𝒻 fJ fG
    have fQ: (a0:ℝ)^ (-(121/100:ℝ))≤
        (40*𝒝 n)^ (121/100:ℝ)* (k:ℝ)^ (-(88/100:ℝ)* (121/100:ℝ)):=by
      have h1: (a0:ℝ)^ (-(121/100:ℝ))≤
          ((k:ℝ)^ (88/100:ℝ)/ (40*𝒝 n))^ (-(121/100:ℝ)):=by
        rw [𝔃 eS.le,𝔃 (by positivity)]
        apply inv_anti₀ (𝓌 (by positivity) _)
        exact 𝓹 (by positivity) fx (by norm_num)
      have h2: ((k:ℝ)^ (88/100:ℝ)/ (40*𝒝 n))^ (-(121/100:ℝ))=
          (40*𝒝 n)^ (121/100:ℝ)* (k:ℝ)^ (-(88/100:ℝ)* (121/100:ℝ)):=by
        rw [Real.div_rpow (𝒩 bs.le _) (by positivity),
          ←𝓻 bs.le,𝔃 (by positivity),div_inv_eq_mul,mul_comm]
        congr 2;ring
      exact h2▸h1
    have fL: (40*𝒝 n)^ (121/100:ℝ)≤ (40*𝒝 n)^2:=by
      rw [←𝓘]
      exact 𝒻 (by linarith) (by norm_num)
    have fB: (k:ℝ)^ (-(88/100:ℝ)* (121/100:ℝ))≤ (n:ℝ)^ (-(6/1000:ℝ))* (1/ (k:ℝ)):=by
      have h1: (k:ℝ)^ (-(88/100:ℝ)* (121/100:ℝ))≤ (k:ℝ)^ (-(106/100:ℝ)):=𝒻 fM (by norm_num)
      have h2: (k:ℝ)^ (-(106/100:ℝ))=(k:ℝ)^ (-(6/100:ℝ))* (1/ (k:ℝ)):=by
        rw [one_div,←𝖅,←𝓓 bs];norm_num
      have h3: (k:ℝ)^ (-(6/100:ℝ))≤ (n:ℝ)^ (-(6/1000:ℝ)):=by
        have h4: ((n:ℝ)^ (1/10:ℝ))^ (-(6/100:ℝ))=(n:ℝ)^ (-(6/1000:ℝ)):=by
          rw [←𝓻 cp.le];norm_num
        rw [←h4,𝔃 bs.le,𝔃 (𝒩 cp.le _)]
        apply inv_anti₀ (𝓌 (𝓌 cp _) _)
        exact 𝓹 (𝒩 cp.le _) fv.le (by norm_num)
      calc _≤ (k:ℝ)^ (-(6/100:ℝ))* (1/ (k:ℝ)):=h2▸h1
        _≤ (n:ℝ)^ (-(6/1000:ℝ))* (1/ (k:ℝ)):=mul_le_mul_of_nonneg_right h3 (by positivity)
    calc 𝒞 52* (a0:ℝ)^ (4* ((201/200:ℝ)*𝒝 2-1))
        ≤𝒞 52* ((40*𝒝 n)^ (121/100:ℝ)* (k:ℝ)^ (-(88/100:ℝ)* (121/100:ℝ))):=
          mul_le_mul_of_nonneg_left (fP.trans fQ) (𝒺 _).le
      _≤𝒞 52* ((40*𝒝 n)^2* ((n:ℝ)^ (-(6/1000:ℝ))* (1/ (k:ℝ)))):=
          mul_le_mul_of_nonneg_left (mul_le_mul fL fB (𝒩 bs.le _) (by positivity)) (𝒺 _).le
      _=𝒞 52* (40*𝒝 n)^2* (n:ℝ)^ (-(6/1000:ℝ))* (1/ (k:ℝ)):=by ring
  have fT: (((2^12:ℝ)* (a0:ℝ)^5)^4)*a8 M n K_tot≤
      (((2^12:ℝ)* ((n:ℝ)^ (88/100:ℝ))^5)^4)* (n:ℝ)^ (-30:ℝ):=by
    have fA: (a0:ℝ)≤ (n:ℝ)^ (88/100:ℝ):=by
      calc (a0:ℝ)≤ (k:ℝ)^ (88/100:ℝ)/ (20*𝒝 n):=fy
        _≤ (k:ℝ)^ (88/100:ℝ)/1:=div_le_div_of_nonneg_left (𝒩 bs.le _) one_pos (by linarith)
        _=(k:ℝ)^ (88/100:ℝ):=div_one _
        _≤ (n:ℝ)^ (88/100:ℝ):=fH
    have fK: (((2^12:ℝ)* (a0:ℝ)^5)^4)≤ (((2^12:ℝ)* ((n:ℝ)^ (88/100:ℝ))^5)^4):=
      pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ eS.le fA 5) (by positivity)) 4
    have fF:0≤a8 M n K_tot:=𝒿 (fun d _=>𝒿 (fun c _=>b7 M n K_tot d c))
    exact mul_le_mul fK fS fF (by positivity)
  linarith
lemma dG {M n:ℕ} (hM:1≤M) (gk:100≤n)
    (fY: (5:ℝ)≤𝒝 n)
    (fG:200≤ ⌊(n:ℝ)^ (1/20:ℝ)⌋₊)
    (g5: (⌊(1/2:ℝ)* (n:ℝ)/ (20*𝒝 n)⌋₊:ℝ)≤ (n:ℝ)/2)
    (g8: (n:ℝ)^ (1/20:ℝ)+1≤ (n:ℝ)^ (88/1000:ℝ)/ (20*𝒝 n))
    (fU: (n:ℝ)^ (88/100:ℝ)≤ (1/2:ℝ)* (n:ℝ))
    (gf: (⌈10*𝒝 n⌉₊:ℝ)≤ (1/2:ℝ)* (n:ℝ)^ (1/10:ℝ))
    (fZ:a8 M n ⌊(1/2:ℝ)* (n:ℝ)+ (n:ℝ)^ (88/100:ℝ)⌋₊≤ (n:ℝ)^ (-30:ℝ))
    {k:ℕ} (hk:k∈𝒵 (⌊(n:ℝ)^ (1/10:ℝ)⌋₊+1) (n/2)):
    let m_min:=⌊(n:ℝ)^ (1/20:ℝ)⌋₊
    let m_max:=⌊(1/2:ℝ)* (n:ℝ)/ (20*𝒝 n)⌋₊
    let ν:=⌈10*𝒝 n⌉₊
    let bs:Finset (Fin 4→ℕ):=𝒢 (fun _:Fin 4=>𝕀 (k-ν) k)
    let cp (kt:Fin 4→ℕ) (a:Fin n→Fin (M+1)):Prop:=
      aA (M:=M) (n:=n) m_min m_max a∧
        ∀i:Fin 4,∃E: (ZMod (p4 i))[X],E.Monic∧E.coeff 0≠0∧E.natDegree=kt i∧E∣O (p4 i) a
    ∑kt∈bs,W M n (cp kt)≤
      (11*𝒝 n)^4* (𝒞 52* (40*𝒝 n)^2* (n:ℝ)^ (-(6/1000:ℝ))* (1/ (k:ℝ)))+
      (11*𝒝 n)^4* (((2^12:ℝ)* ((n:ℝ)^ (88/100:ℝ))^5)^4)* (n:ℝ)^ (-30:ℝ):=by
  dsimp only
  set K_tot:=⌊(1/2:ℝ)* (n:ℝ)+ (n:ℝ)^ (88/100:ℝ)⌋₊
  set m_min:=⌊(n:ℝ)^ (1/20:ℝ)⌋₊
  set m_max:=⌊(1/2:ℝ)* (n:ℝ)/ (20*𝒝 n)⌋₊
  set ν:=⌈10*𝒝 n⌉₊
  let bs:Finset (Fin 4→ℕ):=𝒢 (fun _:Fin 4=>𝕀 (k-ν) k)
  let cp (kt:Fin 4→ℕ) (a:Fin n→Fin (M+1)):Prop:=
    aA (M:=M) (n:=n) m_min m_max a∧
      ∀i:Fin 4,∃E: (ZMod (p4 i))[X],E.Monic∧E.coeff 0≠0∧E.natDegree=kt i∧E∣O (p4 i) a
  have fE:1≤n:=by omega
  have fw: (0:ℝ)<n:=by exact_mod_cast fE
  have gd: (0:ℝ)<𝒝 n:=by linarith
  rw [𝓂] at hk
  have eS: (n:ℝ)^ (1/10:ℝ)< (k:ℝ):=by
    have h1: (n:ℝ)^ (1/10:ℝ)< (⌊(n:ℝ)^ (1/10:ℝ)⌋₊:ℝ)+1:=𝔚 _
    have h2: (⌊(n:ℝ)^ (1/10:ℝ)⌋₊:ℝ)+1≤ (k:ℝ):=by exact_mod_cast hk.1
    linarith
  have fB: (0:ℝ)<k:=lt_trans (𝓌 fw _) eS
  have g9: (k:ℝ)≤ (1/2:ℝ)* (n:ℝ):=by
    have h1:2*k≤n:=by omega
    have h2: (2:ℝ)* (k:ℝ)≤ (n:ℝ):=by exact_mod_cast h1
    linarith
  have fR: (k:ℝ)≤ (n:ℝ):=by linarith
  set a0:=⌊(k:ℝ)^ (88/100:ℝ)/ (20*𝒝 n)⌋₊
  have fQ: (n:ℝ)^ (88/1000:ℝ)≤ (k:ℝ)^ (88/100:ℝ):=by
    calc (n:ℝ)^ (88/1000:ℝ)=((n:ℝ)^ (1/10:ℝ))^ (88/100:ℝ):=by
          rw [←𝓻 fw.le];norm_num
      _≤ (k:ℝ)^ (88/100:ℝ):=𝓹 (𝒩 fw.le _) eS.le (by norm_num)
  have fy: (k:ℝ)^ (88/100:ℝ)≤ (n:ℝ)^ (88/100:ℝ):=𝓹 fB.le fR (by norm_num)
  have fD:m_min≤a0:=by
    apply ă
    have h1: (n:ℝ)^ (88/1000:ℝ)/ (20*𝒝 n)≤ (k:ℝ)^ (88/100:ℝ)/ (20*𝒝 n):=
      div_le_div_of_nonneg_right fQ (by positivity)
    linarith
  have fC:a0≤ m_max:=by
    apply ă
    exact div_le_div_of_nonneg_right (fy.trans fU) (by positivity)
  have fv:200≤a0:=le_trans fG fD
  have fx: (a0:ℝ)≤ (k:ℝ)^ (88/100:ℝ)/ (20*𝒝 n):=𝔬 (by positivity)
  have fF: (k:ℝ)^ (88/100:ℝ)/ (40*𝒝 n)≤ (a0:ℝ):=by
    have g4: (k:ℝ)^ (88/100:ℝ)/ (20*𝒝 n)< (a0:ℝ)+1:=𝔚 ((k:ℝ)^ (88/100:ℝ)/ (20*𝒝 n))
    have gj: (k:ℝ)^ (88/100:ℝ)/ (40*𝒝 n)=
        (1/2:ℝ)* ((k:ℝ)^ (88/100:ℝ)/ (20*𝒝 n)):=by ring
    have gl: (200:ℝ)≤a0:=by exact_mod_cast fv
    linarith
  have g6: (⌊8* (a0:ℝ)*𝒝 (2* (a0:ℝ))⌋₊:ℝ)+
      ((2* ⌈(3:ℝ)/2+2*𝒝 ((max 11 (a0/24):ℕ):ℝ)⌉₊* (a0/24):ℕ):ℝ)≤
      (1/2:ℝ)* (k:ℝ)^ (88/100:ℝ):=by
    have fH:2* (a0:ℝ)≤n:=by
      have : (a0:ℝ)≤ m_max:=by exact_mod_cast fC
      linarith
    have fO:𝒝 (2* (a0:ℝ))≤𝒝 n:=𝓀 (by positivity) fH
    have h1: (⌊8* (a0:ℝ)*𝒝 (2* (a0:ℝ))⌋₊:ℝ)≤ (2/5:ℝ)* (k:ℝ)^ (88/100:ℝ):=by
      have gh: (200:ℝ)≤a0:=by exact_mod_cast fv
      have fS:0≤𝒝 (2* (a0:ℝ)):=𝓼 (by linarith)
      calc (⌊8* (a0:ℝ)*𝒝 (2* (a0:ℝ))⌋₊:ℝ)
          ≤8* (a0:ℝ)*𝒝 (2* (a0:ℝ)):=𝔬 (by positivity)
        _≤8* ((k:ℝ)^ (88/100:ℝ)/ (20*𝒝 n))*𝒝 n:=by
            have hmul:=mul_le_mul fx fO fS (by positivity)
            linarith
        _=(2/5:ℝ)* (k:ℝ)^ (88/100:ℝ):=by field_simp;norm_num
    have h2: ((2* ⌈(3:ℝ)/2+2*𝒝 ((max 11 (a0/24):ℕ):ℝ)⌉₊* (a0/24):ℕ):ℝ)≤
        (1/10:ℝ)* (k:ℝ)^ (88/100:ℝ):=by
      have fL: (⌈(3:ℝ)/2+2*𝒝 ((max 11 (a0/24):ℕ):ℝ)⌉₊:ℝ)≤4*𝒝 n:=by
        have fI: ((max 11 (a0/24):ℕ):ℝ)≤n:=by
          have :max 11 (a0/24)≤n:=max_le (by omega) (by
            have :a0≤n:=by exact_mod_cast (show (a0:ℝ)≤n by linarith)
            omega)
          exact_mod_cast this
        have gb:𝒝 ((max 11 (a0/24):ℕ):ℝ)≤𝒝 n:=𝓀 (by exact_mod_cast (lt_of_lt_of_le (by omega :0<11) (le_max_left 11 _))) fI
        have g7:0≤𝒝 ((max 11 (a0/24):ℕ):ℝ):=𝓼 (by exact_mod_cast (le_trans (by omega :1≤11) (le_max_left 11 _)))
        have g4:=𝓮 (show 0≤ (3:ℝ)/2+2*𝒝 ((max 11 (a0/24):ℕ):ℝ) by linarith)
        linarith
      have fP: ((a0/24:ℕ):ℝ)≤ (k:ℝ)^ (88/100:ℝ)/ (480*𝒝 n):=by
        have g2: ((a0/24:ℕ):ℝ)≤ (a0:ℝ)/24:=by
          rw [le_div_iff₀ (by norm_num)];exact_mod_cast 𝕔 a0 24
        calc ((a0/24:ℕ):ℝ)≤ (a0:ℝ)/24:=g2
          _≤ ((k:ℝ)^ (88/100:ℝ)/ (20*𝒝 n))/24:=by linarith
          _=(k:ℝ)^ (88/100:ℝ)/ (480*𝒝 n):=by ring
      have hmul:=mul_le_mul fL fP (𝒨 _) (by positivity)
      have gm:4*𝒝 n* ((k:ℝ)^ (88/100:ℝ)/ (480*𝒝 n))=(1/120:ℝ)* (k:ℝ)^ (88/100:ℝ):=by
        field_simp;norm_num
      have gg:0≤ (k:ℝ)^ (88/100:ℝ):=𝒩 fB.le _
      rw [𝔾,𝔾,𝕝]
      linarith
    linarith
  have fJ:k+ ⌊8* (a0:ℝ)*𝒝 (2* (a0:ℝ))⌋₊+
      2* ⌈(3:ℝ)/2+2*𝒝 ((max 11 (a0/24):ℕ):ℝ)⌉₊* (a0/24)≤K_tot:=by
    apply 𝖉
    rw [𝕰,𝕰]
    linarith
  have fT:∀kt∈bs,W M n (cp kt)≤𝒞 52* (40*𝒝 n)^2* (n:ℝ)^ (-(6/1000:ℝ))* (1/ (k:ℝ))+
      (((2^12:ℝ)* ((n:ℝ)^ (88/100:ℝ))^5)^4)* (n:ℝ)^ (-30:ℝ):=by
    intro kt g3
    have fA:∀i:Fin 4,k-ν<kt i∧kt i≤k:=fun i=>
      Ĳ.mp (𝒣.mp g3 i)
    have fM:∀i:Fin 4,⌊8* (a0:ℝ)*𝒝 (2* (a0:ℝ))⌋₊+
        2* ⌈(3:ℝ)/2+2*𝒝 ((max 11 (a0/24):ℕ):ℝ)⌉₊* (a0/24)≤kt i:=by
      intro i
      have h1: (k:ℝ)- (ν:ℝ)≤ (kt i:ℝ):=by
        have :=(fA i).1
        by_cases g1:ν≤k
        · have :k-ν≤kt i:=by omega
          have hcast: ((k-ν:ℕ):ℝ)≤ (kt i:ℝ):=by exact_mod_cast this
          rwa [𝕘 g1] at hcast
        · have : (k:ℝ)< (ν:ℝ):=by exact_mod_cast (show k<ν by omega)
          have : (0:ℝ)≤ (kt i:ℝ):=𝒨 _
          linarith
      have h2: (1/2:ℝ)* (k:ℝ)≤ (k:ℝ)- (ν:ℝ):=by linarith
      have fW: (1:ℝ)≤k:=by
        have :1≤k:=by
          have :=hk.1
          omega
        exact_mod_cast this
      have ga: (k:ℝ)^ (88/100:ℝ)≤ (k:ℝ):=by
        calc (k:ℝ)^ (88/100:ℝ)≤ (k:ℝ)^ (1:ℝ):=𝒻 fW (by norm_num)
          _=(k:ℝ):=𝔂 _
      exact_mod_cast (show ((⌊8* (a0:ℝ)*𝒝 (2* (a0:ℝ))⌋₊+
          2* ⌈(3:ℝ)/2+2*𝒝 ((max 11 (a0/24):ℕ):ℝ)⌉₊* (a0/24):ℕ):ℝ)≤ (kt i:ℝ) by
        rw [𝕰];linarith)
    exact dv hM fE fY eS fv fD fC
      fx fF fy fJ fZ kt fM (fun i=> (fA i).2)
  have fN: (bs.card:ℝ)≤ (11*𝒝 n)^4:=by
    have fK:bs.card=(𝕀 (k-ν) k).card^4:=by
      simp only [bs,𝓸,𝓑,𝓅,𝓈]
    have g0: (𝕀 (k-ν) k).card≤ν:=by rw [Nat.card_Ioc];omega
    have fX: (ν:ℝ)≤11*𝒝 n:=by
      have :=𝓮 (show 0≤10*𝒝 n by positivity)
      linarith
    have h1: ((𝕀 (k-ν) k).card:ℝ)≤11*𝒝 n:=le_trans (by exact_mod_cast g0) fX
    rw [fK,𝕙]
    exact pow_le_pow_left₀ (𝒨 _) h1 4
  calc ∑kt∈bs,W M n (cp kt)
      ≤∑_kt∈bs,(𝒞 52* (40*𝒝 n)^2* (n:ℝ)^ (-(6/1000:ℝ))* (1/ (k:ℝ))+
          (((2^12:ℝ)* ((n:ℝ)^ (88/100:ℝ))^5)^4)* (n:ℝ)^ (-30:ℝ)):=𝒥 fT
    _=(bs.card:ℝ)* (𝒞 52* (40*𝒝 n)^2* (n:ℝ)^ (-(6/1000:ℝ))* (1/ (k:ℝ))+
          (((2^12:ℝ)* ((n:ℝ)^ (88/100:ℝ))^5)^4)* (n:ℝ)^ (-30:ℝ)):=by
        rw [𝒼,nsmul_eq_mul]
    _≤ (11*𝒝 n)^4* (𝒞 52* (40*𝒝 n)^2* (n:ℝ)^ (-(6/1000:ℝ))* (1/ (k:ℝ))+
          (((2^12:ℝ)* ((n:ℝ)^ (88/100:ℝ))^5)^4)* (n:ℝ)^ (-30:ℝ)):=
        mul_le_mul_of_nonneg_right fN (by positivity)
    _=_:=by ring
lemma dT {M n:ℕ} (hM:1≤M) (fH:100≤n)
    (fG: (5:ℝ)≤𝒝 n)
    (fw:200≤ ⌊(n:ℝ)^ (1/20:ℝ)⌋₊)
    (eS: (⌊(1/2:ℝ)* (n:ℝ)/ (20*𝒝 n)⌋₊:ℝ)≤ (n:ℝ)/2)
    (fv: (n:ℝ)^ (1/20:ℝ)+1≤ (n:ℝ)^ (88/1000:ℝ)/ (20*𝒝 n))
    (fA: (n:ℝ)^ (88/100:ℝ)≤ (1/2:ℝ)* (n:ℝ))
    (fx: (⌈10*𝒝 n⌉₊:ℝ)≤ (1/2:ℝ)* (n:ℝ)^ (1/10:ℝ))
    (fI:a8 M n ⌊(1/2:ℝ)* (n:ℝ)+ (n:ℝ)^ (88/100:ℝ)⌋₊≤ (n:ℝ)^ (-30:ℝ))
    (fD:𝒞 52* ((11*𝒝 n)^4)* (40*𝒝 n)^2* (2*𝒝 n)* (n:ℝ)^ (-(6/1000:ℝ))≤
      (1/4:ℝ)* (n:ℝ)^ (-(1/10000000:ℝ)))
    (fE: (n:ℝ)* ((11*𝒝 n)^4)* (((2^12:ℝ)* ((n:ℝ)^ (88/100:ℝ))^5)^4)* (n:ℝ)^ (-30:ℝ)≤
      (1/4:ℝ)* (n:ℝ)^ (-(1/10000000:ℝ))):
    let m_min:=⌊(n:ℝ)^ (1/20:ℝ)⌋₊
    let m_max:=⌊(1/2:ℝ)* (n:ℝ)/ (20*𝒝 n)⌋₊
    let ν:=⌈10*𝒝 n⌉₊
    let ks:=𝒵 (⌊(n:ℝ)^ (1/10:ℝ)⌋₊+1) (n/2)
    let bs (k:ℕ):Finset (Fin 4→ℕ):=𝒢 (fun _:Fin 4=>𝕀 (k-ν) k)
    let a0 (kt:Fin 4→ℕ) (a:Fin n→Fin (M+1)):Prop:=
      aA (M:=M) (n:=n) m_min m_max a∧
        ∀i:Fin 4,∃E: (ZMod (p4 i))[X],E.Monic∧E.coeff 0≠0∧E.natDegree=kt i∧E∣O (p4 i) a
    ∑k∈ks,∑kt∈bs k,W M n (a0 kt)≤ (1/2:ℝ)* (n:ℝ)^ (-(1/10000000:ℝ)):=by
  dsimp only
  set m_min:=⌊(n:ℝ)^ (1/20:ℝ)⌋₊
  set m_max:=⌊(1/2:ℝ)* (n:ℝ)/ (20*𝒝 n)⌋₊
  set ν:=⌈10*𝒝 n⌉₊
  set ks:=𝒵 (⌊(n:ℝ)^ (1/10:ℝ)⌋₊+1) (n/2)
  let bs (k:ℕ):Finset (Fin 4→ℕ):=𝒢 (fun _:Fin 4=>𝕀 (k-ν) k)
  let a0 (kt:Fin 4→ℕ) (a:Fin n→Fin (M+1)):Prop:=
    aA (M:=M) (n:=n) m_min m_max a∧
      ∀i:Fin 4,∃E: (ZMod (p4 i))[X],E.Monic∧E.coeff 0≠0∧E.natDegree=kt i∧E∣O (p4 i) a
  have fC:∑k∈ks,∑kt∈bs k,W M n (a0 kt)≤
      ∑k∈ks,((11*𝒝 n)^4* (𝒞 52* (40*𝒝 n)^2* (n:ℝ)^ (-(6/1000:ℝ))* (1/ (k:ℝ)))+
        (11*𝒝 n)^4* (((2^12:ℝ)* ((n:ℝ)^ (88/100:ℝ))^5)^4)* (n:ℝ)^ (-30:ℝ)):=𝒥 (fun k hk=>dG hM fH fG fw eS
      fv fA fx fI hk)
  rw [𝓇] at fC
  have fF:∑k∈ks,(1/ (k:ℝ))≤2*𝒝 n:=by
    have cp:ks⊆𝒵 1 n:=by
      intro k hk
      rw [𝓂] at hk⊢
      omega
    have h1:∑k∈ks,(1/ (k:ℝ))≤∑k∈𝒵 1 n,(1/ (k:ℝ)):=𝒭 cp (fun _ _ _=>by positivity)
    have h2:∑k∈𝒵 1 n,(1/ (k:ℝ))≤1+𝒝 n:=
      cu.harmonic_le_one_add_log n (by omega)
    linarith
  have fJ:∑k∈ks,(11*𝒝 n)^4* (𝒞 52* (40*𝒝 n)^2* (n:ℝ)^ (-(6/1000:ℝ))* (1/ (k:ℝ)))≤
      (1/4:ℝ)* (n:ℝ)^ (-(1/10000000:ℝ)):=by
    have fy:∑k∈ks,(11*𝒝 n)^4* (𝒞 52* (40*𝒝 n)^2* (n:ℝ)^ (-(6/1000:ℝ))* (1/ (k:ℝ)))=
        (𝒞 52* ((11*𝒝 n)^4)* (40*𝒝 n)^2* (n:ℝ)^ (-(6/1000:ℝ)))*∑k∈ks,(1/ (k:ℝ)):=by
      rw [𝒪];apply 𝒠 rfl;intro k _;ring
    rw [fy]
    calc _≤ (𝒞 52* ((11*𝒝 n)^4)* (40*𝒝 n)^2* (n:ℝ)^ (-(6/1000:ℝ)))* (2*𝒝 n):=
          mul_le_mul_of_nonneg_left fF (by positivity)
      _=𝒞 52* ((11*𝒝 n)^4)* (40*𝒝 n)^2* (2*𝒝 n)* (n:ℝ)^ (-(6/1000:ℝ)):=by ring
      _≤ (1/4:ℝ)* (n:ℝ)^ (-(1/10000000:ℝ)):=fD
  have fK:∑_k∈ks,(11*𝒝 n)^4* (((2^12:ℝ)* ((n:ℝ)^ (88/100:ℝ))^5)^4)* (n:ℝ)^ (-30:ℝ)≤
      (1/4:ℝ)* (n:ℝ)^ (-(1/10000000:ℝ)):=by
    rw [𝒼,nsmul_eq_mul]
    have fB: (ks.card:ℝ)≤ (n:ℝ):=by
      have :ks.card≤n:=by
        have cp:ks⊆𝒵 1 n:=by
          intro k hk;rw [𝓂] at hk⊢;omega
        exact (𝓣 cp).trans (by simp)
      exact_mod_cast this
    calc (ks.card:ℝ)* ((11*𝒝 n)^4* (((2^12:ℝ)* ((n:ℝ)^ (88/100:ℝ))^5)^4)* (n:ℝ)^ (-30:ℝ))
        ≤ (n:ℝ)* ((11*𝒝 n)^4* (((2^12:ℝ)* ((n:ℝ)^ (88/100:ℝ))^5)^4)* (n:ℝ)^ (-30:ℝ)):=
          mul_le_mul_of_nonneg_right fB (by positivity)
      _=(n:ℝ)* ((11*𝒝 n)^4)* (((2^12:ℝ)* ((n:ℝ)^ (88/100:ℝ))^5)^4)* (n:ℝ)^ (-30:ℝ):=by ring
      _≤ (1/4:ℝ)* (n:ℝ)^ (-(1/10000000:ℝ)):=fE
  linarith
theorem dW:
    OMA.b3.H2:=by
  obtain ⟨gd,g1⟩:=ct.ec
  have g8:∀ᶠ n:ℕ in 𝓺,
      (n:ℝ)^ (-(1/10000000:ℝ))≤ (n:ℝ)^ (-(1/20000000:ℝ))/2:=by
    have h:=aO (a:=-(1/10000000:ℝ)) (b:=-(1/20000000:ℝ)) (by norm_num) 2
    filter_upwards [h] with n hn
    linarith
  have fH:=(cB gd).and
    (ed.and (ee.and (ef.and (eg.and g8))))
  rw [Filter.eventually_atTop] at fH
  obtain ⟨N₁,g2⟩:=fH
  refine ⟨1/20000000,by norm_num,N₁,fun M n hM hn _hlogM hF=> ?_⟩
  obtain ⟨⟨gw,gb,ga,fC,fK,fJ,fS,g0,
      hm_min_vs_k,h88_le,hnu_room⟩,
      herr1,herr2,herr3,herr4,hhalf_n⟩:=g2 n hn
  have fw:1≤n:=by omega
  have fG:a8 M n ⌊(1/2:ℝ)* (n:ℝ)+ (n:ℝ)^ (88/100:ℝ)⌋₊≤ (n:ℝ)^ (-30:ℝ):=
    g1 M n hM gw hF
  set K_tot:=⌊(1/2:ℝ)* (n:ℝ)+ (n:ℝ)^ (88/100:ℝ)⌋₊
  set m_min:=⌊(n:ℝ)^ (1/20:ℝ)⌋₊
  set m_max:=⌊(1/2:ℝ)* (n:ℝ)/ (20*𝒝 n)⌋₊
  set fM:=⌊(1/2:ℝ)* (n:ℝ)/2⌋₊
  set ν:=⌈10*𝒝 n⌉₊
  let c:ℝ:=1/10000000
  let fv (a:Fin n→Fin (M+1)):Prop:=
    ∃d:ℕ,(n:ℝ)^ (1/10:ℝ)< (d:ℝ)∧2*d≤n∧
      ∀i:Fin 4,∃g: (ZMod (p4 i))[X],g.Monic∧g.natDegree=d∧g∣O (p4 i) a
  let a0 (a:Fin n→Fin (M+1)):Prop:=∃i:Fin 4,(X: (ZMod (p4 i))[X])^ν∣O (p4 i) a
  let bs (a:Fin n→Fin (M+1)):Prop:=¬aA (M:=M) (n:=n) m_min m_max a
  let ks:=𝒵 (⌊(n:ℝ)^ (1/10:ℝ)⌋₊+1) (n/2)
  let cp (k:ℕ):Finset (Fin 4→ℕ):=𝒢 (fun _:Fin 4=>𝕀 (k-ν) k)
  let eS (kt:Fin 4→ℕ) (a:Fin n→Fin (M+1)):Prop:=
    aA (M:=M) (n:=n) m_min m_max a∧
      ∀i:Fin 4,∃E: (ZMod (p4 i))[X],E.Monic∧E.coeff 0≠0∧E.natDegree=kt i∧E∣O (p4 i) a
  have gC:W M n fv≤
      W M n a0+W M n bs+∑k∈ks,∑kt∈cp k,W M n (eS kt):=by
    have gh:∀a∈a5 M n,fv a→
        a0 a∨bs a∨∃k∈ks,∃kt∈cp k,eS kt a:=by
      intro a _ ⟨k,gv,gE,g5⟩
      by_cases hA:a0 a
      · exact Or.inl hA
      · by_cases hB:bs a
        · exact Or.inr (Or.inl hB)
        · right;right
          have g7:aA (M:=M) (n:=n) m_min m_max a:=not_not.mp hB
          have fW:k∈ks:=by
            rw [𝓂]
            refine ⟨?_,by omega⟩
            have : ⌊(n:ℝ)^ (1/10:ℝ)⌋₊<k:=(Nat.floor_lt (by positivity)).mpr gv
            omega
          have gy:ν≤k:=by
            have g9: (ν:ℝ)≤ (k:ℝ):=by linarith
            exact_mod_cast g9
          have gj:∀i:Fin 4,∃E: (ZMod (p4 i))[X],
              E.Monic∧E.coeff 0≠0∧k-ν<E.natDegree∧E.natDegree≤k∧E∣O (p4 i) a:=by
            intro i
            obtain ⟨gp,gk,fT,fD⟩:=g5 i
            obtain ⟨r,E,fx,fy,fA⟩:=de gp gk
            have gD:r<ν:=by
              by_contra fI;push Not at fI
              apply hA
              refine ⟨i, ?_⟩
              calc (X: (ZMod (p4 i))[X])^ν∣X^r:=pow_dvd_pow X fI
                _∣gp:=⟨E,fA⟩
                _∣O (p4 i) a:=fD
            have gx:r+E.natDegree=k:=by
              rw [←fT,fA,𝒲 (pow_ne_zero r 𝔪.ne_zero) fx.ne_zero,𝔑]
            have fU:E∣O (p4 i) a:=dvd_trans ⟨X^r,by rw [mul_comm,fA]⟩ fD
            exact ⟨E,fx,fy,by omega,by omega,fU⟩
          choose E fx fy gg gf fZ using gj
          refine ⟨k,fW,fun i=> (E i).natDegree, ?_,g7,fun i=> ⟨E i,fx i,fy i,rfl,fZ i⟩⟩
          rw [𝒣]
          intro i
          exact Ĳ.mpr ⟨gg i,gf i⟩
    calc W M n fv
        ≤W M n (fun a=>a0 a∨ (bs a∨∃k∈ks,∃kt∈cp k,eS kt a)):=aZ M n gh
      _≤W M n a0+W M n (fun a=>bs a∨∃k∈ks,∃kt∈cp k,eS kt a):=
          bE M n a0 _
      _≤W M n a0+ (W M n bs+W M n (fun a=>∃k∈ks,∃kt∈cp k,eS kt a)):=
          add_le_add le_rfl (bE M n bs _)
      _≤W M n a0+ (W M n bs+∑k∈ks,W M n (fun a=>∃kt∈cp k,eS kt a)):=
          add_le_add le_rfl (add_le_add le_rfl (aT M n ks _))
      _≤W M n a0+ (W M n bs+∑k∈ks,∑kt∈cp k,W M n (eS kt)):=
          add_le_add le_rfl (add_le_add le_rfl (𝒥 (fun k _=>aT M n (cp k) _)))
      _=_:=by ring
  have gz:W M n a0≤ (1/4:ℝ)* (n:ℝ)^ (-c):=by
    have h1:W M n a0≤∑i:Fin 4,W M n (fun a=> (X: (ZMod (p4 i))[X])^ν∣O (p4 i) a):=by
      have gm:∀a∈a5 M n,a0 a→∃i∈ (𝒤:Finset (Fin 4)),(X: (ZMod (p4 i))[X])^ν∣O (p4 i) a:=
        fun a _ ⟨i,hi⟩=> ⟨i,𝒡 i,hi⟩
      exact (aZ M n gm).trans (aT M n 𝒤 _)
    have gl:1≤ν:=𝓁.mpr (fun h=>by
      have h1:10*𝒝 n≤ (ν:ℝ):=𝔘 _
      rw [h,𝔛] at h1;linarith)
    have h2:∑i:Fin 4,W M n (fun a=> (X: (ZMod (p4 i))[X])^ν∣O (p4 i) a)≤
        4* (2/3:ℝ)^ (ν-1):=by
      calc _≤∑_i:Fin 4,(2/3:ℝ)^ (ν-1):=𝒥 (fun i _=>eC (p:=p4 i) hM fw gl)
        _=4* (2/3:ℝ)^ (ν-1):=by simp
    linarith
  have gA:W M n bs≤ (1/4:ℝ)* (n:ℝ)^ (-c):=by
    have h1:=eo (M:=M) (n:=n) (m_min:=m_min) (m_max:=m_max)
      (K_deg:=fM) (K_tot:=K_tot) hM fw fC fK fS g0
    have h2:4* ((Nat.log 2 (m_max/m_min)+2:ℕ):ℝ)*
        (𝒞 28* (m_min:ℝ)^ (-(1/160400:ℝ))+3* ((4* (m_max:ℝ))^8)*a8 M n K_tot)≤
        4* ((Nat.log 2 (m_max/m_min)+2:ℕ):ℝ)*
        (𝒞 28* (m_min:ℝ)^ (-(1/160400:ℝ))+3* ((4* (m_max:ℝ))^8)* (n:ℝ)^ (-30:ℝ)):=by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply add_le_add le_rfl
      exact mul_le_mul_of_nonneg_left fG (by positivity)
    exact (h1.trans h2).trans herr2
  have gB:∑k∈ks,∑kt∈cp k,W M n (eS kt)≤ (1/2:ℝ)* (n:ℝ)^ (-c):=
    dT hM gb ga fC fJ hm_min_vs_k h88_le
      hnu_room fG herr3 herr4
  have fB:W M n fv≤ (n:ℝ)^ (-(1/20000000:ℝ))/2:=by
    have h1:W M n fv≤ (n:ℝ)^ (-c):=by linarith
    exact h1.trans hhalf_n
  dsimp only
  let D:Fin n→Finset (Fin (M+1)):=fun i=>𝒤.filter fun x:Fin (M+1)=>i.val=0→x.val≠0
  let w: (Fin n→ZMod 210)→ℕ:=fun b=>∏i,((D i).filter fun x=> (x.val:ZMod 210)=b i).card
  let S:=𝒤.filter fun b:Fin n→ZMod 210=>∃d:ℕ,
    (n:ℝ)^ (1/10:ℝ)<d∧2*d≤n∧
    ∀p:ℕ,p.Prime→∀hp:p∣210,∃g: (ZMod p)[X],
      g.Monic∧g.natDegree=d∧g∣X^n+
        ∑i:Fin n,C (ZMod.castHom hp (ZMod p) (b i))*X^ (i:ℕ)
  have fF:𝒢 D=a5 M n:=by
    ext a
    simp only [𝒣,D,𝒜,𝒡,true_and,a5]
    rw [c1 fw a]
    constructor
    · intro h
      have h0:=h ⟨0,fw⟩ rfl
      exact_mod_cast h0
    · intro h i hi
      have gu:i=⟨0,fw⟩:=Fin.ext hi
      rw [gu]
      exact_mod_cast h
  have fY:∑b∈S,w b=((a5 M n).filter fun a=> (fun i=> ((a i).val:ZMod 210))∈S).card:=by
    have gq:=OMA.b3.bB D (fun x=> (x.val:ZMod 210)) S
    rw [←fF]
    dsimp only [w]
    convert gq.symm
  have fQ:∑b:Fin n→ZMod 210,w b=M* (M+1)^ (n-1):=by
    have h1:=OMA.b3.bB D (fun x=> (x.val:ZMod 210)) 𝒤
    simp only [𝒡,Finset.filter_true] at h1
    have gn:∑b:Fin n→ZMod 210,w b=(𝒢 D).card:=by
      dsimp only [w]
      convert h1.symm
    rw [gn,fF,eE fw]
  have fN: ((a5 M n).filter fun a=> (fun i=> ((a i).val:ZMod 210))∈S).card≤
      ((a5 M n).filter fv).card:=by
    apply 𝓣
    intro a ha
    rw [𝒜] at ha⊢
    refine ⟨ha.1, ?_⟩
    have fE:=ha.2
    simp only [S,𝒜,𝒡,true_and] at fE
    obtain ⟨d,g4,g3,hdiv⟩:=fE
    refine ⟨d,g4,g3,fun i=> ?_⟩
    have fP: (p4 i).Prime:=(aW i).out
    have fX:p4 i∣210:=ct.ck i
    obtain ⟨g,gs,gr,g6⟩:=hdiv (p4 i) fP fX
    refine ⟨g,gs,gr, ?_⟩
    convert g6 using 1
    unfold O Green93.monicPoly
    rw [ĉ,𝕊,𝕜,ć]
    congr 1
    apply 𝒠 rfl
    intro j _
    rw [Ĉ,Ē,𝕊,𝕜]
    simp only [map_natCast]
  rw [fY,fQ]
  have fO: (0:ℝ)< ((M* (M+1)^ (n-1):ℕ):ℝ):=by positivity
  unfold W at fB
  have fL:=(div_le_iff₀ fO).mp fB
  have fR: ((((a5 M n).filter fun a=> (fun i=> ((a i).val:ZMod 210))∈S).card:ℕ):ℝ)≤
      ((((a5 M n).filter fv).card:ℕ):ℝ):=by exact_mod_cast fN
  exact fR.trans fL
end d2
theorem eJ:OMA.b3.H2:=
  d2.dW
end
theorem fq:OMA.aU.H2:=
  OMA.b3.main eI eJ
end
theorem OMA.solution:type_of%@Green93.green_93.variants.bskk_large:=
  OMA.aU.main fp fq
