import OMAStatements.S_mo_449805

namespace OMA.DivisorTwist

open OMA.S_mo_449805 Finset Filter Topology

variable {q : ℕ} [NeZero q]

private def flag (d z : ℕ) : ℂ := if d ∣ z then 1 else 0

private theorem invert (f : ℕ → ℂ) (n : ℕ) (hn : 0<n) :
    ∑ d ∈ n.divisors, mob f d = f n :=
  (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mpr (fun _ _ => rfl)) n hn

private theorem cut (f : ℕ → ℂ) (z : ℕ) :
    ∑ d ∈ q.divisors, flag d z * f d = ∑ d ∈ (q.gcd z).divisors, f d := by
  simp only [flag,ite_mul,one_mul,zero_mul,← Finset.sum_filter]
  have eq : q.divisors.filter (· ∣ z) = (q.gcd z).divisors := by
    ext x
    simp [Nat.mem_divisors,Nat.dvd_gcd_iff,NeZero.ne q,(Nat.gcd_pos_of_pos_left z (NeZero.pos q)).ne']
  rw [eq]

private theorem arith (a i j : ℕ) :
    (if q ∣ a*i*j then (1:ℂ) else 0) =
      ∑ d ∈ q.divisors, ∑ e ∈ q.divisors, flag d i * flag e j * weight q a d e := by
  have hd : (q ∣ a*(q.gcd i)*(q.gcd j)) ↔ q ∣ a*i*j := by
    rw [Nat.dvd_mul_gcd_iff_dvd_mul,show a*q.gcd i*j = q.gcd i*(a*j) by ring,
      Nat.dvd_gcd_mul_iff_dvd_mul,show i*(a*j) = a*i*j by ring]
  symm
  simp_rw [mul_assoc,← Finset.mul_sum]
  rw [cut]
  simp_rw [cut (q := q)]
  rw [Finset.sum_comm]
  simp_rw [weight,invert _ _ (Nat.gcd_pos_of_pos_left i (NeZero.pos q))]
  rw [invert _ _ (Nat.gcd_pos_of_pos_left j (NeZero.pos q)),if_congr hd rfl rfl,mul_assoc]

private noncomputable def mass (d : ℕ) (f : ZMod q → ℂ) := ∑ i, flag d i.val * f i

private noncomputable def rect (a : ℕ) (f g : ZMod q → ℂ) :=
  ∑ i, ∑ j, (if q ∣ a*i.val*j.val then (1:ℂ) else 0) * f i * g j

private theorem rectangles (a : ℕ) (f g : ZMod q → ℂ) :
    rect a f g = ∑ d ∈ q.divisors, ∑ e ∈ q.divisors, weight q a d e * mass d f * mass e g := by
  unfold rect mass
  simp_rw [arith (q := q),Finset.sum_mul,Finset.mul_sum]
  conv_lhs =>
    enter [2,i]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  conv_lhs =>
    enter [2,i]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem ortho (a : ℕ) (i j : ZMod q) :
    ∑ k : ZMod q, (ZMod.stdAddChar ((a : ZMod q)*i*j*k) : ℂ) =
      (q : ℂ) * (if q ∣ a*i.val*j.val then 1 else 0) := by
  have eq : (a : ZMod q)*i*j = 0 ↔ q ∣ a*i.val*j.val := by
    rw [← ZMod.natCast_eq_zero_iff]; push_cast; simp
  by_cases h : (a : ZMod q)*i*j = 0
  · simp [h,eq.mp h,ZMod.card]
  · rw [if_neg (fun h' => h (eq.mpr h')),mul_zero]
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q h)

private theorem sym12 (a : ℕ) (f g h : ZMod q → ℂ) : triple a f g h = triple a g f h := by
  unfold triple
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [show (a : ZMod q)*j*i*k = a*i*j*k by ring]; ring

private theorem sym23 (a : ℕ) (f g h : ZMod q → ℂ) : triple a f g h = triple a f h g := by
  unfold triple
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [show (a : ZMod q)*i*k*j = a*i*j*k by ring]; ring

private theorem sub3 (a : ℕ) (f g h l : ZMod q → ℂ) : triple a f g (h-l) = triple a f g h - triple a f g l := by
  simp [triple,mul_sub,Finset.sum_sub_distrib]

private theorem sub2 (a : ℕ) (f g h l : ZMod q → ℂ) : triple a f (g-h) l = triple a f g l - triple a f h l := by
  rw [sym23,sub3,sym23 a f l g,sym23 a f l h]

private theorem sub1 (a : ℕ) (f g h l : ZMod q → ℂ) : triple a (f-g) h l = triple a f h l - triple a g h l := by
  rw [sym12,sub2,sym12 a h f,sym12 a h g]

private theorem lastConst (a : ℕ) (f g : ZMod q → ℂ) (b : ℂ) :
    triple a f g (fun _ => b) = (q : ℂ)*b*rect a f g := by
  unfold triple rect
  simp_rw [← Finset.sum_mul,ortho,Finset.mul_sum]
  simp_rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem splitTriple (a : ℕ) (f : ZMod q → ℂ) (z : ℂ) :
    let b := fun _ : ZMod q => z/q
    triple a f f f = triple a (f-b) (f-b) (f-b) + 3*z*rect a f f -
      3*z*rect a f b + z*rect a b b := by
  dsimp only
  let b : ZMod q → ℂ := fun _ => z/q
  have h1 : triple a b f f = triple a f f b := (sym12 ..).trans (sym23 ..)
  have h2 : triple a f b f = triple a f f b := sym23 ..
  have h3 : triple a b b f = triple a f b b := (sym23 ..).trans (sym12 ..)
  have h4 : triple a b f b = triple a f b b := sym12 ..
  change _ = triple a (f-b) (f-b) (f-b) + _ - _ + _
  rw [sub1,sub2,sub2,sub3,sub3,sub3,sub3,h1,h2,h3,h4]
  simp only [b,lastConst]
  have hn : (q:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  rw [show (q:ℂ)*(z/q)=z by field_simp]
  ring

private theorem massProgression {d : ℕ} (hd : d ∣ q) {s : ℂ} (hs : 1 < s.re) :
    mass d (fun r : ZMod q => progression r s) = (d : ℂ)^(-s) * riemannZeta s := by
  have dn : d ≠ 0 := (Nat.pos_of_dvd_of_pos hd (NeZero.pos q)).ne'
  have eq : mass d (fun r : ZMod q => progression r s) =
      ZMod.LFunction (fun r : ZMod q => flag d r.val) s := by
    simp [mass,progression,ZMod.LFunction,ite_mul,Finset.mul_sum,mul_left_comm]
  rw [eq,ZMod.LFunction_eq_LSeries _ hs,← LSeries_one_eq_riemannZeta hs]
  unfold LSeries
  let F := LSeries.term (fun n : ℕ => flag d (n : ZMod q).val) s
  have supp : Function.support F ⊆ Set.range (fun m : ℕ => d*m) := by
    intro n h
    by_contra hn
    have nd : ¬ d ∣ n := fun ⟨k,hk⟩ => hn ⟨k,hk.symm⟩
    exact h (by simp [F,LSeries.term,flag,ZMod.val_natCast,Nat.dvd_mod_iff hd,nd])
  change ∑' n, F n = _
  rw [← (mul_right_injective₀ dn).tsum_eq supp,← tsum_mul_left]
  apply tsum_congr
  intro n
  by_cases hn : n = 0
  · simp [F,hn,LSeries.term]
  have cp : ((d:ℂ)*(n:ℂ))^s = (d:ℂ)^s*(n:ℂ)^s := by
    simpa using Complex.mul_cpow_ofReal_nonneg (show 0 ≤ (d:ℝ) by positivity)
      (show 0 ≤ (n:ℝ) by positivity) s
  simp [F,LSeries.term,mul_ne_zero dn hn,hn,flag,ZMod.val_natCast,Nat.dvd_mod_iff hd,
    cp,Complex.cpow_neg,div_eq_mul_inv,mul_comm]

private theorem massConst {d : ℕ} (hd : d ∣ q) (b : ℂ) :
    mass d (fun _ : ZMod q => b) = ((q/d : ℕ):ℂ)*b := by
  have dp := Nat.pos_of_dvd_of_pos hd (NeZero.pos q)
  have prodq : d*(q/d)=q := Nat.mul_div_cancel' hd
  let S := {i : ZMod q // d ∣ i.val}
  let valAt (j : Fin (q/d)) := d*j.val
  have lt (j : Fin (q/d)) : valAt j < q := prodq ▸ Nat.mul_lt_mul_of_pos_left j.isLt dp
  let index (j : Fin (q/d)) : S :=
    ⟨(valAt j : ZMod q), by rw [ZMod.val_natCast,Nat.mod_eq_of_lt (lt j)]; exact dvd_mul_right ..⟩
  have card : Fintype.card S = q/d := by
    have bij : Function.Bijective index := by
      constructor
      · intro i j h
        have h' := congrArg (fun r : S => r.val.val) h
        simp only [index,ZMod.val_natCast,Nat.mod_eq_of_lt (lt _),valAt] at h'
        exact Fin.ext (Nat.eq_of_mul_eq_mul_left dp h')
      · rintro ⟨i,hi⟩
        obtain ⟨k,hk⟩ := hi
        have kl : k < q/d := by
          apply Nat.lt_of_mul_lt_mul_left (a := d)
          rw [← hk,prodq]; exact i.val_lt
        refine ⟨⟨k,kl⟩,Subtype.ext ?_⟩
        change ((d*k:ℕ):ZMod q) = i
        rw [← hk,ZMod.natCast_zmod_val]
    simpa using (Fintype.card_congr (Equiv.ofBijective index bij)).symm
  have hh : (univ.filter (fun i : ZMod q => d ∣ i.val)).card = q/d := by
    simpa [S,Fintype.card_subtype] using card
  simp only [mass,flag,ite_mul,one_mul,zero_mul,← Finset.sum_filter,Finset.sum_const,
    nsmul_eq_mul,hh]

private noncomputable def centered (r : ZMod q) :=
  ZMod.LFunction (fun j => (if j=r then (1:ℂ) else 0) - 1/q)

private theorem centeredAnalytic (r : ZMod q) (s : ℂ) : AnalyticAt ℂ (centered r) s := by
  apply Differentiable.analyticAt
  apply ZMod.differentiable_LFunction_of_sum_zero
  simp [Finset.sum_sub_distrib,ZMod.card,NeZero.ne q]

private theorem centeredEq (r : ZMod q) {s : ℂ} (hs : 1 < s.re) :
    centered r s = progression r s - riemannZeta s/q := by
  have hz : ZMod.LFunction (fun _ : ZMod q => (1:ℂ)) s = riemannZeta s := by
    rw [ZMod.LFunction_eq_LSeries _ hs]; exact LSeries_one_eq_riemannZeta hs
  rw [← hz]
  simp only [centered,progression,ZMod.LFunction,sub_mul,Finset.sum_sub_distrib,
    ← Finset.mul_sum,mul_sub,one_mul]
  ring

private noncomputable def remainder (q : ℕ) [NeZero q] (a : ℕ) (s : ℂ) :=
  triple a (centered (q := q) · s) (centered · s) (centered · s)

private theorem remainderAnalytic (a : ℕ) (s : ℂ) : AnalyticAt ℂ (remainder q a) s := by
  unfold remainder triple
  apply Finset.analyticAt_fun_sum
  intro i _
  apply Finset.analyticAt_fun_sum
  intro j _
  apply Finset.analyticAt_fun_sum
  intro k _
  exact (((analyticAt_const.mul (centeredAnalytic i s)).mul (centeredAnalytic j s)).mul
    (centeredAnalytic k s))

private noncomputable def polar (d e : ℕ) (s : ℂ) :=
  3*((d:ℂ)^(-s))*((e:ℂ)^(-s))-3*((d:ℂ)^(-s))/(e:ℂ)+1/((d:ℂ)*e)

private theorem decompose (a : ℕ) {s : ℂ} (hs : 1 < s.re) :
    series (q := q) a s = remainder q a s +
    ∑ d ∈ q.divisors, ∑ e ∈ q.divisors, weight q a d e * riemannZeta s ^ 3 * polar d e s := by
  let z := riemannZeta s
  let f := fun i : ZMod q => progression i s
  let b := fun _ : ZMod q => z/q
  have hc (d : ℕ) (hd : d ∈ q.divisors) : mass d b = z/d := by
    have hd' := Nat.dvd_of_mem_divisors hd
    have dn := (Nat.pos_of_dvd_of_pos hd' (NeZero.pos q)).ne'
    rw [massConst hd',Nat.cast_div_charZero hd']
    field_simp [(Nat.cast_ne_zero.mpr (NeZero.ne q) : (q:ℂ) ≠ 0)]
  have hf (d : ℕ) (hd : d ∈ q.divisors) : mass d f = (d:ℂ)^(-s)*z :=
    massProgression (Nat.dvd_of_mem_divisors hd) hs
  have he : (f-b) = (fun i : ZMod q => centered i s) := funext fun i => (centeredEq i hs).symm
  change triple a f f f = _
  rw [splitTriple a f z]
  change triple a (f-b) (f-b) (f-b) + 3*z*rect a f f-3*z*rect a f b+z*rect a b b = _
  rw [he,← remainder,rectangles,rectangles,rectangles]
  simp_rw [Finset.mul_sum]
  rw [add_sub_assoc,add_assoc]
  congr 1
  simp_rw [← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  apply Finset.sum_congr rfl
  intro e he'
  rw [hc d hd,hc e he',hf d hd,hf e he']
  dsimp [polar,z]
  ring

private theorem regAnalytic : AnalyticAt ℂ reg 1 := by
  apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have hn : s ≠ 1 := hs
    apply DifferentiableAt.congr_of_eventuallyEq (f := fun s : ℂ => (s-1)*riemannZeta s)
    · exact (differentiableAt_id.sub_const _).mul (differentiableAt_riemannZeta hn)
    · filter_upwards [eventually_ne_nhds hn] with t ht using if_neg ht
  · have eq : reg = Function.update (fun s : ℂ => (s-1)*riemannZeta s) 1 1 := by
      funext s
      by_cases hs : s=1 <;> simp [reg,hs,Function.update_of_ne]
    rw [eq,continuousAt_update_same]
    exact riemannZeta_residue_one

private noncomputable def base (z s : ℂ) := reg s ^ 3 * Complex.exp ((s-1)*z) / s

private theorem baseAnalytic (z : ℂ) : AnalyticAt ℂ (base z) 1 := by
  unfold base
  exact ((regAnalytic.pow 3).mul (by fun_prop)).div analyticAt_id one_ne_zero

private theorem shift {d : ℕ} (hd : 0 < d) (s : ℂ) :
    (d:ℂ)^(-s) = Complex.exp (-(s-1)*(Real.log d : ℝ)) / (d:ℂ) := by
  have hn : (d:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [Complex.cpow_def_of_ne_zero hn,eq_div_iff hn,
    show (d:ℂ)=Complex.exp (Complex.log d) from (Complex.exp_log hn).symm]
  rw [← Complex.exp_add,Complex.ofReal_log (by positivity)]
  simp only [Complex.exp_log hn,Complex.ofReal_natCast]
  congr 1
  ring

private theorem baseTerm (t : ℝ) {s : ℂ} (hs : 1 < s.re) {d e : ℕ} (hd : 0<d) (he : 0<e) :
    (s-1)^3 * Complex.exp ((s-1)*(t:ℂ)) / s * (riemannZeta s ^ 3 * polar d e s) =
    (3*base ((t-Real.log d-Real.log e : ℝ):ℂ) s -
    3*base ((t-Real.log d : ℝ):ℂ) s + base (t:ℂ) s) / ((d:ℂ)*e) := by
  have hn : s ≠ 1 := fun h => by simpa [h] using hs
  have E (z w : ℂ) : Complex.exp ((s-1)*(z-w)) =
      Complex.exp ((s-1)*z)*Complex.exp (-(s-1)*w) := by
    rw [← Complex.exp_add]; congr 1; ring
  simp only [base,reg,if_neg hn,Complex.ofReal_sub,E,polar,shift hd,shift he]
  ring

private structure Jet (f : ℂ → ℂ) (a b c : ℂ) : Prop where
  analytic : AnalyticAt ℂ f 1
  value : f 1 = a
  first : deriv f 1 = b
  second : iteratedDeriv 2 f 1 = 2*c

private theorem Jet.mul {f g : ℂ → ℂ} {a b c u v w : ℂ} (hf : Jet f a b c) (hg : Jet g u v w) :
    Jet (fun s => f s*g s) (a*u) (b*u+a*v) (c*u+b*v+a*w) := by
  refine ⟨hf.analytic.mul hg.analytic,by rw [hf.value,hg.value],?_,?_⟩
  · rw [deriv_fun_mul hf.analytic.differentiableAt hg.analytic.differentiableAt,
      hf.value,hg.value,hf.first,hg.first]
  · rw [iteratedDeriv_fun_mul hf.analytic.contDiffAt hg.analytic.contDiffAt]
    norm_num [Finset.sum_range_succ,Nat.choose,iteratedDeriv_one,hf.value,hg.value,
      hf.first,hg.first,hf.second,hg.second] <;> ring

private theorem jetReg : Jet reg 1 gamma0 (-gamma1) := by
  exact ⟨regAnalytic,by simp [reg],rfl,by simp [gamma1,iteratedDeriv_succ']; ring⟩

private theorem jetExp (z : ℂ) : Jet (fun s : ℂ => Complex.exp ((s-1)*z)) 1 z (z^2/2) := by
  let f := fun s : ℂ => Complex.exp ((s-1)*z)
  have h (s : ℂ) : HasDerivAt f (f s*z) s := by
    simpa [f] using (((hasDerivAt_id s).sub_const 1).mul_const z).cexp
  have eq : deriv f = fun s => f s*z := funext fun s => (h s).deriv
  change Jet f _ _ _
  refine ⟨by dsimp [f]; fun_prop,by simp [f],by simp [eq,f],?_⟩
  rw [show 2 = 1+1 by rfl, iteratedDeriv_succ',iteratedDeriv_one,eq,
    ((h 1).mul_const z).deriv]
  simp [f]; ring

private theorem jetInv : Jet (fun s : ℂ => s⁻¹) 1 (-1) 1 := by
  refine ⟨analyticAt_id.inv one_ne_zero,by simp,by simp [deriv_inv'],?_⟩
  rw [show 2 = 1+1 by rfl,iteratedDeriv_succ',iteratedDeriv_one,deriv_inv']
  have h := ((((hasDerivAt_id (1:ℂ)).pow 2).inv (by norm_num : (1:ℂ)^2 ≠ 0)).neg).deriv
  simpa using h

private theorem secondBase (z : ℂ) : iteratedDeriv 2 (base z) 1 = 2*quadratic z := by
  have h := ((((jetReg.mul jetReg).mul jetReg).mul (jetExp z)).mul jetInv).second
  unfold base quadratic
  simp only [div_eq_mul_inv,pow_succ,pow_zero,one_mul] at h ⊢
  rw [h]
  ring

private noncomputable def tailTerm (q : ℕ) [NeZero q] (a : ℕ) (t : ℝ) (s : ℂ) :=
  (s-1)^3 * Complex.exp ((s-1)*(t:ℂ)) / s * remainder q a s

private theorem tailAn (a : ℕ) (t : ℝ) : AnalyticAt ℂ (tailTerm q a t) 1 := by
  unfold tailTerm
  exact (((by fun_prop : AnalyticAt ℂ (fun s : ℂ => (s-1)^3 * Complex.exp ((s-1)*(t:ℂ))) 1)).div
    analyticAt_id one_ne_zero |>.mul (remainderAnalytic a 1))

private theorem secondTail (a : ℕ) (t : ℝ) : iteratedDeriv 2 (tailTerm q a t) 1 = 0 := by
  let g := fun s : ℂ => Complex.exp ((s-1)*(t:ℂ)) / s * remainder q a s
  have hg : AnalyticAt ℂ g 1 :=
    ((by fun_prop : AnalyticAt ℂ (fun s : ℂ => Complex.exp ((s-1)*(t:ℂ))) 1).div
      analyticAt_id one_ne_zero).mul (remainderAnalytic a 1)
  let u := fun s : ℂ => s-1
  have ju : Jet u 0 1 0 := by
    refine ⟨by dsimp [u]; fun_prop,by simp [u],((hasDerivAt_id _).sub_const _).deriv,?_⟩
    rw [show 2=1+1 by rfl,iteratedDeriv_succ',iteratedDeriv_one,
      show deriv u = fun _ => 1 from funext fun s => ((hasDerivAt_id s).sub_const 1).deriv]
    simp
  have jg : Jet g (g 1) (deriv g 1) (iteratedDeriv 2 g 1/2) :=
    ⟨hg,rfl,rfl,by ring⟩
  have eq : tailTerm q a t = fun s => u s*u s*u s*g s := by
    funext s; unfold tailTerm; dsimp [u,g]; ring
  rw [eq]
  simpa only [zero_mul,mul_zero,one_mul,add_zero,zero_add] using
    (((ju.mul ju).mul ju).mul jg).second

private noncomputable def summand (q a d e : ℕ) (t : ℝ) (s : ℂ) :=
  weight q a d e / ((d:ℂ)*e) * (3*base ((t-Real.log d-Real.log e : ℝ):ℂ) s -
    3*base ((t-Real.log d : ℝ):ℂ) s + base (t:ℂ) s)

private theorem summandAn (q a d e : ℕ) (t : ℝ) : AnalyticAt ℂ (summand q a d e t) 1 := by
  unfold summand
  exact analyticAt_const.mul (((analyticAt_const.mul (baseAnalytic _)).sub
    (analyticAt_const.mul (baseAnalytic _))).add (baseAnalytic _))

private theorem secondSummand (q a d e : ℕ) (t : ℝ) :
    iteratedDeriv 2 (summand q a d e t) 1 = 2 * (weight q a d e / ((d:ℂ)*e) *
    (3*quadratic ((t-Real.log d-Real.log e : ℝ):ℂ) -
    3*quadratic ((t-Real.log d : ℝ):ℂ) + quadratic (t:ℂ))) := by
  unfold summand
  have h (z : ℂ) : AnalyticAt ℂ (fun s => 3*base z s) 1 := analyticAt_const.mul (baseAnalytic z)
  let u : ℂ := ((t-Real.log d-Real.log e : ℝ):ℂ)
  let v : ℂ := ((t-Real.log d : ℝ):ℂ)
  have huv : AnalyticAt ℂ (fun s => 3*base u s - 3*base v s) 1 := (h u).sub (h v)
  rw [iteratedDeriv_const_mul_field,iteratedDeriv_fun_add huv.contDiffAt (baseAnalytic (t:ℂ)).contDiffAt,
    iteratedDeriv_fun_sub (h u).contDiffAt (h v).contDiffAt]
  dsimp [u,v]
  simp only [iteratedDeriv_const_mul_field,secondBase]
  ring

private theorem result (a : ℕ) (t : ℝ) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H 1 ∧
      (∀ s : ℂ, 1 < s.re → H s = (s-1)^3 * Complex.exp ((s-1)*(t : ℂ)) / s * series (q := q) a s) ∧
      deriv (deriv H) 1 / 2 = answer q a t := by
  let V := fun s : ℂ => ∑ d ∈ q.divisors, ∑ e ∈ q.divisors, summand q a d e t s
  have row (d : ℕ) : AnalyticAt ℂ (fun s => ∑ e ∈ q.divisors, summand q a d e t s) 1 :=
    Finset.analyticAt_fun_sum _ fun e _ => summandAn q a d e t
  have va : AnalyticAt ℂ V 1 := Finset.analyticAt_fun_sum _ fun d _ => row d
  refine ⟨fun s => tailTerm q a t s + V s,(tailAn a t).add va,?_,?_⟩
  · intro s hs
    rw [decompose a hs,mul_add]
    apply congrArg ((tailTerm q a t s) + ·)
    dsimp [V]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    apply Finset.sum_congr rfl
    intro e he
    have h := baseTerm t hs (Nat.pos_of_mem_divisors hd) (Nat.pos_of_mem_divisors he)
    unfold summand
    calc
      _ = weight q a d e * ((3 * base ((t-Real.log d-Real.log e : ℝ):ℂ) s -
        3 * base ((t-Real.log d : ℝ):ℂ) s + base (t:ℂ) s) / ((d:ℂ)*e)) := by ring
      _ = _ := by rw [← h]; ring
  · rw [← iteratedDeriv_one,← iteratedDeriv_succ',
      iteratedDeriv_fun_add (tailAn a t).contDiffAt va.contDiffAt,secondTail,zero_add]
    unfold V
    rw [iteratedDeriv_fun_sum fun d _ => (row d).contDiffAt]
    have hr (d : ℕ) := iteratedDeriv_fun_sum (n := 2) (I := q.divisors) (fun e _ => (summandAn q a d e t).contDiffAt)
    simp_rw [hr,secondSummand]
    simp only [← Finset.mul_sum]
    unfold answer
    ring

end OMA.DivisorTwist

theorem OMA.solution : type_of% @OMA.S_mo_449805.main := by
  intro q inst a t
  exact OMA.DivisorTwist.result a t

