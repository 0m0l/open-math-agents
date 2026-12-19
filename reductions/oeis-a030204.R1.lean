import OMAStatements.S_oeis_a030204
open Real
namespace OMA.R_oeis_a030204_R1
open OMA.S_oeis_a030204

lemma eval4 : (∫ x : ℝ in 0..1, (1+x^2)⁻¹) = π/4 := by
  simp [ integral_inv_one_add_sq, arctan_one]
lemma eval8 : (∫ x : ℝ in 0..1, (1-x^2)/(1+x^4)) = log (1+sqrt 2)/sqrt 2 := by
  let r := sqrt 2
  have hr : 0 < r := by dsimp [r]; positivity
  have h2 : r^2 = 2 := Real.sq_sqrt (by norm_num)
  let F := fun x : ℝ => (log (x^2+r*x+1) - log (x^2-r*x+1))/(2*r)
  have hp (x:ℝ) : 0 < x^2+r*x+1 := by nlinarith [sq_nonneg (x+r/2)]
  have hn (x:ℝ) : 0 < x^2-r*x+1 := by nlinarith [sq_nonneg (x-r/2)]
  have hd (x:ℝ) : HasDerivAt F ((1-x^2)/(1+x^4)) x := by
    have d1 := (((hasDerivAt_id x).pow 2).add ((hasDerivAt_id x).const_mul r)).add_const 1
    have d2 := (((hasDerivAt_id x).pow 2).sub ((hasDerivAt_id x).const_mul r)).add_const 1
    have e := ((d1.log (hp x).ne').sub (d2.log (hn x).ne')).div_const (2*r)
    have hdv : ((1-x^2)/(1+x^4)) =
        ((2*x+r)/(x^2+r*x+1)-(2*x-r)/(x^2-r*x+1))/(2*r) := by
      have hprod : (x^2+r*x+1)*(x^2-r*x+1) = 1+x^4 := by
        linear_combination -x^2*h2
      have hnum : (2*x+r)*(x^2-r*x+1)-(x^2+r*x+1)*(2*x-r) = (1-x^2)*(2*r) := by ring
      rw [div_sub_div (2*x+r) (2*x-r) (hp x).ne' (hn x).ne',hnum,hprod]
      field_simp [hr.ne']
    rw [hdv]
    simpa [F,Pi.pow_apply] using e
  have hval : (∫ x : ℝ in 0..1, (1-x^2)/(1+x^4)) = F 1 - F 0 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hd x) (Continuous.intervalIntegrable (by fun_prop (disch := (intros; positivity))) _ _)
  rw [hval]
  have hratio : (2+r)/(2-r)=(1+r)^2 := by
    have ht : 0 < 2-r := by nlinarith
    rw [div_eq_iff ht.ne']; linear_combination (r:ℝ)*h2
  simp only [F,one_pow,mul_one,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add,
    sub_zero,log_one,sub_self,zero_div]
  rw [show 1+r+1=2+r by ring,show 1-r+1=2-r by ring,
    ← Real.log_div (by positivity) (by nlinarith),hratio,Real.log_pow]
  dsimp [r]; ring
lemma evalm8 : (∫ x : ℝ in 0..1, (1+x^2)/(1+x^4)) = π / (2*sqrt 2) := by
  let r := sqrt 2
  have hr : 0 < r := by dsimp [r]; positivity
  have h2 : r^2 = 2 := Real.sq_sqrt (by norm_num)
  let F := fun x : ℝ => (arctan (r*x+1)+arctan (r*x-1))/r
  have hd (x : ℝ) : HasDerivAt F ((1+x^2)/(1+x^4)) x := by
    have d := (hasDerivAt_id x).const_mul r
    have e := (((d.add_const 1).arctan).add ((d.sub_const 1).arctan)).div_const r
    have hdv : ((1+x^2)/(1+x^4)) =
        (1/(1+(r*x+1)^2)*r + 1/(1+(r*x-1)^2)*r)/r := by
      field_simp [hr.ne', (by positivity : 1+x^4≠0), (by positivity : 1+(r*x+1)^2≠0),
        (by positivity : 1+(r*x-1)^2≠0)]
      try field_simp [hr.ne', (by positivity : 1+(r*x+1)^2≠0),(by positivity : 1+(r*x-1)^2≠0)]
      grind +ring only
    rw [hdv]
    simpa [F] using e
  have hval : (∫ x : ℝ in 0..1, (1+x^2)/(1+x^4)) = F 1 - F 0 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hd x) (Continuous.intervalIntegrable (by fun_prop (disch := (intros; positivity))) _ _)
  rw [hval]
  have hinv : r-1 = (r+1)⁻¹ := by
    field_simp
    nlinarith
  simp only [F,mul_one,mul_zero,zero_add,zero_sub,arctan_neg,add_neg_cancel,zero_div,sub_zero]
  rw [hinv,arctan_inv_of_pos (by positivity)]
  dsimp [r]; ring
open Finset Filter
open scoped Topology

/-- Finch's mean-square theorem and its common-cutoff Euler product, from section 2.1 of
Powers of Euler's q-Series. The factor 3/4 at 2 is compensated by the prefactor 16/3. -/
def H1 : Prop :=
  let ff (p : ℕ) : ℝ :=
    if p=2 then 3/4 else if p%8=1 then (1+(p:ℝ)⁻¹)/(1-(p:ℝ)⁻¹)^2 else (1+(p:ℝ)⁻¹)⁻¹
  let primeProduct (g : ℕ → ℝ) (n : ℕ) := ∏ p ∈ n.primesBelow, g p
  ∃ C : ℝ,
    Asymptotics.IsEquivalent atTop (fun n : ℕ => ∑ k ∈ Icc 1 n, ((a k : ℝ))^2)
      (fun n : ℕ => C*n) ∧
    Tendsto (fun n => (16/3:ℝ) * primeProduct ff n) atTop (𝓝 C)

/-- Natural-prime-order Euler products at 1 for the three nonprincipal characters modulo 8.
The integrals are the generating integrals of their periodic values. -/
def H2 : Prop :=
  let sign8 (j : Fin 3) (p : ℕ) : ℝ :=
    if p = 2 then 0 else if p%8 = 1 then 1
    else if j.val = 0 then (if p%8 = 5 then 1 else -1)
    else if j.val = 1 then (if p%8 = 7 then 1 else -1)
    else (if p%8 = 3 then 1 else -1)
  let lf (j : Fin 3) (p : ℕ) : ℝ := (1 - sign8 j p * (p:ℝ)⁻¹)⁻¹
  let primeProduct (g : ℕ → ℝ) (n : ℕ) := ∏ p ∈ n.primesBelow, g p
  ∀ j : Fin 3,
    Tendsto (primeProduct (lf j)) atTop (𝓝 (if j.val=0 then (∫ x : ℝ in 0..1, (1+x^2)⁻¹) else if j.val=1 then (∫ x : ℝ in 0..1, (1-x^2)/(1+x^4)) else (∫ x : ℝ in 0..1, (1+x^2)/(1+x^4))))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a030204.main := by
  let sign8 (j : Fin 3) (p : ℕ) : ℝ :=
    if p = 2 then 0 else if p%8 = 1 then 1
    else if j.val = 0 then (if p%8 = 5 then 1 else -1)
    else if j.val = 1 then (if p%8 = 7 then 1 else -1)
    else (if p%8 = 3 then 1 else -1)
  let lf (j : Fin 3) (p : ℕ) : ℝ := (1 - sign8 j p * (p:ℝ)⁻¹)⁻¹
  let zf (p : ℕ) : ℝ := (1 - (p:ℝ)⁻¹^2)⁻¹
  let ff (p : ℕ) : ℝ :=
    if p=2 then 3/4 else if p%8=1 then (1+(p:ℝ)⁻¹)/(1-(p:ℝ)⁻¹)^2 else (1+(p:ℝ)⁻¹)⁻¹
  let primeProduct (g : ℕ → ℝ) (n : ℕ) := ∏ p ∈ n.primesBelow, g p
  have factor {p : ℕ} (hp : p.Prime) : ff p = lf 0 p * lf 1 p * lf 2 p / zf p := by
    by_cases htwo : p=2
    · subst p; norm_num [ff,lf,zf,sign8]
    have hodd := hp.eq_two_or_odd.resolve_left htwo
    have hres : p%8=1 ∨ p%8=3 ∨ p%8=5 ∨ p%8=7 := by omega
    have hx : (p:ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
    have hx' : 0 ≤ (p:ℝ)⁻¹ := by positivity
    have hm : 1-(p:ℝ)⁻¹ ≠ 0 := by linarith
    have ha : 1+(p:ℝ)⁻¹ ≠ 0 := by linarith
    rcases hres with h|h|h|h <;>
      norm_num [ff,lf,zf,sign8,htwo,h, sub_neg_eq_add,Fin.val_ofNat,show (2:ℕ) ≠ 0 by decide,show (2:ℕ) ≠ 1 by decide] <;>
      field_simp [hm,ha] <;> (try simp +decide) <;> ring
  have product_eq (n : ℕ) : primeProduct ff n =
      primeProduct (lf 0) n * primeProduct (lf 1) n * primeProduct (lf 2) n / primeProduct zf n := by
    simp only [primeProduct,←prod_mul_distrib,←prod_div_distrib]
    exact prod_congr rfl fun p hp => factor (Nat.prime_of_mem_primesBelow hp)
  have zeta_limit : Tendsto (primeProduct zf) atTop (𝓝 (π^2 / 6)) := by
    apply Filter.tendsto_ofReal_iff.mp
    have h := riemannZeta_eulerProduct (s:=(2:ℂ)) (by norm_num)
    rw [riemannZeta_two] at h
    simpa [primeProduct,zf,Function.comp_def,Complex.cpow_neg,Complex.cpow_ofNat,inv_pow] using h
  rintro ⟨C,hasym,hl⟩ hL
  change Tendsto (fun n => (16/3:ℝ) * primeProduct ff n) atTop (𝓝 C) at hl
  change ∀ j : Fin 3, Tendsto (primeProduct (lf j)) atTop (𝓝 (if j.val=0 then (∫ x : ℝ in 0..1, (1+x^2)⁻¹) else if j.val=1 then (∫ x : ℝ in 0..1, (1-x^2)/(1+x^4)) else (∫ x : ℝ in 0..1, (1+x^2)/(1+x^4)))) at hL
  have A : Tendsto (primeProduct (lf 0)) atTop (𝓝 (∫ x : ℝ in 0..1, (1+x^2)⁻¹)) := by simpa using hL 0
  have B : Tendsto (primeProduct (lf 1)) atTop (𝓝 (∫ x : ℝ in 0..1, (1-x^2)/(1+x^4))) := by simpa using hL 1
  have D : Tendsto (primeProduct (lf 2)) atTop (𝓝 (∫ x : ℝ in 0..1, (1+x^2)/(1+x^4))) := by simpa [Fin.val_ofNat] using hL 2
  have hx := ((A.mul B).mul D).div zeta_limit (by positivity)
  have he := Filter.Tendsto.const_mul (16/3:ℝ) hx
  simp only [product_eq] at hl
  have coeff := tendsto_nhds_unique hl he
  rw [eval4,eval8,evalm8] at coeff
  have hv : C=2*Real.log (1+Real.sqrt 2) := by
    rw [coeff]
    field_simp [Real.pi_ne_zero,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring
  simpa only [hv] using hasym

end OMA.R_oeis_a030204_R1
