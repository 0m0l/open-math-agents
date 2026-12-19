import OMAStatements.S_oeis_a218576

-- A218576. Isolate the simple Padovan denominator, then bound the analytic
-- factor by outward-rounded rational intervals and geometric tails.


open PowerSeries
open scoped PowerSeries
namespace OMA.S_oeis_a218576

theorem atab_length (n : ℕ) : (atab n).length = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [atab, List.length_append, ih]; rfl

theorem atab_getD (n k : ℕ) (h : k ≤ n) : (atab n).getD k 0 = a k := by
  induction n with
  | zero =>
    have hk : k=0 := by omega
    simp [hk,a]
  | succ n ih =>
    by_cases hk : k=n+1
    · simp [hk,a]
    · have hk' : k ≤ n := by omega
      rw [atab, List.getD_append]
      · exact ih hk'
      · rw [atab_length]; omega

theorem a_recurrence (n : ℕ) :
    a (n+1) * (n+1) =
      ∑ k ∈ Finset.Icc 1 (n+1), (k:ℚ) * l k * a (n+1-k) := by
  rw [a, atab]
  rw [List.getD_append_right]
  · rw [atab_length, Nat.sub_self]
    simp only [List.getD_cons_zero]
    have hn : ((n:ℚ)+1) ≠ 0 := by positivity
    rw [div_mul_cancel₀ _ hn]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_Icc.mp hk
    rw [atab_getD n _ (by omega)]
  · rw [atab_length]

theorem a_derivative :
    (d⁄dX ℚ) (mk a) = (d⁄dX ℚ) (mk l) * mk a := by
  ext n
  simp only [coeff_derivative, coeff_mk, coeff_mul]
  rw [a_recurrence n]
  refine Finset.sum_bij (fun k _ => (k-1,n+1-k)) ?_ ?_ ?_ ?_
  · intro k hk
    change (k-1,n+1-k) ∈ Finset.HasAntidiagonal.antidiagonal n
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    have := Finset.mem_Icc.mp hk
    omega
  · intro k hk j hj hh
    have h := congrArg Prod.fst hh
    have := Finset.mem_Icc.mp hk
    have := Finset.mem_Icc.mp hj
    dsimp at h
    omega
  · intro p hp
    change p ∈ Finset.HasAntidiagonal.antidiagonal n at hp
    have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    refine ⟨p.1+1, Finset.mem_Icc.mpr ⟨by omega,by omega⟩, ?_⟩
    apply Prod.ext <;> simp <;> omega
  · intro k hk
    have hk' := Finset.mem_Icc.mp hk
    have hk1 : k-1+1=k := by omega
    change (k:ℚ) * l k * a (n+1-k) = l (k-1+1) * (((k-1:ℕ):ℚ)+1) * a (n+1-k)
    rw [← Nat.cast_add_one, hk1, mul_comm (k:ℚ)]
    
end OMA.S_oeis_a218576


open PowerSeries
open scoped PowerSeries

namespace A218576Partial

theorem ode_unique {f g h : ℚ⟦X⟧} (hc : constantCoeff f = constantCoeff g)
    (hf : (d⁄dX ℚ) f = h*f) (hg : (d⁄dX ℚ) g = h*g) : f=g := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa only [coeff_zero_eq_constantCoeff_apply] using hc
    | succ n =>
      have af := congrArg (coeff n) hf
      have ag := congrArg (coeff n) hg
      simp only [coeff_derivative, coeff_mul] at af ag
      have hs :
          (∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, coeff x.1 h * coeff x.2 f) =
          (∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, coeff x.1 h * coeff x.2 g) := by
        apply Finset.sum_congr rfl
        intro x hx
        have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
        rw [ih x.2 (by omega)]
      apply mul_right_cancel₀ (show (n : ℚ)+1 ≠ 0 by positivity)
      rw [af, ag, hs]

theorem ode_product {f g h k : ℚ⟦X⟧}
    (hf : (d⁄dX ℚ) f = h*f) (hg : (d⁄dX ℚ) g = k*g) :
    (d⁄dX ℚ) (f*g) = (h+k)*(f*g) := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hf, hg]
  ring

theorem exp_substitution_ode {f : ℚ⟦X⟧}
    (hf : HasSubst f) :
    (d⁄dX ℚ) ((PowerSeries.exp ℚ).subst f) =
      ((d⁄dX ℚ) f) * (PowerSeries.exp ℚ).subst f := by
  rw [derivative_subst hf, derivative_exp, mul_comm]

end A218576Partial


open PowerSeries
open scoped PowerSeries
namespace A218576Partial

theorem geom_ode_of_inverse {p D : ℚ⟦X⟧}
    (hD : (1-p)*D = 1) :
    (d⁄dX ℚ) D = (((d⁄dX ℚ) p)*D)*D := by
  have h := congrArg ((d⁄dX ℚ)) hD
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_sub, derivative_one] at h
  have hh : (1-p)*((d⁄dX ℚ) D) = (d⁄dX ℚ) p*D := by
    linear_combination h
  calc
    (d⁄dX ℚ) D = ((1-p)*D)*((d⁄dX ℚ) D) := by rw [hD, one_mul]
    _ = ((1-p)*((d⁄dX ℚ) D))*D := by ring
    _ = _ := by rw [hh]

end A218576Partial


open PowerSeries
open scoped PowerSeries
namespace A218576Partial

theorem log_deriv_inverse :
    (1+(X:ℚ⟦X⟧)) * ((d⁄dX ℚ) (PowerSeries.log ℚ)) = 1 := by
  rw [PowerSeries.deriv_log, add_mul, one_mul]
  ext n
  have h :
      coeff n ((X:ℚ⟦X⟧) * mk (fun n => (-1:ℚ)^n)) =
        if 1 ≤ n then (-1:ℚ)^(n-1) else 0 := by
    rw [← pow_one (X:ℚ⟦X⟧), coeff_X_pow_mul']
    simp
  change coeff n (mk (fun n => (-1:ℚ)^n) +
    X * mk (fun n => (-1:ℚ)^n)) = coeff n (1:ℚ⟦X⟧)
  rw [map_add, coeff_mk, h]
  cases n with
  | zero => norm_num [coeff_one]
  | succ n => simp [coeff_one,pow_succ]

theorem neglog_substitution_ode {p D : ℚ⟦X⟧}
    (hp : HasSubst (-p))
    (hD : (1-p)*D = 1) :
    (d⁄dX ℚ) (-((PowerSeries.log ℚ).subst (-p))) =
       ((d⁄dX ℚ) p)*D := by
  let E := (((d⁄dX ℚ) (PowerSeries.log ℚ)).subst (-p))
  have hE : (1-p)*E = 1 := by
    have hh := congrArg (substAlgHom hp) log_deriv_inverse
    rw [map_mul,map_add,map_one,substAlgHom_X, ← sub_eq_add_neg] at hh
    simpa only [coe_substAlgHom,E] using hh
  have hED : E=D := by
    calc
      E = E*((1-p)*D) := by rw [hD,mul_one]
      _ = ((1-p)*E)*D := by ring
      _ = D := by rw [hE,one_mul]
  rw [map_neg,derivative_subst hp,map_neg]
  change -(E * -((d⁄dX ℚ) p)) = ((d⁄dX ℚ) p)*D
  rw [hED]
  ring

end A218576Partial


open PowerSeries
open scoped PowerSeries

namespace OMA.S_oeis_a218576

noncomputable def basePoly : ℚ⟦X⟧ := X^2 + X^3
noncomputable def modelDen : ℚ⟦X⟧ := (1-basePoly)⁻¹
noncomputable def modelK : ℚ⟦X⟧ := -((PowerSeries.log ℚ).subst (-basePoly))
noncomputable def modelH : ℚ⟦X⟧ := mk l - modelK
noncomputable def modelG : ℚ⟦X⟧ := (PowerSeries.exp ℚ).subst modelH

theorem basePoly_cc : constantCoeff basePoly = 0 := by simp [basePoly]
theorem modelDen_inverse : (1-basePoly)*modelDen = 1 := by
  have h : constantCoeff (1-basePoly : ℚ⟦X⟧) ≠ 0 := by simp [basePoly_cc]
  rw [mul_comm]
  exact (inv_eq_iff_mul_eq_one h).mp rfl

theorem modelH_cc : constantCoeff modelH = 0 := by
  have hp : MvPowerSeries.constantCoeff (-basePoly : ℚ⟦X⟧) = 0 := by
    rw [← PowerSeries.constantCoeff_eq]
    simp [basePoly_cc]
  have hc : PowerSeries.constantCoeff ((PowerSeries.log ℚ).subst (-basePoly)) = 0 := by
    rw [PowerSeries.constantCoeff_eq]
    exact constantCoeff_subst_eq_zero hp _ constantCoeff_log
  have hl : l 0 = 0 := by simp [l]
  rw [modelH, modelK, map_sub, map_neg, hc, neg_zero, sub_zero, ← coeff_zero_eq_constantCoeff_apply, coeff_mk, hl]

theorem model_factorization : mk a = modelG*modelDen := by
  apply A218576Partial.ode_unique (h := (d⁄dX ℚ) (mk l))
  · have hp : MvPowerSeries.constantCoeff modelH = 0 := by
      rw [← PowerSeries.constantCoeff_eq]
      exact modelH_cc
    have hg : constantCoeff modelG = 1 := by
      have hh := constantCoeff_subst_eq_zero hp (PowerSeries.exp ℚ - 1) (by simp)
      rw [subst_sub (HasSubst.of_constantCoeff_zero' modelH_cc)] at hh
      change MvPowerSeries.constantCoeff (_ - _) = 0 at hh
      rw [map_sub] at hh
      have hu : (PowerSeries.subst modelH (1:ℚ⟦X⟧))=1 := by
        rw [← coe_substAlgHom (HasSubst.of_constantCoeff_zero' modelH_cc), map_one]
      rw [hu,map_one] at hh
      exact sub_eq_zero.mp hh
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, map_mul, hg, one_mul]
    simp [a,atab,modelDen,constantCoeff_inv,basePoly_cc]
  · exact a_derivative
  · have hp : HasSubst (-basePoly) := by
      apply HasSubst.of_constantCoeff_zero'
      simp [basePoly_cc]
    have hK : (d⁄dX ℚ) modelK = (d⁄dX ℚ) basePoly * modelDen :=
      A218576Partial.neglog_substitution_ode hp modelDen_inverse
    have hG : (d⁄dX ℚ) modelG = ((d⁄dX ℚ) modelH)*modelG :=
      A218576Partial.exp_substitution_ode (HasSubst.of_constantCoeff_zero' modelH_cc)
    rw [A218576Partial.ode_product hG
      (A218576Partial.geom_ode_of_inverse (p:=basePoly) modelDen_inverse)]
    congr 1
    rw [← hK, modelH, map_sub, sub_add_cancel]

end OMA.S_oeis_a218576


open PowerSeries
open scoped PowerSeries
namespace A218576Partial

theorem neglog_coeff {p : ℚ⟦X⟧} (hp0 : constantCoeff p = 0) (j : ℕ) :
    coeff j (-((PowerSeries.log ℚ).subst (-p))) =
       ∑ n ∈ Finset.Icc 1 j, (coeff j (p^n))/(n:ℚ) := by
  have hp0' : constantCoeff (-p) = 0 := by simp [hp0]
  have hp : HasSubst (-p) := HasSubst.of_constantCoeff_zero' hp0'
  rw [map_neg, coeff_subst' hp, finsum_eq_finsetSum_of_support_subset _ (s := Finset.Icc 1 j), ← Finset.sum_neg_distrib]
  · apply Finset.sum_congr rfl
    intro n hn
    have hnz : n ≠ 0 := by have := Finset.mem_Icc.mp hn; omega
    rw [PowerSeries.coeff_log, if_neg hnz]
    have hh : (-p)^n = ((-1:ℚ)^n) • p^n := by
      rw [show -p = (-1:ℚ) • p by simp, smul_pow]
    rw [hh, map_smul]
    simp only [Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul, pow_succ]
    have hsq : (-1:ℚ)^n * (-1:ℚ)^n = 1 := by
      rw [← mul_pow]
      norm_num
    have hnq : (n:ℚ) ≠ 0 := by exact_mod_cast hnz
    field_simp
    rw [← pow_two] at hsq
    rw [hsq]
    nlinarith
  · intro n hn
    apply Finset.mem_Icc.mpr
    constructor
    · by_contra! hnz
      have e : n=0 := by omega
      subst n
      simp at hn
    · by_contra! hnj
      have hh : (j : ℕ∞) < ((-p)^n).order :=
        lt_of_lt_of_le (by exact_mod_cast hnj) (le_order_pow_of_constantCoeff_eq_zero n hp0')
      have hz := coeff_of_lt_order j hh
      simp [Function.mem_support,hz] at hn

end A218576Partial

namespace OMA.S_oeis_a218576
open scoped BigOperators

noncomputable def tPoly (n m : ℕ) : Polynomial ℚ :=
  ∏ k ∈ Finset.Icc 2 m,
    (1 + Polynomial.X ^ (n*k) * (1+Polynomial.X^k)^n)

noncomputable def hPoly (n m : ℕ) : Polynomial ℚ :=
  Polynomial.X^n + (Polynomial.X^n+(Polynomial.X^2+Polynomial.X^3)^n)*(tPoly n m - 1)

theorem term_split (n j : ℕ) (hj : 1 ≤ j) :
    Polynomial.X^n *
      (∏ k ∈ Finset.Icc 1 j, (1 + Polynomial.X ^ (n*k) * (1+Polynomial.X^k)^n : Polynomial ℚ)) -
       (Polynomial.X^2+Polynomial.X^3)^n = hPoly n j := by
  have hI : Finset.Icc 1 j = insert 1 (Finset.Icc 2 j) := by
    ext k
    simp only [Finset.mem_Icc,Finset.mem_insert]
    omega
  rw [hI, Finset.prod_insert (show 1 ∉ Finset.Icc 2 j by simp), hPoly,tPoly]
  simp only [Nat.mul_one, pow_one]
  have he : (Polynomial.X^2+Polynomial.X^3:Polynomial ℚ)^n =
       Polynomial.X^n * (Polynomial.X^n * (1+Polynomial.X)^n) := by
    rw [show (Polynomial.X^2+Polynomial.X^3:Polynomial ℚ) =
        Polynomial.X * (Polynomial.X*(1+Polynomial.X)) by ring]
    rw [mul_pow,mul_pow]
  rw [he]
  ring

theorem modelH_coeff (j : ℕ) :
    PowerSeries.coeff j modelH =
      ∑ n ∈ Finset.Icc 1 j, (hPoly n j).coeff j / (n:ℚ) := by
  rw [modelH,map_sub,coeff_mk,modelK,A218576Partial.neglog_coeff basePoly_cc,l]
  rw [Polynomial.finsetSum_coeff, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  change ((Polynomial.C ((n:ℚ)⁻¹) * _ * _ : Polynomial ℚ).coeff j) - _ = _
  rw [mul_assoc,Polynomial.coeff_C_mul]
  have h := Finset.mem_Icc.mp hn
  have he : PowerSeries.coeff j (basePoly^n) =
      ((Polynomial.X^2+Polynomial.X^3:Polynomial ℚ)^n).coeff j := by
    rw [← Polynomial.coeff_coe]
    simp [basePoly, map_pow, map_add]
  rw [he, ← term_split n j (by omega), Polynomial.coeff_sub]
  ring

end OMA.S_oeis_a218576

namespace OMA.S_oeis_a218576
open scoped BigOperators

def CoeffNN (f : Polynomial ℚ) : Prop := ∀ i, 0 ≤ f.coeff i

theorem cnn_one : CoeffNN (1:Polynomial ℚ) := by
  intro i
  simp [Polynomial.coeff_one]
  split <;> norm_num

theorem cnn_X : CoeffNN (Polynomial.X:Polynomial ℚ) := by
  intro i
  simp [Polynomial.coeff_X]
  split <;> norm_num

theorem cnn_add {p q : Polynomial ℚ} (hp : CoeffNN p) (hq : CoeffNN q) :
    CoeffNN (p+q) := fun n => by
  rw [Polynomial.coeff_add]
  exact add_nonneg (hp n) (hq n)

theorem cnn_mul {p q : Polynomial ℚ} (hp : CoeffNN p) (hq : CoeffNN q) :
    CoeffNN (p*q) := fun n => by
  rw [Polynomial.coeff_mul]
  exact Finset.sum_nonneg fun ij _ => mul_nonneg (hp _) (hq _)

theorem cnn_pow {p : Polynomial ℚ} (hp : CoeffNN p) (m : ℕ) : CoeffNN (p^m) := by
  induction m with
  | zero => simpa using cnn_one
  | succ m ih => rw [pow_succ]; exact cnn_mul ih hp

theorem cnn_prod_remainder (s : Finset ℕ) (f : ℕ → Polynomial ℚ)
    (hf : ∀ j, CoeffNN (f j)) :
    CoeffNN (∏ j ∈ s, (1+f j)) ∧ CoeffNN ((∏ j ∈ s, (1+f j))-1) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty,sub_self]
    exact ⟨cnn_one, fun i => by simp⟩
  | insert j s hjs ih =>
    rw [Finset.prod_insert hjs]
    constructor
    · exact cnn_mul (cnn_add cnn_one (hf j)) ih.1
    · have he : (1+f j)*(∏ j ∈ s,(1+f j))-1 =
          ((∏ j ∈ s,(1+f j))-1) + f j*(∏ j ∈ s,(1+f j)) := by ring
      rw [he]
      exact cnn_add ih.2 (cnn_mul (hf j) ih.1)

theorem tPoly_nonneg (n m : ℕ) :
    CoeffNN (tPoly n m) ∧ CoeffNN (tPoly n m-1) := by
  apply cnn_prod_remainder
  intro k
  exact cnn_mul (cnn_pow cnn_X _) (cnn_pow (cnn_add cnn_one (cnn_pow cnn_X _)) _)

theorem hPoly_nonneg (n m : ℕ) : CoeffNN (hPoly n m) := by
  unfold hPoly
  exact cnn_add (cnn_pow cnn_X _) (cnn_mul (cnn_add (cnn_pow cnn_X _)
    (cnn_pow (cnn_add (cnn_pow cnn_X _) (cnn_pow cnn_X _)) _)) (tPoly_nonneg n m).2)

theorem modelH_nonneg (j : ℕ) : 0 ≤ PowerSeries.coeff j modelH := by
  rw [modelH_coeff]
  exact Finset.sum_nonneg fun n _ => div_nonneg (hPoly_nonneg n j j) (by positivity)

end OMA.S_oeis_a218576

namespace OMA.S_oeis_a218576
open scoped BigOperators

theorem hPoly_succ (n m : ℕ) (hm : 1 ≤ m) :
    hPoly n (m+1) = hPoly n m +
      Polynomial.X^(n*(m+1)) * ((1+Polynomial.X^(m+1))^n *
          (tPoly n m * (Polynomial.X^n+(Polynomial.X^2+Polynomial.X^3)^n))) := by
  have hI : Finset.Icc 2 (m+1) = insert (m+1) (Finset.Icc 2 m) := by
    ext i
    simp only [Finset.mem_Icc,Finset.mem_insert]
    omega
  have hmem : m+1 ∉ Finset.Icc 2 m := by simp
  unfold hPoly
  conv_lhs => rw [tPoly,hI,Finset.prod_insert hmem]
  unfold tPoly
  ring

theorem hPoly_small_degree (n m j : ℕ) (hj : j<n) :
    (hPoly n m).coeff j = 0 := by
  have hPow : (Polynomial.X^2+Polynomial.X^3:Polynomial ℚ)^n =
     Polynomial.X^n*(Polynomial.X*(1+Polynomial.X))^n := by
    rw [show (Polynomial.X^2+Polynomial.X^3:Polynomial ℚ) =
      Polynomial.X*(Polynomial.X*(1+Polynomial.X)) by ring,mul_pow]
  have he : hPoly n m = Polynomial.X^n *
      (1+(1+(Polynomial.X*(1+Polynomial.X))^n)*(tPoly n m-1)) := by
    rw [hPoly,hPow]
    ring
  rw [he,Polynomial.coeff_X_pow_mul']
  simp [not_le.mpr hj]

theorem hPoly_succ_coeff (n m j : ℕ) (hn : 1 ≤ n) :
    (hPoly n m).coeff j ≤ (hPoly n (m+1)).coeff j ∧
    (j ≤ m → (hPoly n m).coeff j = (hPoly n (m+1)).coeff j) := by
  by_cases hm : 1 ≤ m
  · rw [hPoly_succ n m hm, Polynomial.coeff_add]
    constructor
    · apply le_add_of_nonneg_right
      exact cnn_mul (cnn_pow cnn_X _) (cnn_mul (cnn_pow (cnn_add cnn_one (cnn_pow cnn_X _)) _)
        (cnn_mul (tPoly_nonneg n m).1 (cnn_add (cnn_pow cnn_X _)
          (cnn_pow (cnn_add (cnn_pow cnn_X _) (cnn_pow cnn_X _)) _)))) _
    · intro hj
      rw [Polynomial.coeff_X_pow_mul']
      have hNj : j < n*(m+1) := by
        calc
          j < 1*(m+1) := by omega
          _ ≤ n*(m+1) := Nat.mul_le_mul_right _ hn
      simp [not_le.mpr hNj]
  · have hm0 : m=0 := by omega
    subst m
    have h0 : Finset.Icc 2 (0:ℕ) = ∅ := Finset.Icc_eq_empty (by decide)
    have h1 : Finset.Icc 2 (1:ℕ) = ∅ := Finset.Icc_eq_empty (by decide)
    simp [hPoly,tPoly,h0,h1]

noncomputable def HTrunc (m : ℕ) : Polynomial ℚ :=
  ∑ n ∈ Finset.Icc 1 m, Polynomial.C ((n:ℚ)⁻¹)*hPoly n m

theorem HTrunc_coeff (m j : ℕ) :
    (HTrunc m).coeff j = ∑ n ∈ Finset.Icc 1 m, (hPoly n m).coeff j / (n:ℚ) := by
  simp [HTrunc,Polynomial.coeff_C_mul,div_eq_mul_inv,mul_comm]

theorem HTrunc_nonneg (m j : ℕ) : 0 ≤ (HTrunc m).coeff j := by
  rw [HTrunc_coeff]
  exact Finset.sum_nonneg fun n _ => div_nonneg (hPoly_nonneg n m j) (by positivity)

theorem HTrunc_coeff_mono (j : ℕ) : Monotone (fun m => (HTrunc m).coeff j) := by
  apply monotone_nat_of_le_succ
  intro m
  simp only [HTrunc_coeff]
  have hI : Finset.Icc 1 (m+1) = insert (m+1) (Finset.Icc 1 m) := by
    ext i
    simp only [Finset.mem_Icc,Finset.mem_insert]
    omega
  rw [hI,Finset.sum_insert (show m+1 ∉ Finset.Icc 1 m by simp)]
  refine le_trans (Finset.sum_le_sum ?_) (le_add_of_nonneg_left ?_)
  · intro i hi
    exact div_le_div_of_nonneg_right (hPoly_succ_coeff i m j (Finset.mem_Icc.mp hi).1).1
      (by positivity)
  · exact div_nonneg (hPoly_nonneg _ _ _) (by positivity)

theorem HTrunc_stabilize (j m : ℕ) (hm : j ≤ m) : (HTrunc m).coeff j = PowerSeries.coeff j modelH := by
  induction m, hm using Nat.le_induction with
  | base => rw [HTrunc_coeff,modelH_coeff]
  | succ m hj ih =>
    rw [← ih,HTrunc_coeff,HTrunc_coeff]
    have hI : Finset.Icc 1 (m+1) = insert (m+1) (Finset.Icc 1 m) := by
      ext i
      simp only [Finset.mem_Icc,Finset.mem_insert]
      omega
    rw [hI,Finset.sum_insert (show m+1 ∉ Finset.Icc 1 m by simp),
      hPoly_small_degree _ _ j (by omega),zero_div,zero_add]
    apply Finset.sum_congr rfl
    intro n h
    rw [← (hPoly_succ_coeff n m j (Finset.mem_Icc.mp h).1).2 hj]

end OMA.S_oeis_a218576


open PowerSeries
namespace A218576Partial

noncomputable def weighted (r : ℝ) (f : ℚ⟦X⟧) (n : ℕ) : ℝ := (coeff n f : ℚ) * r^n

theorem weighted_mul (r : ℝ) (f g : ℚ⟦X⟧) (n : ℕ) :
    weighted r (f*g) n =
      ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n,
        weighted r f kl.1 * weighted r g kl.2 := by
  rw [weighted, coeff_mul, Rat.cast_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro kl hkl
  have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hkl
  rw [← he, pow_add, Rat.cast_mul]
  unfold weighted
  ring

theorem weighted_sum_mul (r : ℝ) {f g : ℚ⟦X⟧}
    (hf : Summable (fun n => ‖weighted r f n‖))
    (hg : Summable (fun n => ‖weighted r g n‖)) :
    Summable (fun n => ‖weighted r (f*g) n‖) ∧
      (∑' n, weighted r (f*g) n) =
      (∑' n, weighted r f n)*(∑' n, weighted r g n) := by
  simp_rw [weighted_mul]
  exact ⟨summable_norm_sum_mul_antidiagonal_of_summable_norm hf hg,
    (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf hg).symm⟩

end A218576Partial

open Filter Topology PowerSeries
namespace OMA.S_oeis_a218576

open A218576Partial

theorem weighted_polynomial (r : ℝ) (p : Polynomial ℚ) :
    Summable (weighted r (p:ℚ⟦X⟧)) ∧
      (∑' n, weighted r (p:ℚ⟦X⟧) n) = p.eval₂ (Rat.castHom ℝ) r := by
  have hzero (n : ℕ) (hn : n ∉ p.support) : weighted r (p:ℚ⟦X⟧) n = 0 := by
    simp [weighted,Polynomial.notMem_support_iff.mp hn]
  refine ⟨summable_of_hasFiniteSupport (p.support.finite_toSet.subset (fun n hn => by
    by_contra h; exact hn (hzero n h))), ?_⟩
  rw [tsum_eq_sum hzero, Polynomial.eval₂_eq_sum, Polynomial.sum]
  apply Finset.sum_congr rfl
  intro n _
  simp [weighted]

noncomputable def evalHT (r : ℝ) (m : ℕ) : ℝ :=
  (HTrunc m).eval₂ (Rat.castHom ℝ) r

theorem modelH_sum_bounds (r : ℝ) (hr : 0 ≤ r) {hi : ℝ}
    (hh : ∀ m, evalHT r m ≤ hi) :
    Summable (fun n => ‖weighted r modelH n‖) ∧
      (∑' n, weighted r modelH n) ≤ hi ∧
      ∀ m, evalHT r m ≤ ∑' n, weighted r modelH n := by
  have hpos (n : ℕ) : 0 ≤ weighted r modelH n :=
    mul_nonneg (by exact_mod_cast modelH_nonneg n) (pow_nonneg hr _)
  have hp (m n : ℕ) : 0 ≤ weighted r (HTrunc m : ℚ⟦X⟧) n :=
    mul_nonneg (by exact_mod_cast HTrunc_nonneg m n) (pow_nonneg hr _)
  have hle (m n : ℕ) : weighted r (HTrunc m : ℚ⟦X⟧) n ≤ weighted r modelH n := by
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr _)
    rw [Polynomial.coeff_coe]
    exact_mod_cast (calc
      (HTrunc m).coeff n ≤ (HTrunc (max m n)).coeff n := HTrunc_coeff_mono n (le_max_left _ _)
      _ = PowerSeries.coeff n modelH := HTrunc_stabilize n _ (le_max_right _ _))
  have hop (m : ℕ) : ∑ j ∈ Finset.range m, weighted r modelH j ≤ hi := by
    calc
      _ = ∑ j ∈ Finset.range m, weighted r (HTrunc m : ℚ⟦X⟧) j := by
        apply Finset.sum_congr rfl
        intro j hj
        unfold weighted
        rw [Polynomial.coeff_coe,HTrunc_stabilize j m (Nat.le_of_lt (Finset.mem_range.mp hj))]
      _ ≤ ∑' j, weighted r (HTrunc m : ℚ⟦X⟧) j :=
        (weighted_polynomial r _).1.sum_le_tsum _ (fun j _ => hp m j)
      _ = evalHT r m := (weighted_polynomial r _).2
      _ ≤ hi := hh m
  have hs := summable_of_sum_range_le hpos hop
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Real.norm_eq_abs,abs_of_nonneg (hpos _)] using hs
  · exact le_of_tendsto' hs.hasSum.tendsto_sum_nat hop
  · intro m
    unfold evalHT
    rw [← (weighted_polynomial r (HTrunc m)).2]
    exact (weighted_polynomial r _).1.tsum_le_tsum (hle m) hs

end OMA.S_oeis_a218576

namespace OMA.S_oeis_a218576
open scoped BigOperators

noncomputable def tk (r : ℝ) (k : ℕ) := r^k*(1+r^k)
noncomputable def pp (r : ℝ) (n K : ℕ) := ∏ k ∈ Finset.Icc 2 K, (1+tk r k ^ n)
noncomputable def stepH (r : ℝ) (n K : ℕ) :=
  (r^n+(r^n+1)*(pp r n K-1))/(n:ℝ)
noncomputable def realHT (r : ℝ) (N K : ℕ) :=
  ∑ n ∈ Finset.Icc 1 N, stepH r n K

theorem evalHT_eq (r : ℝ) (hroot : r^2+r^3=1) (m : ℕ) :
    evalHT r m = realHT r m m := by
  unfold evalHT HTrunc realHT
  simp only [Polynomial.eval₂_finsetSum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C]
  change (↑((n:ℚ)⁻¹):ℝ)*_ = _
  simp only [Rat.cast_inv,Rat.cast_natCast]
  unfold hPoly stepH pp tk tPoly
  simp only [Polynomial.eval₂_add,Polynomial.eval₂_pow,Polynomial.eval₂_X,
    Polynomial.eval₂_one,Polynomial.eval₂_sub,Polynomial.eval₂_finsetProd,Polynomial.eval₂_mul]
  simp only [hroot,one_pow, mul_pow, ← pow_mul, Nat.mul_comm]
  ring

theorem tk_nonneg {r : ℝ} (hr : 0 ≤ r) (k : ℕ) : 0 ≤ tk r k := by
  unfold tk
  positivity

theorem pp_ge_one {r : ℝ} (hr : 0 ≤ r) (n K : ℕ) : 1 ≤ pp r n K := by
  unfold pp
  exact Finset.one_le_prod fun k _ => by linarith [pow_nonneg (tk_nonneg hr k) n]

theorem stepH_nonneg {r : ℝ} (hr : 0 ≤ r) (n K : ℕ) : 0 ≤ stepH r n K := by
  unfold stepH
  exact div_nonneg (add_nonneg (pow_nonneg hr _) (mul_nonneg (by positivity) (by linarith [pp_ge_one hr n K]))) (by positivity)

theorem pp_mono {r : ℝ} (hr : 0 ≤ r) (n : ℕ) : Monotone (pp r n) := by
  intro K L hk
  unfold pp
  apply Finset.prod_le_prod_of_subset_of_one_le
  · intro k hk'; simp only [Finset.mem_Icc] at hk' ⊢; omega
  · intro k _; positivity [pow_nonneg (tk_nonneg hr k) n]
  · intro k _ _
    linarith [pow_nonneg (tk_nonneg hr k) n]

theorem stepH_mono {r : ℝ} (hr : 0 ≤ r) (n : ℕ) : Monotone (stepH r n) := by
  intro K L h
  unfold stepH
  have hx : 0 ≤ r^n+1 := by positivity
  exact div_le_div_of_nonneg_right (add_le_add (le_refl (r^n)) (mul_le_mul_of_nonneg_left
     (sub_le_sub_right (pp_mono hr n h) 1) hx)) (by positivity)

theorem realHT_mono {r : ℝ} (hr : 0 ≤ r) {N K M L : ℕ} (hN : N ≤ M) (hK : K ≤ L) :
    realHT r N K ≤ realHT r M L := by
  unfold realHT
  refine (Finset.sum_le_sum (fun n _ => stepH_mono hr n hK)).trans ?_
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n hn
    simp only [Finset.mem_Icc] at hn ⊢
    omega
  · intro n _ _
    exact stepH_nonneg hr n L

end OMA.S_oeis_a218576


namespace A218576Partial
open scoped BigOperators

theorem geom_Icc_le {x : ℝ} (h0 : 0≤x) (h1 : x<1) (a b : ℕ) :
    ∑ n ∈ Finset.Icc a b, x^n ≤ x^a/(1-x) := by
  have hh : Finset.Icc a b = Finset.Ico a (b+1) := by
    ext j; simp only [Finset.mem_Icc,Finset.mem_Ico]; omega
  rw [hh]
  exact geom_sum_Ico_le_of_lt_one h0 h1

theorem exp5_le : Real.exp 5 ≤ 150 := by
  have hre := (Real.exp_nat_mul 1 5)
  norm_num only [mul_one,Nat.cast_ofNat] at hre
  rw [hre]
  calc
    _ ≤ (2.719:ℝ)^5 := pow_le_pow_left₀ (Real.exp_nonneg _) (Real.exp_one_lt_d9.le.trans (by norm_num)) _
    _ ≤ _ := by norm_num

theorem exp_sub_one_bound (x : ℝ) : Real.exp x - 1 ≤ Real.exp x * x := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_nonneg x)
  rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_ne_zero _)] at h
  linarith only [h]

theorem prod_rem_bound (s : Finset ℕ) {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) :
    (∏ i ∈ s, (1+f i))-1 ≤ Real.exp (∑ i ∈ s, f i) * (∑ i ∈ s, f i) :=
  (sub_le_sub_right (Real.prod_one_add_le_exp_sum s hf) _).trans (exp_sub_one_bound _)

theorem prod_tail_bound (s t : Finset ℕ) (hst : s ⊆ t) {f : ℕ → ℝ}
    (hf : ∀ i, 0 ≤ f i) (h5 : ∑ i ∈ t, f i ≤ 5) :
    (∏ i ∈ t, (1+f i))-(∏ i ∈ s, (1+f i)) ≤ 150 * (∑ i ∈ t\s, f i) := by
  classical
  have hs : 0 ≤ ∏ i ∈ s, (1+f i) :=
    Finset.prod_nonneg fun i _ => add_nonneg zero_le_one (hf i)
  have hdiff : (∏ i ∈ t, (1+f i))-(∏ i ∈ s, (1+f i)) =
      (∏ i ∈ s, (1+f i))*((∏ i ∈ t\s, (1+f i))-1) := by
    rw [← Finset.prod_sdiff hst]; ring
  rw [hdiff]
  calc
    _ ≤ (∏ i ∈ s, (1+f i))*(Real.exp (∑ i ∈ t\s, f i) * (∑ i ∈ t\s, f i)) :=
      mul_le_mul_of_nonneg_left (prod_rem_bound (t\s) hf) hs
    _ ≤ Real.exp (∑ i ∈ s, f i)*(Real.exp (∑ i ∈ t\s, f i)*(∑ i ∈ t\s, f i)) :=
      mul_le_mul_of_nonneg_right (Real.prod_one_add_le_exp_sum s hf)
        (mul_nonneg (Real.exp_nonneg _) (Finset.sum_nonneg fun i _ => hf i))
    _ = Real.exp (∑ i ∈ t, f i) * (∑ i ∈ t\s, f i) := by
      rw [← mul_assoc, ← Real.exp_add,add_comm,Finset.sum_sdiff hst]
    _ ≤ _ := mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr h5).trans exp5_le)
      (Finset.sum_nonneg fun i _ => hf i)

end A218576Partial

namespace OMA.S_oeis_a218576
open A218576Partial
open scoped BigOperators

theorem geom_shift_Icc (x : ℝ) (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ n ∈ Finset.Icc a b, x^(n-1) =
      ∑ k ∈ Finset.Icc (a-1) (b-1), x^k := by
  refine Finset.sum_bij (fun n _ => n-1) ?_ ?_ ?_ ?_
  · intro n hn
    have := Finset.mem_Icc.mp hn
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  · intro n hn m hm he
    have := Finset.mem_Icc.mp hn
    have := Finset.mem_Icc.mp hm
    omega
  · intro k hk
    have hk' := Finset.mem_Icc.mp hk
    exact ⟨k+1,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
  · intros
    rfl

theorem tk_le_const {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 0.755) {k : ℕ} (hk : 2 ≤ k) :
    tk r k ≤ 0.9 ∧ tk r k ≤ 2*(0.755:ℝ)^k := by
  have hR : r ≤ 1 := by linarith
  have hk2 : r^k ≤ r^2 := pow_le_pow_of_le_one hr hR hk
  have hRk : r^k ≤ (0.755:ℝ)^k := pow_le_pow_left₀ hr hr' _
  have h1 : r^k ≤ 1 := pow_le_one₀ hr hR
  have h2 : r^k ≤ (0.755:ℝ)^2 := hk2.trans (pow_le_pow_left₀ hr hr' _)
  unfold tk
  exact ⟨(mul_le_mul h2 (add_le_add (le_refl 1) h2) (by positivity) (by positivity)).trans (by norm_num : (0.755:ℝ)^2*(1+(0.755:ℝ)^2) ≤ 0.9),
    (mul_le_mul hRk (show 1+r^k ≤ 2 by linarith) (by positivity) (by positivity)).trans (by rw [mul_comm])⟩

theorem tk_pow_bound {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 0.755) {k n : ℕ}
    (hk : 2 ≤ k) (hn : 1 ≤ n) :
    tk r k ^ n ≤ (2*(0.755:ℝ)^k)*(0.9:ℝ)^(n-1) := by
  have hn' : n = n-1+1 := by omega
  conv_lhs => rw [hn',pow_succ]
  have h := tk_le_const hr hr' hk
  calc
    _ ≤ (0.9:ℝ)^(n-1)*(2*(0.755:ℝ)^k) :=
      mul_le_mul (pow_le_pow_left₀ (tk_nonneg hr _) h.1 _) h.2 (tk_nonneg hr _) (by positivity)
    _ = _ := mul_comm _ _

theorem tk_pow_sum_bound {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 0.755) {n A B : ℕ}
    (hA : 2 ≤ A) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc A B, tk r k ^ n ≤ (2*(0.755:ℝ)^A/(1-0.755))*(0.9:ℝ)^(n-1) := by
  calc
    _ ≤ ∑ k ∈ Finset.Icc A B, (2*(0.755:ℝ)^k)*(0.9:ℝ)^(n-1) := by
      apply Finset.sum_le_sum
      intro k hk
      exact tk_pow_bound hr hr' (hA.trans (Finset.mem_Icc.mp hk).1) hn
    _ = (2*(∑ k ∈ Finset.Icc A B, (0.755:ℝ)^k))*(0.9:ℝ)^(n-1) := by
      simp only [Finset.sum_mul,Finset.mul_sum]
    _ ≤ _ := by
      have h := geom_Icc_le (show (0:ℝ) ≤ 0.755 by norm_num) (show (0.755:ℝ)<1 by norm_num) A B
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity)

theorem tk_pow_sum_le_five {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 0.755) {n K : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 2 K, tk r k ^ n ≤ 5 := by
  refine (tk_pow_sum_bound (B:=K) hr hr' (le_refl 2) hn).trans ?_
  have hp : (0.9:ℝ)^(n-1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  calc
    _ ≤ (2*(0.755:ℝ)^2/(1-0.755))*1 :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ ≤ 5 := by norm_num

theorem stepH_tail_bound {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 0.755) (n K : ℕ) (hn : 1 ≤ n) :
    stepH r n K ≤ (0.755:ℝ)^n + 1500*(0.9:ℝ)^(n-1) := by
  have ht := prod_rem_bound (Finset.Icc 2 K) (fun k => pow_nonneg (tk_nonneg hr k) n)
  have hs : 0 ≤ ∑ k ∈ Finset.Icc 2 K, tk r k ^ n :=
    Finset.sum_nonneg (fun k _ => pow_nonneg (tk_nonneg hr k) n)
  have hh : pp r n K-1 ≤ 750*(0.9:ℝ)^(n-1) := by
    refine ht.trans ?_
    have he := (Real.exp_le_exp.mpr (tk_pow_sum_le_five (K:=K) hr hr' hn)).trans exp5_le
    have hu := tk_pow_sum_bound (B:=K) hr hr' (le_refl 2) hn
    have hu' : (∑ k ∈ Finset.Icc 2 K, tk r k^n) ≤ 5*(0.9:ℝ)^(n-1) :=
      hu.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
    convert mul_le_mul he hu' hs (by norm_num : (0:ℝ) ≤ 150) using 1 <;> ring
  have hr1 : r ≤ 1 := by linarith
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 ≤ pp r n K - 1 := sub_nonneg.mpr (pp_ge_one hr n K)
  unfold stepH
  refine (div_le_self (add_nonneg (pow_nonneg hr _) (mul_nonneg (by positivity) hp)) hnR).trans ?_
  have hR : r^n ≤ (0.755:ℝ)^n := pow_le_pow_left₀ hr hr' _
  have hCoe : r^n+1 ≤ 2 := by linarith [pow_le_one₀ hr hr1 (n:=n)]
  convert add_le_add hR (mul_le_mul hCoe hh hp (by norm_num : (0:ℝ) ≤ 2)) using 1 <;> ring

end OMA.S_oeis_a218576

namespace OMA.S_oeis_a218576
open A218576Partial
open scoped BigOperators

theorem pp_tail {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 0.755) {n K m : ℕ} (hn : 1 ≤ n)
    (hK : 1 ≤ K) (hKm : K ≤ m) :
    pp r n m-pp r n K ≤ (300*(0.755:ℝ)^(K+1)/(1-0.755))*(0.9:ℝ)^(n-1) := by
  have hss : Finset.Icc 2 K ⊆ Finset.Icc 2 m := by
    intro i hi
    simp only [Finset.mem_Icc] at hi ⊢
    omega
  have hdiff : Finset.Icc 2 m \ Finset.Icc 2 K = Finset.Icc (K+1) m := by
    ext i
    simp only [Finset.mem_sdiff,Finset.mem_Icc]
    omega
  have h := prod_tail_bound _ _ hss (fun k => pow_nonneg (tk_nonneg hr k) n)
      (tk_pow_sum_le_five (K:=m) hr hr' hn)
  rw [hdiff] at h
  refine h.trans ?_
  have he := tk_pow_sum_bound (B:=m) hr hr' (by omega : 2 ≤ K+1) hn
  convert mul_le_mul_of_nonneg_left he (by norm_num:(0:ℝ) ≤ 150) using 1 <;> ring

theorem stepH_delta {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 0.755) {n K m : ℕ} (hn : 1 ≤ n)
    (hK : 1 ≤ K) (hKm : K ≤ m) :
    stepH r n m - stepH r n K ≤ (600*(0.755:ℝ)^(K+1)/(1-0.755))*(0.9:ℝ)^(n-1) := by
  let e := (300*(0.755:ℝ)^(K+1)/(1-0.755))*(0.9:ℝ)^(n-1)
  have hp := pp_tail hr hr' hn hK hKm
  have hpd : 0 ≤ pp r n m-pp r n K := sub_nonneg.mpr (pp_mono hr n hKm)
  have hrn : r^n+1 ≤ 2 := by
    have h := pow_le_one₀ hr (by linarith : r ≤ 1) (n:=n)
    linarith
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  have he : stepH r n m-stepH r n K = (r^n+1)*(pp r n m-pp r n K)/(n:ℝ) := by
    unfold stepH
    ring
  rw [he]
  calc
    _ ≤ (r^n+1)*(pp r n m-pp r n K) := div_le_self (by positivity) hnR
    _ ≤ 2*e := mul_le_mul hrn hp hpd (by norm_num)
    _ = _ := by dsimp [e]; ring

noncomputable def trigError (N K : ℕ) : ℝ :=
   (0.755:ℝ)^(N+1)/(1-0.755)+1500*(0.9:ℝ)^N/(1-0.9)
     + (600*(0.755:ℝ)^(K+1)/(1-0.755))/(1-0.9)

theorem realHT_bound {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 0.755)
    {N K : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K) (m : ℕ) :
    realHT r m m ≤ realHT r N K + trigError N K := by
  let M := max m (max (N+1) K)
  have hm : m ≤ M := le_max_left _ _
  have hNM : N+1 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hKM : K ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  refine (realHT_mono hr hm hm).trans ?_
  have hsplit : Finset.Icc 1 M = Finset.Icc 1 N ∪ Finset.Icc (N+1) M := by
    ext i
    simp only [Finset.mem_Icc,Finset.mem_union]
    omega
  have hdj : Disjoint (Finset.Icc 1 N) (Finset.Icc (N+1) M) := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hj
    have := Finset.mem_Icc.mp hi
    have := Finset.mem_Icc.mp hj
    omega
  let c := 600*(0.755:ℝ)^(K+1)/(1-0.755)
  have hfirst :
      (∑ n ∈ Finset.Icc 1 N, stepH r n M) ≤ (∑ n ∈ Finset.Icc 1 N, stepH r n K) + c/(1-0.9) := by
    have hi : (∑ n ∈ Finset.Icc 1 N, stepH r n M) -
          (∑ n ∈ Finset.Icc 1 N, stepH r n K) ≤ ∑ n ∈ Finset.Icc 1 N, c*(0.9:ℝ)^(n-1) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum
      intro n hn
      exact stepH_delta hr hr' (Finset.mem_Icc.mp hn).1 hK hKM
    rw [← Finset.mul_sum,geom_shift_Icc _ _ _ (by decide) hN] at hi
    have hj := geom_Icc_le (show (0:ℝ) ≤ 0.9 by norm_num) (show (0.9:ℝ)<1 by norm_num) 0 (N-1)
    have hf : c*(∑ n ∈ Finset.Icc (1-1) (N-1), (0.9:ℝ)^n) ≤ c/(1-0.9) := by
      rw [← mul_one_div]
      exact mul_le_mul_of_nonneg_left (by simpa using hj) (by dsimp [c]; positivity)
    linarith only [hi,hf]
  have hlast :
      (∑ n ∈ Finset.Icc (N+1) M, stepH r n M) ≤ (0.755:ℝ)^(N+1)/(1-0.755)+1500*(0.9:ℝ)^N/(1-0.9) := by
    calc
      _ ≤ ∑ n ∈ Finset.Icc (N+1) M, ((0.755:ℝ)^n+1500*(0.9:ℝ)^(n-1)) := by
        apply Finset.sum_le_sum
        intro n hn
        exact stepH_tail_bound hr hr' _ _ ((by omega : 1 ≤ N+1).trans (Finset.mem_Icc.mp hn).1)
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, geom_shift_Icc _ _ _ (by omega) hNM,
          Nat.add_sub_cancel]
        refine add_le_add (geom_Icc_le (by norm_num) (by norm_num) _ _) ?_
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (geom_Icc_le (by norm_num) (by norm_num) _ _) (by norm_num)
  unfold realHT trigError
  rw [hsplit, Finset.sum_union hdj]
  dsimp [c] at hfirst
  linarith only [hfirst,hlast]

end OMA.S_oeis_a218576


namespace A218576Partial
namespace NI

def S : ℚ := 10^43

theorem Spos : 0 < S := by norm_num [S]

def rd (x : ℚ) : ℚ := (⌊S*x⌋ : ℤ)/S
def ru (x : ℚ) : ℚ := (⌈S*x⌉ : ℤ)/S
theorem rd_le (x : ℚ) : rd x ≤ x := by
  unfold rd
  apply (div_le_iff₀ Spos).2
  simpa [mul_comm] using (Int.floor_le (S*x))
theorem le_ru (x : ℚ) : x ≤ ru x := by
  unfold ru
  apply (le_div_iff₀ Spos).2
  simpa [mul_comm] using (Int.le_ceil (S*x))
theorem rd_nonneg {x : ℚ} (hx : 0≤x) : 0 ≤ rd x := by
  unfold rd
  exact div_nonneg (by exact_mod_cast (Int.floor_nonneg.mpr (mul_nonneg Spos.le hx))) Spos.le

structure B where
  l : ℚ
  u : ℚ
deriving Repr

def bound (I : B) (x : ℝ) : Prop := 0≤I.l ∧ (I.l:ℝ)≤x ∧ x≤(I.u:ℝ)
def pt (x : ℚ) : B := ⟨x,x⟩
def add (I J : B) : B := ⟨I.l+J.l, I.u+J.u⟩
def mul (I J : B) : B := ⟨rd (I.l*J.l), ru (I.u*J.u)⟩
def sub1 (I : B) : B := ⟨max 0 (I.l-1), I.u-1⟩
def divN (I : B) (n : ℕ) : B := ⟨rd (I.l/(n:ℚ)),ru (I.u/(n:ℚ))⟩

theorem pt_ok {x : ℚ} (hx : 0 ≤ x) : bound (pt x) (x:ℝ) := ⟨hx,le_rfl,le_rfl⟩
theorem add_ok {I J : B} {x y : ℝ} (hI : bound I x) (hJ : bound J y) :
    bound (add I J) (x+y) := by
  rcases hI with ⟨h₁,h₂,h₃⟩
  rcases hJ with ⟨k₁,k₂,k₃⟩
  exact ⟨add_nonneg h₁ k₁, by simpa [add] using add_le_add h₂ k₂, by simpa [add] using add_le_add h₃ k₃⟩

theorem mul_ok {I J : B} {x y : ℝ} (hI : bound I x) (hJ : bound J y) :
    bound (mul I J) (x*y) := by
  rcases hI with ⟨h₁,h₂,h₃⟩
  rcases hJ with ⟨k₁,k₂,k₃⟩
  have hI0 : (0:ℝ) ≤ I.l := by exact_mod_cast h₁
  have hJ0 : (0:ℝ) ≤ J.l := by exact_mod_cast k₁
  refine ⟨rd_nonneg (mul_nonneg h₁ k₁), ?_, ?_⟩
  · change (rd (I.l*J.l):ℝ) ≤ x*y
    have h : (rd (I.l*J.l):ℝ) ≤ (I.l:ℝ)*J.l := by exact_mod_cast rd_le (I.l*J.l)
    exact h.trans (mul_le_mul h₂ k₂ hJ0 (hI0.trans h₂))
  · change x*y ≤ (ru (I.u*J.u):ℝ)
    have h : (I.u:ℝ)*J.u ≤ (ru (I.u*J.u):ℝ) := by exact_mod_cast le_ru (I.u*J.u)
    exact (mul_le_mul h₃ k₃ (hJ0.trans k₂) ((hI0.trans h₂).trans h₃)).trans h

theorem sub1_ok {I : B} {x : ℝ} (hI : bound I x) (hx : 1≤x) :
    bound (sub1 I) (x-1) := by
  rcases hI with ⟨_,h₂,h₃⟩
  refine ⟨le_max_left _ _, ?_, ?_⟩
  · change ((max 0 (I.l-1):ℚ):ℝ) ≤ x-1
    exact_mod_cast (show max (0:ℝ) ((I.l:ℝ)-1)≤x-1 from
      max_le (sub_nonneg.mpr hx) (sub_le_sub_right h₂ _))
  · simpa [sub1] using sub_le_sub_right h₃ 1

theorem divN_ok {I : B} {x : ℝ} (hI : bound I x) (n : ℕ) :
    bound (divN I n) (x/(n:ℝ)) := by
  rcases hI with ⟨h₁,h₂,h₃⟩
  refine ⟨rd_nonneg (div_nonneg h₁ (by positivity)), ?_, ?_⟩
  · change (rd (I.l/(n:ℚ)):ℝ) ≤ x/(n:ℝ)
    have h : (rd (I.l/(n:ℚ)):ℝ) ≤ (I.l:ℝ)/(n:ℝ) := by exact_mod_cast rd_le (I.l/(n:ℚ))
    exact h.trans (div_le_div_of_nonneg_right h₂ (by positivity))
  · change x/(n:ℝ) ≤ (ru (I.u/(n:ℚ)):ℝ)
    have h : (I.u:ℝ)/(n:ℝ) ≤ (ru (I.u/(n:ℚ)):ℝ) := by exact_mod_cast le_ru (I.u/(n:ℚ))
    exact (div_le_div_of_nonneg_right h₃ (by positivity)).trans h

def pw (I : B) : ℕ→B
  | 0 => pt 1
  | n+1 =>
    let d := pw I ((n+1)/2)
    let j := mul d d
    if (n+1)%2=0 then j else mul j I
termination_by n => n
decreasing_by omega

theorem pw_ok {I : B} {x : ℝ} (hI : bound I x) (n : ℕ) :
    bound (pw I n) (x^n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa [pw] using (pt_ok (show 0≤(1:ℚ) by norm_num))
    | succ n =>
      rw [pw]
      have hlt : (n+1)/2 < n+1 := by omega
      have hb := ih _ hlt
      split_ifs with hEven
      · have he : n+1=(n+1)/2+(n+1)/2 := by omega
        have hPower : x^(n+1)=x^((n+1)/2)*x^((n+1)/2) := by
          rw [← pow_add, ← he]
        rw [hPower]
        exact mul_ok hb hb
      · have he : n+1=(n+1)/2+(n+1)/2+1 := by omega
        have hPower : x^(n+1)=x^((n+1)/2)*x^((n+1)/2)*x := by
          rw [← pow_add, ← pow_succ, ← he]
        rw [hPower]
        exact mul_ok (mul_ok hb hb) hI

end NI
end A218576Partial

namespace A218576Partial.NI

def tkB (r : B) (k : ℕ) : B :=
  let x := pw r k
  mul x (add (pt 1) x)

def ppB (r : B) (n : ℕ) : ℕ → B
  | 0 => pt 1
  | k+1 => if 2 ≤ k+1 then mul (ppB r n k) (add (pt 1) (pw (tkB r (k+1)) n)) else pt 1

def stepB (r : B) (n K : ℕ) : B :=
  let rr := pw r n
  divN (add rr (mul (add rr (pt 1)) (sub1 (ppB r n K)))) n

def HTB (r : B) (K : ℕ) : ℕ → B
  | 0 => pt 0
  | n+1 => add (HTB r K n) (stepB r (n+1) K)

def plasticR : B :=
  ⟨7548776662466927600495088963585286918946066 / (10:ℚ)^43,
    7548776662466927600495088963585286918946067 / (10:ℚ)^43⟩

def Hlo : ℚ := 25.38003183523513527
def Hhi : ℚ := 25.38003183523513529


end A218576Partial.NI

namespace A218576Partial.NI
def cut (n : ℕ) : ℕ := 2+200/n
def HAB (r : B) : ℕ → B
  | 0 => pt 0
  | n+1 => add (HAB r n) (stepB r (n+1) (cut (n+1)))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem HAB_bounds : Hlo ≤ (HAB plasticR 500).l ∧
    (HAB plasticR 500).u + (1:ℚ)/10^18 ≤ Hhi := by
  decide +kernel
end A218576Partial.NI

open Set
namespace OMA.S_oeis_a218576
open A218576Partial.NI

theorem plastic_exists : ∃ r : ℝ, bound plasticR r ∧ r^2+r^3=1 := by
  let f := fun x : ℝ => x^2+x^3
  have hc : Continuous f := by fun_prop
  have hI : (plasticR.l:ℝ) ≤ plasticR.u := by norm_num [plasticR]
  have hx : (1:ℝ) ∈ Icc (f (plasticR.l:ℝ)) (f (plasticR.u:ℝ)) := by
    constructor <;> norm_num [f,plasticR]
  obtain ⟨r,hr,hroot⟩ := intermediate_value_Icc hI hc.continuousOn hx
  exact ⟨r, ⟨by norm_num [plasticR],hr.1,hr.2⟩, hroot⟩

theorem tkB_ok {I : B} {r : ℝ} (hr : bound I r) (k : ℕ) :
    bound (tkB I k) (tk r k) := by
  have hx := pw_ok hr k
  exact mul_ok hx (add_ok (show bound (pt 1) (1:ℝ) by simpa using (pt_ok (show 0 ≤ (1:ℚ) by norm_num))) hx)

theorem ppB_ok {I : B} {r : ℝ} (hr : bound I r) (n K : ℕ) :
    bound (ppB I n K) (pp r n K) := by
  induction K with
  | zero =>
    have he : Finset.Icc 2 (0:ℕ)=∅ := Finset.Icc_eq_empty (by decide)
    simpa [ppB,pp,he] using (pt_ok (show 0 ≤ (1:ℚ) by norm_num))
  | succ K ih =>
    rw [ppB]
    split_ifs with hK
    · have he : Finset.Icc 2 (K+1) = insert (K+1) (Finset.Icc 2 K) := by
        ext i
        simp only [Finset.mem_Icc,Finset.mem_insert]
        omega
      unfold pp at *
      rw [he,Finset.prod_insert (show K+1 ∉ Finset.Icc 2 K by simp),mul_comm]
      exact mul_ok ih (add_ok (show bound (pt 1) (1:ℝ) by simpa using (pt_ok (show 0 ≤ (1:ℚ) by norm_num))) (pw_ok (tkB_ok hr _) _))
    · have he : Finset.Icc 2 (K+1) = ∅ := Finset.Icc_eq_empty (by omega)
      simpa [pp,he] using (pt_ok (show 0 ≤ (1:ℚ) by norm_num))

theorem stepB_ok {I : B} {r : ℝ} (hr : bound I r) (n K : ℕ) :
    bound (stepB I n K) (stepH r n K) := by
  unfold stepB stepH
  have hr0 : 0 ≤ r := (by exact_mod_cast hr.1 : (0:ℝ) ≤ I.l).trans hr.2.1
  have hpp := sub1_ok (ppB_ok hr n K) (pp_ge_one hr0 n K)
  exact divN_ok (add_ok (pw_ok hr n) (mul_ok (add_ok (pw_ok hr n)
      (show bound (pt 1) (1:ℝ) by simpa using (pt_ok (show 0 ≤ (1:ℚ) by norm_num)))) hpp)) n

theorem HTB_ok {I : B} {r : ℝ} (hr : bound I r) (N K : ℕ) :
    bound (HTB I K N) (realHT r N K) := by
  induction N with
  | zero => simpa [HTB,realHT] using (pt_ok (show 0 ≤ (0:ℚ) by norm_num))
  | succ N ih =>
    have he : Finset.Icc 1 (N+1) = insert (N+1) (Finset.Icc 1 N) := by
      ext i
      simp only [Finset.mem_Icc,Finset.mem_insert]
      omega
    have hh : realHT r (N+1) K = realHT r N K + stepH r (N+1) K := by
      unfold realHT
      rw [he,Finset.sum_insert (show N+1 ∉ Finset.Icc 1 N by simp)]
      exact add_comm _ _
    rw [HTB,hh]
    exact add_ok ih (stepB_ok hr _ _)

end OMA.S_oeis_a218576


namespace OMA.S_oeis_a218576
open A218576Partial A218576Partial.NI

noncomputable def realHA (r : ℝ) (N : ℕ) :=
  ∑ n ∈ Finset.Icc 1 N, stepH r n (cut n)

theorem HAB_ok {I : B} {r : ℝ} (hr : bound I r) (N : ℕ) :
    bound (HAB I N) (realHA r N) := by
  induction N with
  | zero => simpa [HAB,realHA] using (pt_ok (show 0 ≤ (0:ℚ) by norm_num))
  | succ N ih =>
    have he : Finset.Icc 1 (N+1) = insert (N+1) (Finset.Icc 1 N) := by
      ext i; simp only [Finset.mem_Icc,Finset.mem_insert]; omega
    have hh : realHA r (N+1) = realHA r N + stepH r (N+1) (cut (N+1)) := by
      unfold realHA
      rw [he,Finset.sum_insert (show N+1 ∉ Finset.Icc 1 N by simp)]
      exact add_comm _ _
    rw [HAB,hh]
    exact add_ok ih (stepB_ok hr _ _)

theorem realHA_lower {r : ℝ} (hr : 0 ≤ r) {N M : ℕ} (hNM : N ≤ M) (hM : 202 ≤ M) :
    realHA r N ≤ realHT r M M := by
  unfold realHA realHT
  have h1 : (∑ n ∈ Finset.Icc 1 N, stepH r n (cut n)) ≤ (∑ n ∈ Finset.Icc 1 N, stepH r n M) := by
    apply Finset.sum_le_sum
    intro n hn
    exact stepH_mono hr n ((Nat.add_le_add_left (Nat.div_le_self 200 n) 2).trans hM)
  refine h1.trans ?_
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
    · intro n _ _; exact stepH_nonneg hr n M

theorem tk_sharp {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 0.755) {k : ℕ} (hk : 2 ≤ k) :
    tk r k ≤ 0.9*(0.755:ℝ)^(k-2) := by
  have hR : r ≤ 1 := by linarith
  have h2 : r^k ≤ (0.755:ℝ)^2 :=
    (pow_le_pow_of_le_one hr hR hk).trans (pow_le_pow_left₀ hr hr' _)
  have h3 : r^k ≤ (0.755:ℝ)^2*(0.755:ℝ)^(k-2) := by
    rw [← pow_add,show 2+(k-2)=k by omega]
    exact pow_le_pow_left₀ hr hr' _
  unfold tk
  refine (mul_le_mul h3 (add_le_add (le_refl 1) h2) (by positivity) (by positivity)).trans ?_
  have ha : (0.755:ℝ)^2*(1+(0.755:ℝ)^2) ≤ 0.9 := by norm_num
  convert mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ (0.755:ℝ)^(k-2)) using 1 <;> ring

theorem cut_index (n : ℕ) (hn : 1 ≤ n) : 200 ≤ n*(cut n-1) := by
  have h := Nat.div_add_mod 200 n
  have hmod := Nat.mod_lt 200 (show 0<n by omega)
  have hcut : cut n-1=200/n+1 := by
    unfold cut
    rw [Nat.add_comm 2 (200/n), Nat.add_sub_assoc (show 1 ≤ 2 by decide)]
  rw [hcut,mul_add,mul_one]
  omega

theorem pp_adapt_tail {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 0.755) {n m : ℕ}
    (hn : 1 ≤ n) (hm : 202 ≤ m) :
    pp r n m - pp r n (cut n) ≤ (150*(0.755:ℝ)^200/(1-0.755))*(0.9:ℝ)^n := by
  let K := cut n
  have hK : 2 ≤ K := Nat.le_add_right _ _
  have hKm : K ≤ m := (Nat.add_le_add_left (Nat.div_le_self 200 n) 2).trans hm
  have hsub : Finset.Icc 2 K ⊆ Finset.Icc 2 m := by
    intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
  have he : Finset.Icc 2 m \ Finset.Icc 2 K = Finset.Icc (K+1) m := by
    ext i; simp only [Finset.mem_Icc,Finset.mem_sdiff]; omega
  have hh := prod_tail_bound _ _ hsub (fun k => pow_nonneg (tk_nonneg hr k) n)
    (tk_pow_sum_le_five (K:=m) hr hr' hn)
  rw [he] at hh
  refine hh.trans ?_
  let s : ℝ := 0.755
  let q : ℝ := 0.9
  let v := s^n
  have hv0 : 0 ≤ v := by dsimp [v,s]; positivity
  have hv1 : v ≤ s := by
    dsimp [v,s]
    simpa using (pow_le_pow_of_le_one (by norm_num:(0:ℝ) ≤ 0.755) (by norm_num) hn)
  have hv_lt : v<1 := hv1.trans_lt (by norm_num [s])
  have hg : ∑ k ∈ Finset.Icc (K+1) m, tk r k ^ n ≤ ∑ k ∈ Finset.Icc (K+1) m, q^n*v^(k-2) := by
    apply Finset.sum_le_sum
    intro k hk
    have h2 : 2 ≤ k := by have := Finset.mem_Icc.mp hk; omega
    have hb := pow_le_pow_left₀ (tk_nonneg hr k) (tk_sharp hr hr' h2) n
    simpa [v,q,s,mul_pow,← pow_mul,Nat.mul_comm] using hb
  rw [← Finset.mul_sum] at hg
  have hsum : (∑ k ∈ Finset.Icc (K+1) m, v^(k-2)) ≤ v^(K-1)/(1-v) := by
    by_cases hb : K+1 ≤ m
    · have hrewrite : (∑ k ∈ Finset.Icc (K+1) m, v^(k-2)) =
         ∑ k ∈ Finset.Icc (K-1) (m-2), v^k := by
        refine Finset.sum_bij (fun k _ => k-2) ?_ ?_ ?_ ?_
        · intro k hk
          have := Finset.mem_Icc.mp hk
          exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
        · intro k hk j hj hkj
          have := Finset.mem_Icc.mp hk
          have := Finset.mem_Icc.mp hj
          omega
        · intro k hk
          have := Finset.mem_Icc.mp hk
          exact ⟨k+2,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
        · intros; rfl
      rw [hrewrite]
      exact geom_Icc_le hv0 hv_lt _ _
    · rw [Finset.Icc_eq_empty (by omega),Finset.sum_empty]
      exact div_nonneg (pow_nonneg hv0 _) (by linarith)
  have hvp : v^(K-1) ≤ s^200 := by
    dsimp [v]
    rw [← pow_mul]
    exact pow_le_pow_of_le_one (by norm_num [s]) (by norm_num [s]) (cut_index n hn)
  have hb : v^(K-1)/(1-v) ≤ s^200/(1-s) :=
    div_le_div₀ (pow_nonneg (by norm_num [s]) _) hvp (by norm_num [s]) (by linarith)
  have hq : 0 ≤ q^n := by unfold q; positivity
  have h1 := hg.trans (mul_le_mul_of_nonneg_left (hsum.trans hb) hq)
  calc
    _ ≤ 150*(q^n*(s^200/(1-s))) := mul_le_mul_of_nonneg_left h1 (by norm_num)
    _ = _ := by dsimp [s,q]; ring

theorem stepH_adapt_delta {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 0.755) {n m : ℕ}
    (hn : 1 ≤ n) (hm : 202 ≤ m) :
    stepH r n m - stepH r n (cut n) ≤ (300*(0.755:ℝ)^200/(1-0.755))*(0.9:ℝ)^n := by
  have hp := pp_adapt_tail hr hr' hn hm
  have hKm : cut n ≤ m := (Nat.add_le_add_left (Nat.div_le_self 200 n) 2).trans hm
  have hpd : 0 ≤ pp r n m-pp r n (cut n) := sub_nonneg.mpr (pp_mono hr n hKm)
  have hrn : r^n+1 ≤ 2 := by
    have h := pow_le_one₀ hr (by linarith : r ≤ 1) (n:=n)
    linarith
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  have he : stepH r n m-stepH r n (cut n) =
      (r^n+1)*(pp r n m-pp r n (cut n))/(n:ℝ) := by unfold stepH; ring
  rw [he]
  refine (div_le_self (mul_nonneg (by positivity) hpd) hnR).trans ?_
  convert mul_le_mul hrn hp hpd (by norm_num : (0:ℝ) ≤ 2) using 1 <;> ring

end OMA.S_oeis_a218576

namespace OMA.S_oeis_a218576
open A218576Partial A218576Partial.NI

theorem adaptive_upper {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 0.755) (m : ℕ) :
    realHT r m m ≤ realHA r 500 + 1/(10:ℝ)^18 := by
  let B : ℝ := 300*(0.755:ℝ)^200/(1-0.755)
  have hM : realHT r m m ≤ realHT r 500 202 + trigError 500 202 :=
    realHT_bound hr hr' (by decide) (by decide) m
  have hR : realHT r 500 202 - realHA r 500 ≤ B* (0.9/(1-0.9)) := by
    have hx :
       realHT r 500 202-realHA r 500 ≤ ∑ n ∈ Finset.Icc 1 500, B*(0.9:ℝ)^n := by
      unfold realHA realHT
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum
      intro n hn
      exact stepH_adapt_delta hr hr' (Finset.mem_Icc.mp hn).1 (by decide)
    rw [← Finset.mul_sum] at hx
    exact hx.trans (mul_le_mul_of_nonneg_left
      (by simpa using geom_Icc_le (x:=0.9) (by norm_num) (by norm_num) 1 500)
      (by dsimp [B]; positivity))
  have hc : B*(0.9/(1-0.9)) + trigError 500 202 ≤ 1/(10:ℝ)^18 := by
    let E : ℚ := ((300:ℚ)*(151/200)^200/(1-151/200))*((9/10)/(1-9/10)) +
      ((151/200)^501/(1-151/200) + 1500*(9/10)^500/(1-9/10) + (600*(151/200)^203/(1-151/200))/(1-9/10))
    have hQ : E ≤ 1/(10:ℚ)^18 := by decide +kernel
    have hR : (Rat.castHom ℝ) E ≤ (Rat.castHom ℝ) (1/(10:ℚ)^18) := Rat.cast_le.mpr hQ
    have hs0 : (0.755:ℝ) = 151/200 := by norm_num
    have hq0 : (0.9:ℝ) = 9/10 := by norm_num
    dsimp [B,trigError]
    rw [hs0,hq0]
    simpa only [E,map_add,map_sub,map_div₀,map_mul,map_pow,map_ofNat,map_one] using hR
  linarith only [hM,hR,hc]

theorem certified_H_bounds {r : ℝ} (hr : bound plasticR r) (hroot : r^2+r^3=1) :
    Summable (fun n => ‖weighted r modelH n‖) ∧
    (Hlo:ℝ) ≤ (∑' n, weighted r modelH n) ∧
       (∑' n, weighted r modelH n) ≤ (Hhi:ℝ) := by
  have hr0 : (0:ℝ) ≤ r := (by exact_mod_cast hr.1 : (0:ℝ) ≤ plasticR.l).trans hr.2.1
  have hr1 : r ≤ 0.755 := hr.2.2.trans (by norm_num [plasticR])
  have hA := HAB_ok hr 500
  have hL : (Hlo:ℝ) ≤ realHA r 500 :=
    (by exact_mod_cast HAB_bounds.1 : (Hlo:ℝ) ≤ (HAB plasticR 500).l).trans hA.2.1
  have hU : realHA r 500 + 1/(10:ℝ)^18 ≤ (Hhi:ℝ) := by
    have h : ((HAB plasticR 500).u:ℝ) + 1/(10:ℝ)^18 ≤ (Hhi:ℝ) := by
      have hh : ((((HAB plasticR 500).u + 1/(10:ℚ)^18):ℚ):ℝ) ≤ ((Hhi:ℚ):ℝ) := by
        exact_mod_cast HAB_bounds.2
      push_cast at hh
      exact hh
    linarith only [hA.2.2,h]
  have hv (m : ℕ) : evalHT r m ≤ (Hhi:ℝ) := by
    rw [evalHT_eq r hroot]
    exact (adaptive_upper hr0 hr1 m).trans hU
  obtain ⟨hS,hhi,hlo⟩ := modelH_sum_bounds r hr0 hv
  refine ⟨hS,?_,hhi⟩
  apply hL.trans
  apply (realHA_lower hr0 (show 500 ≤ 500 by decide) (show 202 ≤ 500 by decide)).trans
  rw [← evalHT_eq r hroot]
  exact hlo 500

end OMA.S_oeis_a218576

namespace A218576Partial.NI

def expTaylor (u : ℚ) : ℚ :=
  ∑ k ∈ Finset.range 32, u^k / (k.factorial:ℚ)

def expEL (u : ℚ) : ℚ := expTaylor u - 2/(Nat.factorial 32:ℚ)
def expEU (u : ℚ) : ℚ := expTaylor u + 2/(Nat.factorial 32:ℚ)

theorem expTaylor_coe (u : ℚ) :
    (expTaylor u : ℝ) = ∑ k ∈ Finset.range 32, (u:ℝ)^k/(k.factorial:ℝ) := by
  simp [expTaylor]

theorem exp_bracket (u : ℚ) (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    (expEL u:ℝ) ≤ Real.exp (u:ℝ) ∧ Real.exp (u:ℝ) ≤ expEU u := by
  have h0 : (0:ℝ) ≤ u := by exact_mod_cast hu
  have h1 : (u:ℝ) ≤ 1 := by exact_mod_cast hu1
  have h := Real.exp_bound (n:=32) (show |(u:ℝ)| ≤ 1 by simpa [abs_of_nonneg h0] using h1)
    (by decide)
  rw [abs_of_nonneg h0, ← expTaylor_coe] at h
  have hR : (u:ℝ)^32*(33/((Nat.factorial 32:ℝ)*32)) ≤ 2/(Nat.factorial 32:ℝ) := by
    have hpow : (u:ℝ)^32 ≤ 1 := pow_le_one₀ h0 h1
    calc
      _ ≤ 1*(33/((Nat.factorial 32:ℝ)*32)) := mul_le_mul_of_nonneg_right hpow (by positivity)
      _ ≤ _ := by norm_num [Nat.factorial_succ]
  have h' := abs_sub_le_iff.mp (h.trans hR)
  simp only [expEL,expEU,Rat.cast_sub,Rat.cast_add,Rat.cast_div,Rat.cast_ofNat,Rat.cast_natCast]
  constructor <;> linarith only [h'.1,h'.2]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem certificate_calc :
    (0:ℚ) ≤ expEL (Hlo/32) ∧
    (43328430766.390:ℚ) ≤ (expEL (Hlo/32))^32/(2+plasticR.u^3) ∧
    (expEU (Hhi/32))^32/(2+plasticR.l^3) < 43328430766.391 := by
  decide +kernel

theorem c_interval {r H : ℝ} (hr : bound plasticR r)
    (hl : (Hlo:ℝ) ≤ H) (hu : H ≤ (Hhi:ℝ)) :
    (43328430766.390:ℝ) ≤ Real.exp H/(2+r^3) ∧
      Real.exp H/(2+r^3) < 43328430766.391 := by
  have hlo : 0 ≤ Hlo/32 := by norm_num [Hlo]
  have hlo1 : Hlo/32 ≤ 1 := by norm_num [Hlo]
  have hhi : 0 ≤ Hhi/32 := by norm_num [Hhi]
  have hhi1 : Hhi/32 ≤ 1 := by norm_num [Hhi]
  have elo : (expEL (Hlo/32):ℝ) ≤ Real.exp (H/32) := by
    refine (exp_bracket _ hlo hlo1).1.trans (Real.exp_le_exp.mpr ?_)
    push_cast
    linarith only [hl]
  have ehi : Real.exp (H/32) ≤ expEU (Hhi/32) := by
    refine (Real.exp_le_exp.mpr ?_).trans (exp_bracket _ hhi hhi1).2
    push_cast
    linarith only [hu]
  have hlo0 : 0 ≤ (expEL (Hlo/32):ℝ) := by exact_mod_cast certificate_calc.1
  have hrr : Real.exp H=(Real.exp (H/32))^32 := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hr0 : (0:ℝ) ≤ r := (by exact_mod_cast hr.1 : (0:ℝ) ≤ plasticR.l).trans hr.2.1
  have hRl : (plasticR.l:ℝ)^3 ≤ r^3 := pow_le_pow_left₀ (by exact_mod_cast hr.1) hr.2.1 _
  have hRu : r^3 ≤ (plasticR.u:ℝ)^3 := pow_le_pow_left₀ hr0 hr.2.2 _
  have hl_num : (expEL (Hlo/32):ℝ)^32 ≤ Real.exp H := by
    rw [hrr]
    exact pow_le_pow_left₀ hlo0 elo _
  have hu_num : Real.exp H ≤ (expEU (Hhi/32):ℝ)^32 := by
    rw [hrr]
    exact pow_le_pow_left₀ (Real.exp_nonneg _) ehi _
  have hu_pos : 0 ≤ (expEU (Hhi/32):ℝ)^32 := (Real.exp_nonneg _).trans hu_num
  have hd0 : 0 < 2+r^3 := by positivity
  have hrl : 0 ≤ (plasticR.l:ℝ) := by exact_mod_cast hr.1
  have hdl : (0:ℝ) < 2+(plasticR.l:ℝ)^3 := by positivity
  constructor
  · have hc : ((43328430766.390:ℚ):ℝ) ≤ (expEL (Hlo/32):ℝ)^32/(2+(plasticR.u:ℝ)^3) := by
      exact_mod_cast certificate_calc.2.1
    rw [show ((43328430766.390:ℚ):ℝ) = (43328430766.390:ℝ) by norm_num] at hc
    exact hc.trans (div_le_div₀ (Real.exp_nonneg _) hl_num hd0 (by linarith only [hRu]))
  · have hc : (expEU (Hhi/32):ℝ)^32/(2+(plasticR.l:ℝ)^3) < ((43328430766.391:ℚ):ℝ) := by
      exact_mod_cast certificate_calc.2.2
    rw [show ((43328430766.391:ℚ):ℝ) = (43328430766.391:ℝ) by norm_num] at hc
    exact lt_of_le_of_lt (div_le_div₀ hu_pos hu_num hdl (by linarith only [hRl])) hc

end A218576Partial.NI


open Filter Topology
open scoped BigOperators

namespace A218576Partial

/-- Convolution against an absolutely summable sequence preserves a bounded
convergent sequence's limit, multiplied by the summable sequence's total. -/
theorem convolution_limit {w q : ℕ → ℝ} {L M : ℝ}
    (hw : Summable (fun n => |w n|))
    (hM : 0 ≤ M) (hb : ∀ n, |q n| ≤ M)
    (hq : Tendsto q atTop (𝓝 L)) :
    Tendsto (fun n => ∑ k ∈ Finset.range (n+1), w k * q (n-k))
      atTop (𝓝 ((∑' k, w k) * L)) := by
  let F (n k : ℕ) : ℝ := if k ≤ n then w k * q (n-k) else 0
  have hsum (n : ℕ) : (∑' k, F n k) = ∑ k ∈ Finset.range (n+1), w k * q (n-k) := by
    rw [tsum_eq_sum (s := Finset.range (n+1))]
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp [F, hkn]
    · intro k hk
      have hkn : ¬ k ≤ n := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hk
      simp [F, hkn]
  have ht (k : ℕ) : Tendsto (F · k) atTop (𝓝 (w k * L)) := by
    have h : Tendsto (fun n => w k * q (n-k)) atTop (𝓝 (w k * L)) :=
      tendsto_const_nhds.mul (hq.comp (tendsto_sub_atTop_nat k))
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop k] with n hn
    simp [F, hn]
  have hd : ∀ᶠ n in atTop, ∀ k, ‖F n k‖ ≤ |w k| * M := by
    apply Eventually.of_forall
    intro n k
    by_cases hk : k ≤ n
    · simpa [F, hk, Real.norm_eq_abs, abs_mul] using
        (mul_le_mul_of_nonneg_left (hb (n-k)) (abs_nonneg (w k)))
    · simpa [F, hk] using (mul_nonneg (abs_nonneg (w k)) hM)
  convert tendsto_tsum_of_dominated_convergence (hw.mul_right M) ht hd using 1
  · funext n
    exact (hsum n).symm
  · rw [tsum_mul_right]
end A218576Partial


open Filter Topology

namespace A218576Partial

/-- The normalized coefficients of the Padovan generating function converge.
The increment recurrence has the quadratic energy Q(x,y)=y²+xy+b*x²,
which decreases exactly by the factor b at every step. -/
theorem recurrence_limit {q : ℕ → ℝ} {a b : ℝ}
    (hab : a+b=1) (hb : 1/4 < b) (hb1 : b < 1)
    (h0 : q 0 = 1) (h1 : q 1 = 0) (h2 : q 2 = a)
    (hrec : ∀ n, q (n+3) = a*q (n+1)+b*q n) :
    Tendsto q atTop (𝓝 (1/(2+b))) := by
  let d (n : ℕ) := q (n+1) - q n
  have dr (n : ℕ) : d (n+2) = -d (n+1) - b*d n := by
    change q (n+3)-q (n+2) = -(q (n+2)-q (n+1))-b*(q (n+1)-q n)
    rw [hrec n]
    have ha : a = 1-b := by linarith
    rw [ha]
    ring
  let E (n : ℕ) := (d (n+1)+d n/2)^2+(b-1/4)*(d n)^2
  have Er (n : ℕ) : E (n+1) = b * E n := by
    change (d (n+2)+d (n+1)/2)^2+(b-1/4)*(d (n+1))^2 =
       b * ((d (n+1)+d n/2)^2+(b-1/4)*(d n)^2)
    rw [dr n]
    ring
  have Ep (n : ℕ) : E n = b^n * E 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Er, ih, pow_succ]; ring
  have hEq : Tendsto E atTop (𝓝 0) := by
    have hh : Tendsto (fun n => b^n * E 0) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ b by linarith) hb1).mul_const (E 0)
    exact hh.congr (fun n => (Ep n).symm)
  have hd2 : Tendsto (fun n => (d n)^2) atTop (𝓝 0) := by
    refine squeeze_zero (g := fun n => E n/(b-1/4)) (fun n => sq_nonneg _) (fun n => ?_) ?_
    · apply (le_div_iff₀ (show 0 < b-1/4 by linarith)).2
      dsimp [E]
      nlinarith [sq_nonneg (d (n+1)+d n/2)]
    · simpa using hEq.div_const (b-1/4)
  have hd : Tendsto d atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [Function.comp_def, Real.norm_eq_abs, Real.sqrt_sq_eq_abs] using (Real.continuous_sqrt.tendsto 0).comp hd2
  have hJ (n : ℕ) : q (n+2) + q (n+1) + b * q n = 1 := by
    induction n with
    | zero => simpa [h0,h1,h2] using hab
    | succ n ih =>
      change q (n+3) + q (n+2) + b * q (n+1) = 1
      rw [hrec n]
      have ha : a = 1-b := by linarith
      rw [ha]
      linarith only [ih]
  have hform (n : ℕ) : q n = (1-2*d n-d (n+1))/(2+b) := by
    symm
    apply (div_eq_iff (show 2+b ≠ 0 by linarith)).2
    change 1-2*(q (n+1)-q n)-(q (n+2)-q (n+1)) = q n*(2+b)
    linarith only [hJ n]
  have hlim : Tendsto (fun n => (1-2*d n-d (n+1))/(2+b)) atTop (𝓝 (1/(2+b))) := by
    have hc : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have hn := (hc.sub (hd.const_mul 2)).sub (hd.comp (tendsto_add_atTop_nat 1))
    simpa using hn.div_const (2+b)
  exact hlim.congr fun n => (hform n).symm

end A218576Partial


open PowerSeries
namespace A218576Partial

def rawDen : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | 2 => 1
  | n+3 => rawDen (n+1) + rawDen n

theorem denominator_identity :
    ((1 : ℝ⟦X⟧) - X^2 - X^3) * mk rawDen = 1 := by
  ext n
  simp only [sub_mul, one_mul, map_sub, coeff_mk, coeff_X_pow_mul']
  rcases n with _ | _ | _ | n
  · norm_num [rawDen, coeff_one]
  · norm_num [rawDen, coeff_one]
  · norm_num [rawDen, coeff_one]
  · have h2 : 2 ≤ n+3 := by omega
    have h3 : 3 ≤ n+3 := by omega
    have hsub2 : n+3-2=n+1 := by omega
    have hsub3 : n+3-3=n := by omega
    simp [h2,h3,hsub2,hsub3,rawDen,coeff_one]

theorem scaledDen_recurrence (r : ℝ) (n : ℕ) :
    rawDen (n+3)*r^(n+3) =
      r^2*(rawDen (n+1)*r^(n+1))+ r^3*(rawDen n*r^n) := by
  rw [rawDen, show n+3=(n+1)+2 by omega, pow_add]
  ring

end A218576Partial

namespace A218576Partial
open scoped BigOperators
open NormedSpace

theorem weighted_one (r : ℝ) (n : ℕ) :
    weighted r (1:ℚ⟦X⟧) n = if n=0 then 1 else 0 := by
  by_cases hn : n=0 <;> simp [weighted,PowerSeries.coeff_one,hn]

set_option maxHeartbeats 600000 in
theorem weighted_exp_eval (r : ℝ) (hr : 0 ≤ r) {H : ℚ⟦X⟧}
    (hc : constantCoeff H=0) (hn : ∀ n, 0 ≤ coeff n H)
    (hw : Summable (fun n => ‖weighted r H n‖)) :
    Summable (weighted r ((PowerSeries.exp ℚ).subst H)) ∧
     (∑' n, weighted r ((PowerSeries.exp ℚ).subst H) n) =
       Real.exp (∑' n, weighted r H n) := by
  let v := ∑' n, weighted r H n
  have hpow (k : ℕ) :
      Summable (fun n => ‖weighted r (H^k) n‖) ∧
      (∑' n, weighted r (H^k) n) = v^k := by
    induction k with
    | zero =>
      rw [pow_zero H,pow_zero v]
      constructor
      · apply summable_of_hasFiniteSupport
        apply (Set.finite_singleton 0).subset
        intro i hi
        by_contra hnot
        have hne : i ≠ 0 := hnot
        simp [Function.mem_support, weighted_one,hne] at hi
      · simp [weighted_one]
    | succ k ih =>
      rw [pow_succ H, pow_succ v]
      obtain ⟨h₁,h₂⟩ := weighted_sum_mul r ih.1 hw
      exact ⟨h₁, h₂.trans (congrArg (fun q => q*v) ih.2)⟩
  have hnn (k n : ℕ) : 0 ≤ weighted r (H^k) n := by
    induction k generalizing n with
    | zero => simp [weighted_one]; split <;> norm_num
    | succ k ih =>
      rw [pow_succ,weighted_mul]
      apply Finset.sum_nonneg
      intro kl _
      exact mul_nonneg (ih _) (mul_nonneg (by exact_mod_cast hn _) (pow_nonneg hr _))
  let B (k n : ℕ) : ℝ := weighted r (H^k) n / k.factorial
  have hB (k n : ℕ) : 0 ≤ B k n := div_nonneg (hnn k n) (by positivity)
  have hrows (k : ℕ) : Summable (B k) ∧ (∑' n,B k n)=v^k/k.factorial := by
    refine ⟨(hpow k).1.of_norm.div_const _, ?_⟩
    simp [B,tsum_div_const,(hpow k).2]
  have hExp : HasSum (fun k : ℕ => v^k/k.factorial) (Real.exp v) := by
    rw [Real.exp_eq_exp_ℝ]
    exact expSeries_div_hasSum_exp v
  have hs : Summable (fun p : ℕ×ℕ => B p.1 p.2) := by
    apply (summable_prod_of_nonneg (fun p => hB p.1 p.2)).2
    exact ⟨fun k => (hrows k).1, by simpa [(hrows _).2] using hExp.summable⟩
  have hswap : Summable (fun p : ℕ×ℕ => B p.2 p.1) := by
    exact (Equiv.prodComm ℕ ℕ).summable_iff.mpr hs
  have hc' :
      ∀ n, weighted r ((PowerSeries.exp ℚ).subst H) n = ∑' k, B k n := by
    intro n
    have hzero (k : ℕ) (hk : n < k) : coeff n (H^k) = 0 :=
      coeff_of_lt_order n (lt_of_lt_of_le (by exact_mod_cast hk)
        (le_order_pow_of_constantCoeff_eq_zero k hc))
    rw [weighted, coeff_subst' (HasSubst.of_constantCoeff_zero' hc)]
    rw [finsum_eq_finsetSum_of_support_subset _ (s:=Finset.range (n+1))]
    · rw [Rat.cast_sum, Finset.sum_mul, tsum_eq_sum (s:=Finset.range (n+1))]
      · apply Finset.sum_congr rfl
        intro k _
        simp [B,weighted,coeff_exp, div_eq_mul_inv]
        ring
      · intro k hk
        have hnk : n < k := by simpa [Finset.mem_range] using hk
        simp [B,weighted,hzero k hnk]
    · intro k hk
      by_contra! nh
      have hnk : n < k := by simpa [Finset.mem_range] using nh
      simp [Function.mem_support, hzero k hnk] at hk
  have heq : weighted r ((PowerSeries.exp ℚ).subst H) = (fun n => ∑' k, B k n) := funext hc'
  rw [heq]
  constructor
  · exact ((summable_prod_of_nonneg (fun p => hB p.2 p.1)).mp hswap).2
  · have hcomm : (∑' n, ∑' k, B k n) = ∑' k, ∑' n, B k n :=
      Summable.tsum_comm (f:=B) hs
    rw [hcomm]
    calc
      (∑' k, ∑' n, B k n) = ∑' k, v^k/k.factorial := tsum_congr fun k => (hrows k).2
      _ = Real.exp v := hExp.tsum_eq

end A218576Partial


open Filter Topology PowerSeries
open scoped BigOperators
namespace OMA.S_oeis_a218576

theorem modelDen_scaled (r : ℝ) (n : ℕ) :
    A218576Partial.weighted r modelDen n = A218576Partial.rawDen n * r^n := by
  let ι : ℚ →+* ℝ := Rat.castHom ℝ
  let dd : ℝ⟦X⟧ := PowerSeries.map ι modelDen
  let f : ℝ⟦X⟧ := 1-X^2-X^3
  have hdd : f*dd=1 := by
    have h := congrArg (PowerSeries.map ι) modelDen_inverse
    simpa [f,dd,basePoly,sub_sub] using h
  have hD : f * mk A218576Partial.rawDen = 1 := A218576Partial.denominator_identity
  have he : dd=mk A218576Partial.rawDen := by
    calc
      dd = dd * (f*mk A218576Partial.rawDen) := by rw [hD,mul_one]
      _ = (f*dd)*mk A218576Partial.rawDen := by ring
      _ = _ := by rw [hdd,one_mul]
  have hc := congrArg (PowerSeries.coeff n) he
  simp [dd,ι] at hc
  simp [A218576Partial.weighted, hc]

set_option maxHeartbeats 600000 in
theorem model_asymptotic_of_bounds (r : ℝ) (hr1 : 0.754 < r) (hr2 : r < 0.755)
    (hpoly : r^2+r^3=1)
    (hH : ∀ n, 0 ≤ PowerSeries.coeff n modelH)
    (hs : Summable (fun n => ‖A218576Partial.weighted r modelH n‖))
    (hbr :
      let c := Real.exp (∑' n, A218576Partial.weighted r modelH n) / (2+r^3)
      43328430766.390 ≤ c ∧ c < 43328430766.391) :
    ∃ c : ℝ, (43328430766.390 : ℝ) ≤ c ∧ c < 43328430766.391 ∧
      ∀ d : ℝ, d ^ 3 = d + 1 →
         Asymptotics.IsEquivalent atTop (fun n : ℕ => (a n:ℝ)) (fun n : ℕ => c*d^n) := by
  open A218576Partial in
  let z (n : ℕ) := rawDen n * r^n
  have hr : 0 < r := by linarith
  have hb : 1/4 < r^3 := by
    have hh := pow_lt_pow_left₀ hr1 (by norm_num : 0 ≤ (0.754:ℝ)) (by decide : (3:ℕ) ≠ 0)
    norm_num at hh ⊢
    linarith
  have hb1 : r^3 < 1 := by nlinarith [sq_nonneg r]
  have z0 : z 0 = 1 := by simp [z,rawDen]
  have z1 : z 1 = 0 := by simp [z,rawDen]
  have z2 : z 2 = r^2 := by simp [z,rawDen]
  have zrec (n : ℕ) : z (n+3)=r^2*z (n+1)+r^3*z n := scaledDen_recurrence r n
  have hz : Tendsto z atTop (𝓝 (1/(2+r^3))) :=
    recurrence_limit hpoly hb hb1 z0 z1 z2 zrec
  have hzb (n : ℕ) : 0 ≤ z n ∧ z n ≤ 1 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases n with _ | _ | _ | n
      · simp [z0]
      · simp [z1]
      · exact ⟨z2 ▸ by positivity, by rw [z2]; nlinarith [pow_nonneg hr.le 3]⟩
      · have h₁ := ih (n+1) (by omega)
        have h₂ := ih n (by omega)
        rw [zrec]
        refine ⟨by positivity [h₁.1,h₂.1], ?_⟩
        calc
          _ ≤ r^2*1+r^3*1 := add_le_add
                (mul_le_mul_of_nonneg_left h₁.2 (sq_nonneg _))
                (mul_le_mul_of_nonneg_left h₂.2 (pow_nonneg hr.le _))
          _ = 1 := by simpa using hpoly
  obtain ⟨hg, hgv⟩ := weighted_exp_eval r hr.le modelH_cc hH hs
  have hgn (n : ℕ) : 0 ≤ weighted r modelG n := by
    have h0' : HasSubst modelH := HasSubst.of_constantCoeff_zero' modelH_cc
    unfold weighted modelG
    have hcoef : 0 ≤ PowerSeries.coeff n ((PowerSeries.exp ℚ).subst modelH) := by
      rw [coeff_subst' h0']
      apply finsum_nonneg
      intro k
      rw [coeff_exp]
      have hPow (j : ℕ) : ∀ i, 0 ≤ PowerSeries.coeff i (modelH^j) := by
        induction j with
        | zero => intro i; simp [coeff_one]; split <;> norm_num
        | succ j hj =>
          intro i
          rw [pow_succ,coeff_mul]
          exact Finset.sum_nonneg fun x _ => mul_nonneg (hj _) (hH _)
      simp only [Algebra.algebraMap_self, RingHom.id_apply,smul_eq_mul]
      exact mul_nonneg (by positivity) (hPow _ _)
    exact mul_nonneg (by exact_mod_cast hcoef) (pow_nonneg hr.le _)
  have hga : Summable (fun n => |weighted r modelG n|) := by
    have hEq : (fun n => |weighted r modelG n|) = weighted r modelG :=
      funext fun n => abs_of_nonneg (hgn n)
    rw [hEq]
    exact hg
  let c := Real.exp (∑' n, weighted r modelH n) / (2+r^3)
  have ht : Tendsto (fun n : ℕ => (a n:ℝ)*r^n) atTop (𝓝 c) := by
    have hconv := convolution_limit hga (show (0:ℝ) ≤ 1 by norm_num)
      (fun n => by rw [abs_of_nonneg (hzb n).1]; exact (hzb n).2) hz
    have hc : (∑' n, weighted r modelG n)*(1/(2+r^3)) = c := by
      rw [show (∑' n, weighted r modelG n) = Real.exp (∑' n, weighted r modelH n) from hgv]
      unfold c
      ring
    rw [hc] at hconv
    apply hconv.congr
    intro n
    symm
    have hleft : weighted r (mk a) n = (a n:ℝ)*r^n := by simp [weighted]
    rw [← hleft,model_factorization,weighted_mul]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => weighted r modelG i * weighted r modelDen j) n]
    apply Finset.sum_congr rfl
    intro k _
    rw [modelDen_scaled]
  refine ⟨c,hbr.1,hbr.2,?_⟩
  intro d hd
  have hD : (r⁻¹)^3 = r⁻¹+1 := by
    field_simp [ne_of_gt hr]
    nlinarith
  have hDb : (6/5:ℝ) < r⁻¹ := by
    rw [inv_eq_one_div]
    apply (lt_div_iff₀ hr).2
    linarith
  have hd' : d = r⁻¹ := by
    have hp : (d-r⁻¹)*(d^2+d*r⁻¹+(r⁻¹)^2-1)=0 := by nlinarith [hd,hD]
    have hDsq : (6/5:ℝ)^2 < (r⁻¹)^2 := pow_lt_pow_left₀ hDb (by norm_num) (by decide)
    have hn : d^2+d*r⁻¹+(r⁻¹)^2-1 ≠ 0 := by nlinarith [sq_nonneg (d+r⁻¹/2)]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right hn)
  subst d
  have hcp : 0 < c := by
    exact div_pos (Real.exp_pos _) (by positivity)
  apply (Asymptotics.isEquivalent_iff_tendsto_one
      (Eventually.of_forall fun n : ℕ => mul_ne_zero hcp.ne' (pow_ne_zero n (by positivity)))).2
  have htd : Tendsto (fun n : ℕ => (a n:ℝ)*r^n/c) atTop (𝓝 1) := by
    simpa only [div_self hcp.ne'] using ht.div_const c
  apply htd.congr
  intro n
  change _ = (a n:ℝ)/(c*(r⁻¹)^n)
  rw [inv_pow]
  field_simp [hcp.ne', ne_of_gt hr]

end OMA.S_oeis_a218576

open OMA.S_oeis_a218576 A218576Partial.NI
theorem OMA.solution : type_of% @OMA.S_oeis_a218576.main := by
  obtain ⟨r, hr, hroot⟩ := plastic_exists
  have hrl : 0.754 < r := (by norm_num [plasticR] : (0.754:ℝ)<plasticR.l).trans_le hr.2.1
  have hru : r < 0.755 := hr.2.2.trans_lt (by norm_num [plasticR])
  obtain ⟨hH, hl, hu⟩ := certified_H_bounds hr hroot
  exact model_asymptotic_of_bounds r hrl hru hroot modelH_nonneg hH (c_interval hr hl hu)
