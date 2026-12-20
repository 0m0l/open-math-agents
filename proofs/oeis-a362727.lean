import OMAStatements.S_oeis_a362727
import Mathlib
namespace A727A
variable {c:ℕ → ℤ}
open PowerSeries Finset
open scoped PowerSeries Nat
theorem exp_coeff_sum {f : ℚ⟦X⟧} (hf : constantCoeff f = 0) (n : ℕ) :
    coeff n ((exp ℚ).subst f) =
      ∑ k ∈ range (n+1),(1 / (k.factorial:ℚ)) * coeff n (f^k):=by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hf)]
  simp only [coeff_exp,Algebra.algebraMap_self,RingHom.id_apply,smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  intro k hk
  apply mem_range.mpr
  by_contra! hn
  have hnk:(n:ℕ∞) < (k:ℕ∞):=by exact_mod_cast (show n < k by omega)
  have hd : coeff n (f^k) = 0 := PowerSeries.coeff_of_lt_order _
    (hnk.trans_le (PowerSeries.le_order_pow_of_constantCoeff_eq_zero _ hf))
  exact hk (by simp [hd])
theorem formalExp_constant {f : ℚ⟦X⟧} (hf : constantCoeff f = 0) :
    constantCoeff ((exp ℚ).subst f) = 1:=by
  rw [← coeff_zero_eq_constantCoeff,exp_coeff_sum hf]
  simp
theorem formalExp_derivative {f : ℚ⟦X⟧} (hf : constantCoeff f = 0) :
    derivative ℚ ((exp ℚ).subst f) = derivative ℚ f * (exp ℚ).subst f:=by
  rw [derivative_subst (HasSubst.of_constantCoeff_zero' hf),derivative_exp,mul_comm]
theorem derivative_equation_unique {a f g : ℚ⟦X⟧}
    (hf:derivative ℚ f = a*f) (hg:derivative ℚ g = a*g)
    (h0:constantCoeff f = constantCoeff g):f = g:=by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa only [coeff_zero_eq_constantCoeff] using h0
    | succ n =>
      have h₁:=congrArg (coeff n) hf
      have h₂:=congrArg (coeff n) hg
      simp only [coeff_derivative,coeff_mul] at h₁ h₂
      have hsum:(∑ ij ∈ antidiagonal n,coeff ij.1 a * coeff ij.2 f) =
          ∑ ij ∈ antidiagonal n,coeff ij.1 a * coeff ij.2 g:=by
        apply sum_congr rfl
        intro ij hij
        rw [ih ij.2 (by have:=mem_antidiagonal.mp hij; omega)]
      rw [hsum,← h₂] at h₁
      exact (mul_left_cancel₀ (by positivity:(n+1:ℚ) ≠ 0) (by
        simpa only [mul_comm] using h₁))
theorem formalExp_add {f g : ℚ⟦X⟧} (hf : constantCoeff f = 0)
    (hg:constantCoeff g = 0) :
    (exp ℚ).subst (f+g) = (exp ℚ).subst f * (exp ℚ).subst g:=by
  have hc:constantCoeff (f+g) = 0:=by simp [hf,hg]
  apply derivative_equation_unique (a:=derivative ℚ f + derivative ℚ g)
  · simpa only [map_add] using formalExp_derivative hc
  · rw [Derivation.leibniz, formalExp_derivative hf, formalExp_derivative hg]
    ring
  · simp [formalExp_constant hc,formalExp_constant hf,formalExp_constant hg]
theorem formalExp_expand {f : ℚ⟦X⟧} (hf : constantCoeff f = 0) {q : ℕ}
    (hq:q ≠ 0) :
    PowerSeries.expand q hq ((exp ℚ).subst f) = (exp ℚ).subst (f.expand q hq):=by
  exact expand_subst q hq (HasSubst.of_constantCoeff_zero' hf) (exp ℚ)
theorem formalExp_zero:(exp ℚ).subst (0:ℚ⟦X⟧) = 1 :=
  (subst_zero_eq_C_constantCoeff (f:=exp ℚ)).trans (by simp)
theorem formalExp_C_nat_mul {f : ℚ⟦X⟧} (hf : constantCoeff f = 0) (c : ℕ) :
    (exp ℚ).subst (C (c:ℚ) * f) = ((exp ℚ).subst f)^c:=by
  induction c with
  | zero =>
    rw [Nat.cast_zero,map_zero,zero_mul,pow_zero]
    exact formalExp_zero
  | succ c ih =>
    rw [Nat.cast_succ,map_add,add_mul,map_one,one_mul,
      formalExp_add (by simp [hf]) hf,ih,pow_succ]
section Val
variable {ι:Type*}
variable {p:ℕ} [Fact p.Prime]
omit [Fact p.Prime] in
theorem valGE_mono {x:ℚ} {k l:ℤ} (hkl:k ≤ l) (hx:(x = 0 ∨ l ≤ padicValRat p (x))):(x = 0 ∨ k ≤ padicValRat p (x)) :=
  hx.imp_right (hkl.trans ·)
theorem valGE_add {x y : ℚ} {k : ℤ} (hx : (x = 0 ∨ k ≤ padicValRat p (x))) (hy : (y = 0 ∨ k ≤ padicValRat p (y))) :
    (x + y = 0 ∨ k ≤ padicValRat p (x + y)):=by
  rcases hx with rfl | hx
  · simpa using hy
  rcases hy with rfl | hy
  · exact Or.inr (by simpa using hx)
  by_cases h:x+y = 0
  · exact Or.inl h
  · exact Or.inr ((le_min hx hy).trans (padicValRat.min_le_padicValRat_add h))
omit [Fact p.Prime] in
theorem valGE_neg {x:ℚ} {k:ℤ} (hx:(x = 0 ∨ k ≤ padicValRat p (x))):(-x = 0 ∨ k ≤ padicValRat p (-x)):=by
  rcases hx with rfl | hx
  · simp
  · exact Or.inr (by rwa [padicValRat.neg])
theorem valGE_sub {x y : ℚ} {k : ℤ} (hx : (x = 0 ∨ k ≤ padicValRat p (x))) (hy : (y = 0 ∨ k ≤ padicValRat p (y))) :
    (x - y = 0 ∨ k ≤ padicValRat p (x - y)):=by
  simpa only [sub_eq_add_neg] using valGE_add hx (valGE_neg hy)
theorem valGE_mul {x y : ℚ} {k l : ℤ} (hx : (x = 0 ∨ k ≤ padicValRat p (x))) (hy : (y = 0 ∨ l ≤ padicValRat p (y))) :
    (x * y = 0 ∨ k + l ≤ padicValRat p (x * y)):=by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  rcases eq_or_ne y 0 with rfl | hy0
  · simp
  exact Or.inr (by rw [padicValRat.mul hx0 hy0]; exact add_le_add (hx.resolve_left hx0) (hy.resolve_left hy0))
theorem valGE_sum {k : ℤ} (s : Finset ι) (f : ι → ℚ)
    (hf:∀ i ∈ s,(f i = 0 ∨ k ≤ padicValRat p (f i))) :
    (∑ i ∈ s,f i = 0 ∨ k ≤ padicValRat p (∑ i ∈ s,f i)):=by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [sum_cons]
    exact valGE_add (hf i (mem_cons_self _ _))
      (ih (fun j hj => hf j (mem_cons_of_mem hj)))
omit [Fact p.Prime] in
theorem valGE_nat (j:ℕ):((j:ℚ) = 0 ∨ (0:ℤ) ≤ padicValRat p ((j:ℚ))):=by
  right
  rw [padicValRat.of_nat]
  exact Int.natCast_nonneg _
omit [Fact p.Prime] in
theorem valGE_int (z:ℤ):((z:ℚ) = 0 ∨ (0:ℤ) ≤ padicValRat p ((z:ℚ))):=by
  right
  rw [padicValRat.of_int]
  exact Int.natCast_nonneg _
theorem valGE_p_pow (k:ℕ):((p:ℚ)^k = 0 ∨ (k:ℤ) ≤ padicValRat p ((p:ℚ)^k)):=by
  have hp:=Fact.out (p:=p.Prime)
  right
  rw [← Nat.cast_pow,padicValRat.of_nat,padicValNat.prime_pow]
theorem coeff_mul_valGE {f g : ℚ⟦X⟧} {u v : ℤ} {n : ℕ}
    (hf:∀ i ≤ n,(coeff i f = 0 ∨ u ≤ padicValRat p (coeff i f)))
    (hg:∀ i ≤ n,(coeff i g = 0 ∨ v ≤ padicValRat p (coeff i g))) :
    (coeff n (f * g) = 0 ∨ u + v ≤ padicValRat p (coeff n (f * g))):=by
  rw [coeff_mul]
  apply valGE_sum
  intro ij hij
  have h:=mem_antidiagonal.mp hij
  exact valGE_mul (hf ij.1 (by omega)) (hg ij.2 (by omega))
theorem coeff_pow_valGE {f : ℚ⟦X⟧} {u : ℤ} {n : ℕ}
    (hf:∀ i ≤ n,(coeff i f = 0 ∨ u ≤ padicValRat p (coeff i f))) (k:ℕ) :
    (coeff n (f^k) = 0 ∨ (k:ℤ) * u ≤ padicValRat p (coeff n (f^k))):=by
  induction k generalizing n with
  | zero =>
      simp only [pow_zero,Nat.cast_zero,zero_mul,coeff_one]
      split <;> simp
  | succ k ih =>
      rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
      exact coeff_mul_valGE (fun i hi => ih (fun j hj => hf j (hj.trans hi))) hf
theorem formalExp_sub_one_valGE {f : ℚ⟦X⟧} {u : ℤ}
    (hu:1 ≤ u) (hf0:constantCoeff f = 0) (hf:∀ i,(coeff i f = 0 ∨ u ≤ padicValRat p (coeff i f)))
    (n:ℕ):(coeff n ((exp ℚ).subst f - 1) = 0 ∨ u ≤ padicValRat p (coeff n ((exp ℚ).subst f - 1))):=by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [coeff_zero_eq_constantCoeff,formalExp_constant hf0]
  rw [map_sub,coeff_one,if_neg hn,sub_zero,exp_coeff_sum hf0]
  apply valGE_sum
  intro k hk
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [coeff_one,hn]
  have hfact:(1 / (k !:ℚ) = 0 ∨ -(padicValNat p (k !):ℤ) ≤ padicValRat p (1 / (k !:ℚ))):=by
    right
    rw [one_div,padicValRat.inv,padicValRat.of_nat]
  have hbound:=valGE_mul hfact (coeff_pow_valGE (n:=n) (fun i _ => hf i) k)
  apply valGE_mono _ hbound
  have hval:=padicValNat_factorial_lt_of_ne_zero (p:=p) hk0
  have hl:(padicValNat p (k !):ℤ) ≤ (k:ℤ)-1:=by omega
  have hmul:(k:ℤ) - 1 ≤ ((k:ℤ) - 1)*u:=by
    simpa using (mul_le_mul_of_nonneg_left hu (show 0 ≤ (k:ℤ)-1 by omega))
  linarith
theorem local_den {x:ℚ} (hx:(x = 0 ∨ (0:ℤ) ≤ padicValRat p (x))):¬p ∣ x.den:=by
  rcases hx with rfl | hx
  · simpa using (Fact.out (p:=p.Prime)).not_dvd_one
  intro hd
  have hnum:¬p ∣ x.num.natAbs:=by
    intro hnum
    have hg:=Nat.dvd_gcd hnum hd
    rw [x.reduced.gcd_eq_one] at hg
    exact (Fact.out (p:=p.Prime)).not_dvd_one hg
  have hv:=one_le_padicValNat_of_dvd x.den_ne_zero hd
  rw [padicValRat_def p x,padicValInt,padicValNat.eq_zero_of_not_dvd hnum] at hx
  omega
theorem norm_le_one_of_val {x : ℚ} (hx : (x = 0 ∨ (0 : ℤ) ≤ padicValRat p (x))) :
    ‖(x:ℚ_[p])‖ ≤ 1:=Padic.norm_rat_le_one (local_den hx)
theorem val_one_of_norm_lt {x:ℚ} (hx:‖(x:ℚ_[p])‖ < 1):(x = 0 ∨ (1:ℤ) ≤ padicValRat p (x)):=by
  rcases eq_or_ne x 0 with h | h
  · exact Or.inl h
  right
  rw [Padic.eq_padicNorm,padicNorm.eq_zpow_of_nonzero h] at hx
  have hp1:(1:ℚ) < p:=by exact_mod_cast (Fact.out (p:=p.Prime)).one_lt
  have hx':(p:ℚ)^(-padicValRat p x) < 1:=by exact_mod_cast hx
  have:=(zpow_lt_one_iff_right₀ hp1).mp hx'
  omega
private theorem pow_congr_expand {f : ℚ⟦X⟧}
    (hf:∀ i,(coeff i f = 0 ∨ (0:ℤ) ≤ padicValRat p (coeff i f))) (n:ℕ) :
    (coeff n (f^p - f.expand p (Fact.out (p:=p.Prime)).ne_zero) = 0 ∨ (1:ℤ) ≤ padicValRat p (coeff n (f^p - f.expand p (Fact.out (p:=p.Prime)).ne_zero))):=by
  let g:ℤ_[p]⟦X⟧:=PowerSeries.mk (fun i => ⟨((coeff i f:ℚ):ℚ_[p]),norm_le_one_of_val (hf i)⟩)
  have hg:g.map PadicInt.Coe.ringHom = f.map (Rat.castHom ℚ_[p]):=by
    ext i
    rw [coeff_map,coeff_map]
    simp only [g]
    erw [coeff_mk]
    rfl
  have h:(g^p - g.expand p (Fact.out (p:=p.Prime)).ne_zero).map PadicInt.toZMod = 0:=by
    rw [map_sub,map_pow,PowerSeries.map_expand]
    have hF : ((g.map PadicInt.toZMod).expand p (Fact.out (p := p.Prime)).ne_zero).map
        (frobenius (ZMod p) p) = (g.map PadicInt.toZMod)^p:=by
      exact MvPowerSeries.map_frobenius_expand p (Fact.out (p:=p.Prime)).ne_zero
    have hF':frobenius (ZMod p) p = RingHom.id (ZMod p):=by
      ext x
      exact ZMod.pow_card x
    rw [hF',PowerSeries.map_id] at hF
    change ((g.map PadicInt.toZMod).expand p (Fact.out (p:=p.Prime)).ne_zero) = _ at hF
    rw [hF,sub_self]
  have hn:=congrArg (coeff n) h
  rw [coeff_map,map_zero,← RingHom.mem_ker,PadicInt.ker_toZMod,IsLocalRing.mem_maximalIdeal,
    PadicInt.mem_nonunits] at hn
  have hMap:(g^p - g.expand p (Fact.out (p:=p.Prime)).ne_zero).map PadicInt.Coe.ringHom =
      (f^p - f.expand p (Fact.out (p:=p.Prime)).ne_zero).map (Rat.castHom ℚ_[p]):=by
    rw [map_sub,map_pow,PowerSeries.map_expand,hg,map_sub,map_pow,PowerSeries.map_expand]
  have hc:=congrArg (coeff n) hMap
  rw [coeff_map,coeff_map] at hc
  apply val_one_of_norm_lt
  rw [PadicInt.norm_def] at hn
  change ‖((coeff n (g^p - g.expand p _):ℤ_[p]):ℚ_[p])‖ < 1 at hn
  have:((coeff n (g^p - g.expand p (Fact.out (p:=p.Prime)).ne_zero):ℤ_[p]):ℚ_[p]) =
    ((coeff n (f^p - f.expand p (Fact.out (p:=p.Prime)).ne_zero):ℚ):ℚ_[p]):=hc
  rwa [this] at hn
private theorem coeff_mul_first {f g : ℚ⟦X⟧} {n : ℕ}
    (hf:∀ i < n,coeff i f = 0) :
    coeff n (f*g) = coeff n f * constantCoeff g:=by
  rw [coeff_mul,← coeff_zero_eq_constantCoeff]
  apply sum_eq_single (n,0)
  · intro p hp hne
    have h:=mem_antidiagonal.mp hp
    have hlt:p.1 < n:=by
      by_contra! hle
      apply hne
      apply Prod.ext <;> omega
    simp [hf p.1 hlt]
  · simp
private theorem pow_first_difference {f g : ℚ⟦X⟧} {n : ℕ}
    (hf:constantCoeff f = 1) (hg:constantCoeff g = 1)
    (hfg:∀ j < n,coeff j f = coeff j g) (k:ℕ) :
    coeff n (f^k-g^k) = ((coeff n f) - (coeff n g))*(k:ℚ):=by
  rw [← (Commute.all f g).mul_geom_sum₂ k,coeff_mul_first (by
    intro j hj
    simp [hfg j hj]),map_sub]
  simp [hf,hg]
theorem integral_of_prime_factor {F G : ℚ⟦X⟧}
    (hF:constantCoeff F = 1)
    (hG:∀ j,(coeff j (G - 1) = 0 ∨ (1:ℤ) ≤ padicValRat p (coeff j (G - 1))))
    (he:F^p = F.expand p (Fact.out (p:=p.Prime)).ne_zero * G)
    (n:ℕ):(coeff n F = 0 ∨ (0:ℤ) ≤ padicValRat p (coeff n F)):=by
  have hp1:=(Fact.out (p:=p.Prime)).one_lt
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn:n = 0
    · subst n
      simp [coeff_zero_eq_constantCoeff,hF]
    let f:ℚ⟦X⟧:=PowerSeries.mk (fun j => if j < n then coeff j F else 0)
    have hf:∀ j,(coeff j f = 0 ∨ (0:ℤ) ≤ padicValRat p (coeff j f)):=by
      intro j
      by_cases hj:j < n
      · simpa [f,hj] using ih j hj
      · simp [f,hj]
    have hf0:constantCoeff f = 1:=by
      simp [f,Nat.pos_of_ne_zero hn,coeff_zero_eq_constantCoeff,hF]
    have hf3:=pow_congr_expand hf n
    have h3eq:(coeff n (F^p - F.expand p (Fact.out (p:=p.Prime)).ne_zero) = 0 ∨ (1:ℤ) ≤ padicValRat p (coeff n (F^p - F.expand p (Fact.out (p:=p.Prime)).ne_zero))):=by
      rw [he,← mul_sub_one]
      simpa only [zero_add] using coeff_mul_valGE (f := F.expand p (Fact.out (p := p.Prime)).ne_zero)
        (g:=G-1) (n:=n) (u:=0) (v:=1)
        (fun i hi => (show (coeff i (F.expand p (Fact.out (p:=p.Prime)).ne_zero) = 0 ∨ (0:ℤ) ≤ padicValRat p (coeff i (F.expand p (Fact.out (p:=p.Prime)).ne_zero))) from by
          rw [coeff_expand]
          split
          · exact ih (i/p) (by
              by_cases hi0:i = 0
              · simpa [hi0] using Nat.pos_of_ne_zero hn
              exact (Nat.div_lt_self (Nat.pos_of_ne_zero hi0) hp1).trans_le hi)
          · exact Or.inl rfl)) (fun j _ => hG j)
    have hE:coeff n (F.expand p (Fact.out (p:=p.Prime)).ne_zero) =
        coeff n (f.expand p (Fact.out (p:=p.Prime)).ne_zero):=by
      rw [coeff_expand,coeff_expand]
      split <;> simp [f,Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp1]
    have hdiff:=valGE_sub h3eq hf3
    simp only [map_sub,hE,sub_sub_sub_cancel_right] at hdiff
    rw [← map_sub,pow_first_difference (k:=p) hF hf0 (by
      intro i hi
      simp [f,hi])] at hdiff
    simp only [f,coeff_mk,lt_irrefl,if_false,sub_zero] at hdiff
    rcases eq_or_ne (coeff n F) 0 with hc | hc
    · exact Or.inl hc
    right
    have hpQ:(p:ℚ) ≠ 0:=by exact_mod_cast (Fact.out (p:=p.Prime)).ne_zero
    have hval:=hdiff.resolve_left (mul_ne_zero hc hpQ)
    rw [padicValRat.mul hc hpQ,padicValRat.self hp1] at hval
    omega
theorem log_gauss_gen (b : ℕ → ℚ)
    (hb:∀ j,(b j = 0 ∨ (0:ℤ) ≤ padicValRat p (b j)))
    (hg:∀ m,m ≠ 0 → (b (p * m) - b m = 0 ∨ ((padicValNat p m:ℤ) + 1) ≤ padicValRat p (b (p * m) - b m)))
    (j:ℕ) :
    (coeff j (C (p : ℚ) * (PowerSeries.mk fun i => b i / (i : ℚ)) -
        (PowerSeries.mk fun i => b i / (i:ℚ)).expand p (Fact.out (p:=p.Prime)).ne_zero) = 0 ∨ (1:ℤ) ≤ padicValRat p (coeff j (C (p:ℚ) * (PowerSeries.mk fun i => b i / (i:ℚ)) -
        (PowerSeries.mk fun i => b i / (i:ℚ)).expand p (Fact.out (p:=p.Prime)).ne_zero))):=by
  have hp:=Fact.out (p:=p.Prime)
  rw [map_sub,coeff_C_mul,coeff_expand]
  rcases eq_or_ne j 0 with rfl | hj
  · simp
  by_cases hd:p ∣ j
  · obtain ⟨m,rfl⟩ := hd
    have hm:m ≠ 0:=right_ne_zero_of_mul hj
    rw [if_pos (dvd_mul_right _ _),Nat.mul_div_cancel_left _ hp.pos]
    simp only [coeff_mk,Nat.cast_mul]
    have he:(p:ℚ)*(b (p*m)/((p:ℚ)*(m:ℚ))) - b m/(m:ℚ) =
        (b (p*m) - b m) * (m:ℚ)⁻¹:=by
      have hmq:(m:ℚ) ≠ 0:=by exact_mod_cast hm
      have hpq:(p:ℚ) ≠ 0:=by exact_mod_cast hp.ne_zero
      field_simp
    rw [he]
    have hs:=hg m hm
    have hv:((m:ℚ)⁻¹ = 0 ∨ (-(padicValNat p m:ℤ)) ≤ padicValRat p ((m:ℚ)⁻¹)):=by
      right
      rw [padicValRat.inv,padicValRat.of_nat]
    exact valGE_mono (by omega) (valGE_mul hs hv)
  · rw [if_neg hd, sub_zero]
    simp only [coeff_mk,div_eq_mul_inv]
    have hv:((j:ℚ)⁻¹ = 0 ∨ (0:ℤ) ≤ padicValRat p ((j:ℚ)⁻¹)):=by
      right
      rw [padicValRat.inv,padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd hd]
      simp
    have hprime:((p:ℚ) = 0 ∨ (1:ℤ) ≤ padicValRat p ((p:ℚ))):=Or.inr (padicValRat.self hp.one_lt).ge
    simpa only [add_zero] using valGE_mul hprime (valGE_mul (hb j) hv)
theorem exp_integral_gen (b : ℕ → ℚ)
    (hb:∀ j,(b j = 0 ∨ (0:ℤ) ≤ padicValRat p (b j)))
    (hg:∀ m,m ≠ 0 → (b (p * m) - b m = 0 ∨ ((padicValNat p m:ℤ) + 1) ≤ padicValRat p (b (p * m) - b m)))
    (n:ℕ):(coeff n ((exp ℚ).subst (PowerSeries.mk fun i => b i / (i:ℚ))) = 0 ∨ (0:ℤ) ≤ padicValRat p (coeff n ((exp ℚ).subst (PowerSeries.mk fun i => b i / (i:ℚ))))):=by
  have hp:=Fact.out (p:=p.Prime)
  obtain ⟨L,hLdef⟩:∃ L:ℚ⟦X⟧,L = PowerSeries.mk fun i => b i / (i:ℚ):=⟨_,rfl⟩
  rw [← hLdef]
  have hL0:constantCoeff L = 0:=by simp [hLdef]
  obtain ⟨d,hddef⟩:∃ d:ℚ⟦X⟧,d = C (p:ℚ) * L - L.expand p hp.ne_zero:=⟨_,rfl⟩
  have hd:constantCoeff d = 0:=by
    rw [hddef,← coeff_zero_eq_constantCoeff,map_sub,coeff_C_mul,coeff_expand]
    simp [coeff_zero_eq_constantCoeff,hL0]
  refine integral_of_prime_factor (F := (exp ℚ).subst L) (G := (exp ℚ).subst d)
    (formalExp_constant hL0)
    (fun j => formalExp_sub_one_valGE le_rfl hd (by
      intro i
      rw [hddef,hLdef]
      exact log_gauss_gen b hb hg i) j) ?_ n
  rw [← formalExp_C_nat_mul hL0 p,formalExp_expand hL0,← formalExp_add (by simp [hL0]) hd]
  congr 1
  rw [hddef]
  ring
end Val
theorem integral_of_valuations {x : ℚ}
    (h:∀ p:ℕ,p.Prime → (x = 0 ∨ (0:ℤ) ≤ padicValRat p x)):∃ z:ℤ,x = (z:ℚ):=by
  refine ⟨x.num,(Rat.den_eq_one_iff x).mp ?_ |>.symm⟩
  by_contra! hd
  obtain ⟨p,hp,hpdiv⟩:=Nat.exists_prime_and_dvd hd
  have:Fact p.Prime:=⟨hp⟩
  exact local_den (h p hp) hpdiv
theorem odd_input_gauss
    (hG : ∀ q : ℕ, q.Prime → 3 ≤ q → ∀ m s : ℕ, 0 < m → 0 < s →
      (q:ℤ)^s ∣ (c (m * q^s - 1):ℤ) - (c (m * q^(s - 1) - 1):ℤ))
    {p:ℕ} [Fact p.Prime] (m:ℕ) (hm:m ≠ 0) :
    (((if (p * m) % 2 = 1 then 2 * c ((p * m) - 1) else 0:ℤ):ℚ) - ((if m % 2 = 1 then 2 * c (m - 1) else 0:ℤ):ℚ) = 0 ∨ ((padicValNat p m:ℤ) + 1) ≤ padicValRat p (((if (p * m) % 2 = 1 then 2 * c ((p * m) - 1) else 0:ℤ):ℚ) - ((if m % 2 = 1 then 2 * c (m - 1) else 0:ℤ):ℚ))):=by
  have hp:=Fact.out (p:=p.Prime)
  by_cases h2:p = 2
  · subst h2
    have he:(2*m) % 2 ≠ 1:=by omega
    rw [if_neg he]
    by_cases hodd:m % 2 = 1
    · rw [if_pos hodd]
      have hd:¬2 ∣ m:=by omega
      rw [padicValNat.eq_zero_of_not_dvd hd]
      push_cast
      have hv:((2:ℚ) = 0 ∨ (1:ℤ) ≤ padicValRat 2 ((2:ℚ))):=Or.inr (padicValRat.self (p:=2) (by decide)).ge
      have ht:=valGE_neg (valGE_mul hv (valGE_int (p:=2) (c (m - 1))))
      simpa only [Nat.cast_zero,zero_add,add_zero,zero_sub,neg_mul] using ht
    · rw [if_neg hodd]
      simp
  · have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hpodd:p % 2 = 1:=Nat.odd_iff.mp (hp.odd_of_ne_two h2)
    have hpar:(p*m) % 2 = m % 2:=by rw [Nat.mul_mod,hpodd,one_mul,Nat.mod_mod]
    rw [hpar]
    by_cases hodd:m % 2 = 1
    · rw [if_pos hodd, if_pos hodd]
      obtain ⟨m0,hm0⟩:p^(padicValNat p m) ∣ m:=pow_padicValNat_dvd
      have hm0pos:0 < m0:=by
        rcases Nat.eq_zero_or_pos m0 with h | h
        · rw [h, mul_zero] at hm0
          exact absurd hm0 hm
        · exact h
      have h:=hG p hp hp3 m0 (padicValNat p m + 1) hm0pos (by omega)
      have e1:m0 * p^(padicValNat p m + 1) = p * m:=by
        conv_rhs => rw [hm0]
        ring
      have e2:m0 * p^(padicValNat p m + 1 - 1) = m:=by
        rw [Nat.add_sub_cancel]
        conv_rhs => rw [hm0]
        ring
      rw [e1,e2] at h
      obtain ⟨w,hw⟩:=h
      have hwq:=congrArg (Int.cast:ℤ → ℚ) hw
      push_cast at hwq
      have heq : ((2 * c (p * m - 1) : ℤ) : ℚ) -
          ((2 * c (m - 1):ℤ):ℚ) =
          2 * ((p:ℚ)^(padicValNat p m + 1) * (w:ℚ)):=by
        push_cast
        linear_combination 2 * hwq
      rw [heq]
      have ht := valGE_mul (valGE_nat (p := p) 2)
        (valGE_mul (valGE_p_pow (p:=p) (padicValNat p m + 1)) (valGE_int (p:=p) w))
      exact valGE_mono (by omega) ht
    · rw [if_neg hodd, if_neg hodd]
      simp
theorem integral
    (hG : ∀ q : ℕ, q.Prime → 3 ≤ q → ∀ m s : ℕ, 0 < m → 0 < s →
      (q:ℤ)^s ∣ (c (m * q^s - 1):ℤ) - (c (m * q^(s - 1) - 1):ℤ))
    (n k:ℕ) :
    ∃ z:ℤ,PowerSeries.coeff k (((PowerSeries.exp ℚ).subst (PowerSeries.mk (fun i => if i % 2 = 1 then 2 * (c (i - 1):ℚ) / (i:ℚ) else 0)))^n) = (z:ℚ):=by
  have hL:PowerSeries.mk (fun i => if i % 2 = 1 then 2 * (c (i - 1):ℚ) / (i:ℚ) else 0) = PowerSeries.mk (fun i => ((if i % 2 = 1 then 2 * c (i - 1) else 0:ℤ):ℚ) / (i:ℚ)):=by
    ext i
    simp only [coeff_mk]
    split_ifs <;> push_cast <;> ring
  rw [hL]
  apply integral_of_valuations
  intro q hq
  have:Fact q.Prime:=⟨hq⟩
  simpa only [mul_zero] using coeff_pow_valGE (p := q) (n := k) (u := 0)
    (fun j _ => exp_integral_gen (p := q) (fun i => ((if i % 2 = 1 then 2 * c (i - 1) else 0 : ℤ) : ℚ))
      (fun j => valGE_int _) (fun m hm => odd_input_gauss hG m hm) j) n
end A727A
namespace A727B
variable {c:ℕ → ℤ}
open Finset
theorem block_sum {M : Type*} [AddCommMonoid M] (p m : ℕ) (f : ℕ → M) :
    ∑ k ∈ range (p * m),f k = ∑ q ∈ range m,∑ r ∈ range p,f (p * q + r):=by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ,Finset.sum_range_add,ih,Finset.sum_range_succ]
theorem divmod {p : ℕ} (hp : 0 < p) (x y : ℕ) (hy : y < p) :
    (p * x + y) % p = y ∧ (p * x + y) / p = x:=by
  constructor
  · rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hy
  · rw [Nat.mul_add_div hp,Nat.div_eq_of_lt hy,add_zero]
theorem lucas {p : ℕ} [Fact p.Prime] (n k : ℕ) :
    (n.choose k:ZMod p) = ((n % p).choose (k % p):ZMod p) * ((n / p).choose (k / p):ZMod p):=by
  rw [← Nat.cast_mul]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).2 Choose.choose_modEq_choose_mod_mul_choose_div_nat
theorem lucas_split {p : ℕ} [Fact p.Prime] (x y q r : ℕ) (hy : y < p) (hr : r < p) :
    ((p * x + y).choose (p * q + r):ZMod p) = (y.choose r:ZMod p) * (x.choose q:ZMod p):=by
  have hp:0 < p:=(Fact.out:p.Prime).pos
  rw [lucas,(divmod hp x y hy).1,(divmod hp x y hy).2,(divmod hp q r hr).1,(divmod hp q r hr).2]
theorem den_of_dvd {p : ℕ} [Fact p.Prime] {a b c : ℕ} (h : a ∣ b * c) (hb : (b : ZMod p) ≠ 0)
    (hc:(c:ZMod p) ≠ 0):(a:ZMod p) ≠ 0:=by
  intro ha
  rw [ZMod.natCast_eq_zero_iff] at ha
  rcases ((Fact.out:p.Prime).dvd_mul).1 (dvd_trans ha h) with h1 | h1
  · exact hb ((ZMod.natCast_eq_zero_iff _ _).2 h1)
  · exact hc ((ZMod.natCast_eq_zero_iff _ _).2 h1)
theorem cast_sum {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℚ)
    (hf:∀ i ∈ s,((f i).den:ZMod p) ≠ 0) :
    ((∑ i ∈ s, f i).den : ZMod p) ≠ 0 ∧
      ((∑ i ∈ s,f i:ℚ):ZMod p) = ∑ i ∈ s,((f i:ℚ):ZMod p):=by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    have h1:=hf a (Finset.mem_insert_self a s)
    obtain ⟨h2,h3⟩:=ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact ⟨den_of_dvd (Rat.add_den_dvd _ _) h1 h2,by rw [Rat.cast_add_of_ne_zero h1 h2,h3]⟩
theorem div_term {p : ℕ} [Fact p.Prime] (m : ℤ) (n : ℕ) (hn : (n : ZMod p) ≠ 0) :
    (((m : ℚ) / (n : ℚ)).den : ZMod p) ≠ 0 ∧
      (((m:ℚ) / (n:ℚ):ℚ):ZMod p) = (m:ZMod p) / (n:ZMod p):=by
  constructor
  · have hd:(((m:ℚ)/(n:ℚ)).den:ℤ) ∣ (n:ℤ):=by
      have:=Rat.den_dvd (m:ℤ) (n:ℤ)
      rwa [Rat.divInt_eq_div,Int.cast_natCast] at this
    have hd':((m:ℚ)/(n:ℚ)).den ∣ n:=Int.natCast_dvd_natCast.1 hd
    intro h0
    apply hn
    rw [ZMod.natCast_eq_zero_iff] at h0 ⊢
    exact dvd_trans h0 hd'
  · rw [Rat.cast_div_of_ne_zero, Rat.cast_intCast, Rat.cast_natCast]
    · simp
    · simpa using hn
theorem of_cast_zero {p : ℕ} [Fact p.Prime] (x : ℚ) (hd : (x.den : ZMod p) ≠ 0)
    (h0:(x:ZMod p) = 0):∃ u v:ℤ,¬ (p:ℤ) ∣ v ∧ x = (p:ℚ) * u / v:=by
  rw [Rat.cast_def] at h0
  have hn:(x.num:ZMod p) = 0:=(div_eq_zero_iff.mp h0).resolve_right hd
  obtain ⟨u,hu⟩:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hn
  refine ⟨u,x.den,?_,?_⟩
  · intro hdv
    apply hd
    rw [ZMod.natCast_eq_zero_iff]
    exact_mod_cast hdv
  · conv_lhs => rw [← Rat.num_div_den x]
    rw [hu]
    push_cast
    ring
theorem term_form (P Q : Prop) [Decidable P] [Decidable Q] (C1 C2 : ℤ) (i j : ℕ) :
    (if P then 2 * (C1 : ℚ) / (i : ℚ) else 0) * (if Q then 2 * (C2 : ℚ) / (j : ℚ) else 0)
      = (((if P then 2 * C1 else 0) * (if Q then 2 * C2 else 0):ℤ):ℚ) / ((i * j:ℕ):ℚ):=by
  split_ifs <;> push_cast <;> ring
theorem two_ne {p:ℕ} [Fact p.Prime] (hp7:7 ≤ p):(2:ZMod p) ≠ 0:=by
  intro h
  have h':((2:ℕ):ZMod p) = 0:=by exact_mod_cast h
  have:=Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).1 h')
  omega
theorem p_odd {p:ℕ} [Fact p.Prime] (hp7:7 ≤ p):p % 2 = 1:=by
  rcases (Fact.out:p.Prime).eq_two_or_odd with h | h
  · omega
  · exact h
theorem par {p : ℕ} [Fact p.Prime] (hp7 : 7 ≤ p)
    (hS : (∑ s ∈ Finset.Ico 1 p, ((c (s - 1) * c (p - s - 1) : ℤ)
       :ZMod p) / ((s:ZMod p)^2)) = 0)
    (e:ℕ) (he:e < 2) :
    (∑ s ∈ Finset.Ico 1 p, if s % 2 = e then ((c (s - 1) *
        c (p - s - 1):ℤ):ZMod p) / ((s:ZMod p)^2) else 0) = 0:=by
  have hodd:=p_odd hp7
  have hrefl : (∑ s ∈ Finset.Ico 1 p, if s % 2 = 0 then ((c (s - 1) *
        c (p - s - 1):ℤ):ZMod p) / ((s:ZMod p)^2) else 0) =
      (∑ s ∈ Finset.Ico 1 p, if s % 2 = 1 then ((c (s - 1) *
        c (p - s - 1):ℤ):ZMod p) / ((s:ZMod p)^2) else 0):=by
    apply Finset.sum_nbij' (fun s => p - s) (fun s => p - s)
    · intro s hs
      simp only [mem_Ico] at hs ⊢
      omega
    · intro s hs
      simp only [mem_Ico] at hs ⊢
      omega
    · intro s hs
      simp only [mem_Ico] at hs ⊢
      omega
    · intro s hs
      simp only [mem_Ico] at hs ⊢
      omega
    · intro s hs
      simp only [mem_Ico] at hs
      have hc:s % 2 = 0 ↔ (p - s) % 2 = 1:=by omega
      rw [if_congr hc rfl rfl]
      congr 1
      rw [Nat.sub_sub_self hs.2.le,Nat.cast_sub hs.2.le,ZMod.natCast_self,zero_sub,neg_sq,
        mul_comm]
  have hsum : (∑ s ∈ Finset.Ico 1 p, if s % 2 = 0 then ((c (s - 1) *
        c (p - s - 1):ℤ):ZMod p) / ((s:ZMod p)^2) else 0) +
      (∑ s ∈ Finset.Ico 1 p, if s % 2 = 1 then ((c (s - 1) *
        c (p - s - 1):ℤ):ZMod p) / ((s:ZMod p)^2) else 0) = 0:=by
    rw [← Finset.sum_add_distrib]
    refine (Finset.sum_congr rfl ?_).trans hS
    intro s _
    by_cases h0:s % 2 = 0
    · have h1 : ¬ s % 2 = 1 := by omega
      rw [if_pos h0,if_neg h1,add_zero]
    · have h1 : s % 2 = 1 := by omega
      rw [if_neg h0,if_pos h1,zero_add]
  rw [hrefl,← two_mul] at hsum
  have h1:=(mul_eq_zero.1 hsum).resolve_left (two_ne hp7)
  interval_cases e
  · rw [hrefl]; exact h1
  · exact h1
theorem G_eq {p : ℕ} [Fact p.Prime] (hp7 : 7 ≤ p) (F : ℕ → ZMod p)
    (hF:∀ a s,s + 2 ≤ p → ((c (p*a+s):ℤ):ZMod p) =
      F a * ((c s:ℤ):ZMod p))
    (h a s:ℕ) (ha:a < h) (hs1:1 ≤ s) (hs:s < p) :
    ((((if (p*a+s) % 2 = 1 then 2 * c (p*a+s-1) else 0) *
        (if (p*h-(p*a+s)) % 2 = 1 then 2 * c (p*h-(p*a+s)-1) else 0):ℤ)
       :ZMod p) / (((p*a+s) * (p*h-(p*a+s)):ℕ):ZMod p))
      = if (a + s) % 2 = 1 then
          (if h % 2 = 0 then -4 * F a * F (h-1-a) else 0) *
            (((c (s - 1) * c (p - s - 1) : ℤ) : ZMod p) /
              ((s:ZMod p)^2))
        else 0:=by
  have hodd:=p_odd hp7
  obtain ⟨b,rfl⟩:∃ b,h = a + 1 + b:=⟨h - a - 1,by omega⟩
  obtain ⟨t,ht⟩:∃ t,p = 2 * t + 1:=⟨p / 2,by omega⟩
  have hpa:p * a = 2 * (t * a) + a:=by rw [ht]; ring
  have hpb:p * b = 2 * (t * b) + b:=by rw [ht]; ring
  have e1:p*a+s-1 = p*a+(s-1):=by omega
  have e2:p*(a+1+b) - (p*a+s) = p*b + (p-s):=by
    have:p*(a+1+b) = p*a+p+p*b:=by ring
    omega
  have e3:p*b+(p-s)-1 = p*b+(p-s-1):=by omega
  have e4:a+1+b-1-a = b:=by omega
  rw [e2,e3,e1,e4]
  have hsz:(s:ZMod p) ≠ 0:=by
    intro h0
    have:=Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff s p).1 h0)
    omega
  by_cases hA:(a + s) % 2 = 1
  · have h1 : (p*a+s) % 2 = 1 := by omega
    rw [if_pos h1,if_pos hA]
    by_cases hB:(a+1+b) % 2 = 0
    · have h2 : (p*b+(p-s)) % 2 = 1 := by omega
      rw [if_pos h2,if_pos hB]
      push_cast [Nat.cast_sub hs.le]
      rw [hF a (s-1) (by omega),hF b (p-s-1) (by omega)]
      simp only [ZMod.natCast_self,zero_mul,zero_add,zero_sub]
      field_simp
      ring
    · have h2 : ¬ (p*b+(p-s)) % 2 = 1 := by omega
      rw [if_neg h2,if_neg hB]
      simp
  · have h1 : ¬ (p*a+s) % 2 = 1 := by omega
    rw [if_neg h1,if_neg hA]
    simp
theorem regroup {R : Type*} [CommRing R] (p a : ℕ) (K : R) (g : ℕ → R) :
    (∑ s ∈ Finset.Ico 1 p,if (a + s) % 2 = 1 then K * g s else 0) =
      K * ∑ s ∈ Finset.Ico 1 p,if s % 2 = (a + 1) % 2 then g s else 0:=by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hA:(a + s) % 2 = 1
  · rw [if_pos hA,if_pos (by omega)]
  · rw [if_neg hA,if_neg (by omega),mul_zero]
theorem inner_zero {R : Type*} [CommRing R] (p a : ℕ) (K : R) (g G : ℕ → R)
    (hG:∀ s ∈ Finset.Ico 1 p,G s = if (a + s) % 2 = 1 then K * g s else 0)
    (hpar:(∑ s ∈ Finset.Ico 1 p,if s % 2 = (a + 1) % 2 then g s else 0) = 0) :
    ∑ s ∈ Finset.Ico 1 p,G s = 0:=by
  rw [Finset.sum_congr rfl hG,regroup,hpar,mul_zero]
theorem zsum {p : ℕ} [Fact p.Prime] (hp7 : 7 ≤ p)
    (hS : (∑ s ∈ Finset.Ico 1 p, ((c (s - 1) * c (p - s - 1) : ℤ)
       :ZMod p) / ((s:ZMod p)^2)) = 0)
    (hLuc:∃ F:ℕ → ZMod p,∀ a s,s + 2 ≤ p → ((c (p*a+s):ℤ):ZMod p) = F a * ((c s:ℤ):ZMod p))
    (h:ℕ) :
    (∑ i ∈ (Finset.range (p * h + 1)).filter (fun i => ¬ p ∣ i),
      ((((if i % 2 = 1 then 2 * c (i - 1) else 0) *
        (if (p * h - i) % 2 = 1 then 2 * c (p * h - i - 1) else 0):ℤ):ZMod p) /
        ((i * (p * h - i):ℕ):ZMod p))) = 0:=by
  have hp:0 < p:=(Fact.out:p.Prime).pos
  obtain ⟨F,hF⟩:=hLuc
  rw [Finset.sum_filter,Finset.sum_range_succ,if_neg (not_not.2 (dvd_mul_right p h)),add_zero,
    block_sum]
  apply Finset.sum_eq_zero
  intro a ha
  rw [mem_range] at ha
  rw [Finset.range_eq_Ico,Finset.sum_eq_sum_Ico_succ_bot hp,
    if_neg (not_not.2 (by simp:p ∣ p * a + 0)),zero_add,zero_add]
  refine inner_zero p a (if h % 2 = 0 then -4 * F a * F (h - 1 - a) else 0) _ _ (fun s hs => ?_) (par hp7 hS ((a + 1) % 2) (Nat.mod_lt _ (by norm_num)))
  rw [mem_Ico] at hs
  have hnd:¬ p ∣ p * a + s:=by
    intro hd
    have:=Nat.le_of_dvd (by omega) ((Nat.dvd_add_right (dvd_mul_right p a)).1 hd)
    omega
  rw [if_pos hnd]
  exact G_eq hp7 F hF h a s ha hs.1 hs.2
theorem quad (p : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p)
    (hS : haveI : Fact p.Prime := ⟨hp⟩; (∑ s ∈ Finset.Ico 1 p, ((c (s - 1) * c (p - s - 1) : ℤ) : ZMod p) /
      ((s:ZMod p)^2)) = 0)
    (hLuc:∃ F:ℕ → ZMod p,∀ a s,s + 2 ≤ p → ((c (p*a+s):ℤ):ZMod p) = F a * ((c s:ℤ):ZMod p))
    (h:ℕ) :
    ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧
      (∑ i ∈ (Finset.range (p * h + 1)).filter (fun i => ¬ p ∣ i),
        (if i % 2 = 1 then 2 * (c (i - 1):ℚ) / (i:ℚ) else 0) *
        (if (p * h - i) % 2 = 1 then 2 * (c (p * h - i - 1):ℚ) / ((p * h - i:ℕ):ℚ) else 0))
      = (p:ℚ) * u / v:=by
  have:Fact p.Prime:=⟨hp⟩
  have hden:∀ i ∈ (Finset.range (p * h + 1)).filter (fun i => ¬ p ∣ i),
      ((i * (p * h - i):ℕ):ZMod p) ≠ 0:=by
    intro i hi
    rw [mem_filter,mem_range] at hi
    have h1:(i:ZMod p) ≠ 0:=fun h0 => hi.2 ((ZMod.natCast_eq_zero_iff _ _).1 h0)
    have h2:((p * h - i:ℕ):ZMod p) ≠ 0:=by
      intro h0
      apply hi.2
      have hd:=(ZMod.natCast_eq_zero_iff _ _).1 h0
      have e:i = p * h - (p * h - i):=by omega
      rw [e]
      exact Nat.dvd_sub (dvd_mul_right p h) hd
    rw [Nat.cast_mul]
    exact mul_ne_zero h1 h2
  rw [Finset.sum_congr rfl (fun i _ => term_form (i % 2 = 1) ((p * h - i) % 2 = 1)
    (c (i - 1)) (c (p * h - i - 1)) i (p * h - i))]
  obtain ⟨hd,hc⟩:=cast_sum (p:=p) _ _ (fun i hi => (div_term _ _ (hden i hi)).1)
  apply of_cast_zero _ hd
  rw [hc,Finset.sum_congr rfl (fun i hi => (div_term _ _ (hden i hi)).2)]
  exact zsum hp7 hS hLuc h
end A727B
namespace A727C1
open PowerSeries Finset
open scoped PowerSeries
theorem exp_coeff_sum {f : ℚ⟦X⟧} (hf : constantCoeff f = 0) (n : ℕ) :
    coeff n ((exp ℚ).subst f) =
      ∑ k ∈ range (n+1),(1 / (k.factorial:ℚ)) * coeff n (f^k):=by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hf)]
  simp only [coeff_exp,Algebra.algebraMap_self,RingHom.id_apply,smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  intro k hk
  apply mem_range.mpr
  by_contra! hn
  have hnk:(n:ℕ∞) < (k:ℕ∞):=by exact_mod_cast (show n < k by omega)
  have hd : coeff n (f^k) = 0 := PowerSeries.coeff_of_lt_order _
    (hnk.trans_le (PowerSeries.le_order_pow_of_constantCoeff_eq_zero _ hf))
  exact hk (by simp [hd])
theorem formalExp_constant {f : ℚ⟦X⟧} (hf : constantCoeff f = 0) :
    constantCoeff ((exp ℚ).subst f) = 1:=by
  rw [← coeff_zero_eq_constantCoeff,exp_coeff_sum hf]
  simp
theorem formalExp_derivative {f : ℚ⟦X⟧} (hf : constantCoeff f = 0) :
    derivative ℚ ((exp ℚ).subst f) = derivative ℚ f * (exp ℚ).subst f:=by
  rw [derivative_subst (HasSubst.of_constantCoeff_zero' hf),derivative_exp,mul_comm]
theorem derivative_equation_unique {a f g : ℚ⟦X⟧}
    (hf:derivative ℚ f = a*f) (hg:derivative ℚ g = a*g)
    (h0:constantCoeff f = constantCoeff g):f = g:=by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa only [coeff_zero_eq_constantCoeff] using h0
    | succ n =>
      have h₁:=congrArg (coeff n) hf
      have h₂:=congrArg (coeff n) hg
      simp only [coeff_derivative,coeff_mul] at h₁ h₂
      have hsum:(∑ ij ∈ antidiagonal n,coeff ij.1 a * coeff ij.2 f) =
          ∑ ij ∈ antidiagonal n,coeff ij.1 a * coeff ij.2 g:=by
        apply sum_congr rfl
        intro ij hij
        rw [ih ij.2 (by have:=mem_antidiagonal.mp hij; omega)]
      rw [hsum,← h₂] at h₁
      exact (mul_left_cancel₀ (by positivity:(n+1:ℚ) ≠ 0) (by
        simpa only [mul_comm] using h₁))
theorem formalExp_add {f g : ℚ⟦X⟧} (hf : constantCoeff f = 0)
    (hg:constantCoeff g = 0) :
    (exp ℚ).subst (f+g) = (exp ℚ).subst f * (exp ℚ).subst g:=by
  have hc:constantCoeff (f+g) = 0:=by simp [hf,hg]
  apply derivative_equation_unique (a:=derivative ℚ f + derivative ℚ g)
  · simpa only [map_add] using formalExp_derivative hc
  · rw [Derivation.leibniz, formalExp_derivative hf, formalExp_derivative hg]
    ring
  · simp [formalExp_constant hc,formalExp_constant hf,formalExp_constant hg]
theorem formalExp_expand {f : ℚ⟦X⟧} (hf : constantCoeff f = 0) {q : ℕ}
    (hq:q ≠ 0) :
    ((exp ℚ).subst f).expand q hq = (exp ℚ).subst (f.expand q hq):=by
  exact expand_subst q hq (HasSubst.of_constantCoeff_zero' hf) (exp ℚ)
theorem formalExp_C_nat_mul {f : ℚ⟦X⟧} (hf : constantCoeff f = 0) (c : ℕ) :
    (exp ℚ).subst (C (c:ℚ) * f) = ((exp ℚ).subst f)^c:=by
  induction c with
  | zero =>
    rw [Nat.cast_zero,map_zero,zero_mul,pow_zero]
    exact (subst_zero_eq_C_constantCoeff (f:=exp ℚ)).trans (by simp)
  | succ c ih =>
    rw [Nat.cast_succ,map_add,add_mul,map_one,one_mul,
      formalExp_add (by simp [hf]) hf,ih,pow_succ]
theorem multiples_sum (f : ℕ → ℚ) {p n : ℕ} (hp : 0 < p) :
    (∑ k ∈ range (p*n+1),if p ∣ k then f (k/p) else 0) = ∑ k ∈ range (n+1),f k:=by
  rw [← sum_filter]
  apply sum_nbij (· / p)
  · intro k hk
    obtain ⟨h₁,h₂⟩:=mem_filter.mp hk
    have hmul:=Nat.mul_div_cancel' h₂
    have hle:k ≤ p*n:=by simpa [Nat.lt_succ_iff] using mem_range.mp h₁
    apply mem_range.mpr
    rw [Nat.lt_succ_iff]
    exact Nat.le_of_mul_le_mul_left (hmul.symm ▸ hle) hp
  · intro a ha b hb he
    have ha':=Nat.mul_div_cancel' (mem_filter.mp (Finset.mem_coe.mp ha)).2
    have hb':=Nat.mul_div_cancel' (mem_filter.mp (Finset.mem_coe.mp hb)).2
    change a/p = b/p at he
    rw [← ha',← hb',he]
  · intro k hk
    have hk':=mem_range.mp (Finset.mem_coe.mp hk)
    refine ⟨p*k,?_,Nat.mul_div_cancel_left k hp⟩
    apply Finset.mem_coe.mpr
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      (Nat.mul_le_mul_left p (Nat.le_of_lt_succ hk'))),dvd_mul_right p k⟩
  · intro k _
    rfl
theorem coeff_expand_mul_conv (A G : ℚ⟦X⟧) {p : ℕ} (hp : 0 < p) (M : ℕ) :
    coeff (p * M) (A.expand p hp.ne' * G) =
      ∑ j ∈ range (M+1),coeff (M - j) A * coeff (p * j) G:=by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have h1:∀ k ∈ range (p * M + 1),
      coeff k (A.expand p hp.ne') * coeff (p * M - k) G =
        if p ∣ k then (fun t => coeff t A * coeff (p * (M - t)) G) (k / p) else 0:=by
    intro k _
    rw [coeff_expand]
    split_ifs with hk
    · obtain ⟨t, rfl⟩ := hk
      simp only [Nat.mul_div_cancel_left t hp,Nat.mul_sub]
    · simp
  rw [sum_congr rfl h1]
  refine (multiples_sum (fun t => coeff t A * coeff (p * (M - t)) G) hp).trans ?_
  rw [← sum_range_reflect]
  apply sum_congr rfl
  intro j hj
  have hj':=mem_range.mp hj
  simp only [Nat.add_sub_cancel]
  rw [Nat.sub_sub_self (by omega:j ≤ M)]
theorem log_split (L : ℚ⟦X⟧) {p : ℕ} (hp : 0 < p) (M : ℕ) :
    C ((p * M:ℕ):ℚ) * L =
      C (M : ℚ) * L.expand p hp.ne' +
        C ((p * M:ℕ):ℚ) * PowerSeries.mk (fun i => if p ∣ i then
          PowerSeries.coeff i L - PowerSeries.coeff (i / p) L / (p:ℚ) else PowerSeries.coeff i L):=by
  have hp':(p:ℚ) ≠ 0:=by exact_mod_cast hp.ne'
  ext i
  simp only [map_add,coeff_C_mul,coeff_expand,coeff_mk]
  by_cases h:p ∣ i
  · simp only [if_pos h]
    push_cast
    field_simp
    ring
  · simp only [if_neg h]
    ring
theorem split (L : PowerSeries ℚ) (hL : PowerSeries.constantCoeff L = 0) (p M : ℕ) (hp : 0 < p) :
    PowerSeries.coeff (p * M) (((PowerSeries.exp ℚ).subst L)^(p * M)) - PowerSeries.coeff M (((PowerSeries.exp ℚ).subst L)^M) =
      ∑ j ∈ Finset.Icc 1 M, PowerSeries.coeff (M - j) (((PowerSeries.exp ℚ).subst L) ^ M) *
        PowerSeries.coeff (p * j) ((PowerSeries.exp ℚ).subst (PowerSeries.C ((p * M : ℕ) : ℚ) *
          PowerSeries.mk (fun i => if p ∣ i then PowerSeries.coeff i L - PowerSeries.coeff (i / p) L / (p:ℚ) else PowerSeries.coeff i L)) - 1):=by
  set D : ℚ⟦X⟧ := PowerSeries.mk (fun i => if p ∣ i then PowerSeries.coeff i L -
    PowerSeries.coeff (i / p) L / (p:ℚ) else PowerSeries.coeff i L) with hDdef
  have hD:constantCoeff D = 0:=by
    rw [← coeff_zero_eq_constantCoeff,hDdef,coeff_mk,if_pos (dvd_zero p),Nat.zero_div,
      coeff_zero_eq_constantCoeff,hL]
    simp
  have hCD:constantCoeff (C ((p * M:ℕ):ℚ) * D) = 0:=by simp [hD]
  have hLe:constantCoeff (L.expand p hp.ne') = 0:=by simp [hL]
  have hCL:constantCoeff (C (M:ℚ) * L.expand p hp.ne') = 0:=by simp [hLe]
  set G:ℚ⟦X⟧:=(exp ℚ).subst (C ((p * M:ℕ):ℚ) * D) with hG
  have hser:((exp ℚ).subst L)^(p * M) = PowerSeries.expand p hp.ne' (((exp ℚ).subst L)^M) * G:=by
    rw [← formalExp_C_nat_mul hL (p * M),log_split L hp M,← hDdef,
      formalExp_add hCL hCD,formalExp_C_nat_mul hLe,← formalExp_expand hL,map_pow]
    rfl
  rw [hser,coeff_expand_mul_conv _ _ hp M]
  have hG0:coeff 0 (G - 1) = 0:=by
    rw [map_sub,coeff_zero_eq_constantCoeff,hG,formalExp_constant hCD]
    simp
  have hsub:∑ j ∈ Finset.Icc 1 M,coeff (M - j) (((exp ℚ).subst L)^M) * coeff (p * j) (G - 1) =
      ∑ j ∈ range (M+1),coeff (M - j) (((exp ℚ).subst L)^M) * coeff (p * j) (G - 1):=by
    apply sum_subset
    · intro j hj
      have:=mem_Icc.mp hj
      exact mem_range.mpr (by omega)
    · intro j hj hn
      have h0:j = 0:=by
        by_contra hne
        exact hn (mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hne,by have:=mem_range.mp hj; omega⟩)
      subst h0
      simp [hG0]
  rw [hsub]
  simp only [map_sub,mul_sub,sum_sub_distrib]
  congr 1
  rw [sum_eq_single 0]
  · simp
  · intro j _ hj
    have:p * j ≠ 0:=Nat.mul_ne_zero hp.ne' hj
    simp [coeff_one,this]
  · intro h
    exact absurd (mem_range.mpr (Nat.succ_pos M)) h
end A727C1
namespace A727C2
variable {c:ℕ → ℤ}
open PowerSeries Finset
private lemma v_ne {p:ℕ} {v:ℤ} (h:¬ (p:ℤ) ∣ v):(v:ℚ) ≠ 0:=by
  intro h0
  have:v = 0:=by exact_mod_cast h0
  exact h (this ▸ dvd_zero _)
private lemma ndvd_mul {p : ℕ} (hp : p.Prime) {a b : ℤ} (ha : ¬ (p : ℤ) ∣ a)
    (hb:¬ (p:ℤ) ∣ b):¬ (p:ℤ) ∣ a * b:=by
  intro h
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h with h1 | h1
  · exact ha h1
  · exact hb h1
private lemma ndvd_one {p:ℕ} (hp:p.Prime):¬ (p:ℤ) ∣ 1 :=
  (Nat.prime_iff_prime_int.mp hp).not_dvd_one
private lemma P_zero {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ∃ u v:ℤ,¬ (p:ℤ) ∣ v ∧ (0:ℚ) = (p:ℚ)^k * u / v :=
  ⟨0,1,ndvd_one hp,by simp⟩
private lemma P_int {p : ℕ} (hp : p.Prime) (a : ℤ) :
    ∃ u v:ℤ,¬ (p:ℤ) ∣ v ∧ (a:ℚ) = (p:ℚ)^0 * u / v :=
  ⟨a,1,ndvd_one hp,by simp⟩
private lemma P_mono {p k₁ k₂ : ℕ} {x : ℚ}
    (h:∃ u v:ℤ,¬ (p:ℤ) ∣ v ∧ x = (p:ℚ)^k₂ * u / v) (hle:k₁ ≤ k₂) :
    ∃ u v:ℤ,¬ (p:ℤ) ∣ v ∧ x = (p:ℚ)^k₁ * u / v:=by
  obtain ⟨u,v,hv,rfl⟩:=h
  refine ⟨u * (p:ℤ)^(k₂ - k₁),v,hv,?_⟩
  push_cast
  rw [show (p:ℚ)^k₂ = (p:ℚ)^k₁ * (p:ℚ)^(k₂ - k₁) by
    rw [← pow_add,Nat.add_sub_cancel' hle]]
  ring
private lemma P_add {p k : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx:∃ u v:ℤ,¬ (p:ℤ) ∣ v ∧ x = (p:ℚ)^k * u / v)
    (hy:∃ u v:ℤ,¬ (p:ℤ) ∣ v ∧ y = (p:ℚ)^k * u / v) :
    ∃ u v:ℤ,¬ (p:ℤ) ∣ v ∧ x + y = (p:ℚ)^k * u / v:=by
  obtain ⟨u₁,v₁,hv₁,rfl⟩:=hx
  obtain ⟨u₂,v₂,hv₂,rfl⟩:=hy
  refine ⟨u₁ * v₂ + u₂ * v₁,v₁ * v₂,ndvd_mul hp hv₁ hv₂,?_⟩
  have h1:=v_ne hv₁
  have h2:=v_ne hv₂
  push_cast
  field_simp
private lemma P_mul {p k₁ k₂ : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx:∃ u v:ℤ,¬ (p:ℤ) ∣ v ∧ x = (p:ℚ)^k₁ * u / v)
    (hy:∃ u v:ℤ,¬ (p:ℤ) ∣ v ∧ y = (p:ℚ)^k₂ * u / v) :
    ∃ u v:ℤ,¬ (p:ℤ) ∣ v ∧ x * y = (p:ℚ)^(k₁ + k₂) * u / v:=by
  obtain ⟨u₁,v₁,hv₁,rfl⟩:=hx
  obtain ⟨u₂,v₂,hv₂,rfl⟩:=hy
  refine ⟨u₁ * u₂,v₁ * v₂,ndvd_mul hp hv₁ hv₂,?_⟩
  push_cast
  rw [pow_add]
  ring
private lemma P_sum {ι : Type*} {p k : ℕ} (hp : p.Prime) (s : Finset ι) (f : ι → ℚ)
    (h:∀ i ∈ s,∃ u v:ℤ,¬ (p:ℤ) ∣ v ∧ f i = (p:ℚ)^k * u / v) :
    ∃ u v:ℤ,¬ (p:ℤ) ∣ v ∧ ∑ i ∈ s,f i = (p:ℚ)^k * u / v:=by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using P_zero hp k
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact P_add hp (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
private lemma P_div_nat {p k n : ℕ} (hp : p.Prime) {x : ℚ}
    (hx:∃ u v:ℤ,¬ (p:ℤ) ∣ v ∧ x = (p:ℚ)^k * u / v) (hn:¬ p ∣ n) :
    ∃ u v:ℤ,¬ (p:ℤ) ∣ v ∧ x / (n:ℚ) = (p:ℚ)^k * u / v:=by
  obtain ⟨u,v,hv,rfl⟩:=hx
  have hn':¬ (p:ℤ) ∣ (n:ℤ):=by exact_mod_cast hn
  refine ⟨u,v * n,ndvd_mul hp hv hn',?_⟩
  push_cast
  ring
private lemma P_pow_dvd {p k n : ℕ} (hp : p.Prime) (hd : p ^ k ∣ n) :
    ∃ u v:ℤ,¬ (p:ℤ) ∣ v ∧ (n:ℚ) = (p:ℚ)^k * u / v:=by
  obtain ⟨m,rfl⟩:=hd
  exact ⟨m,1,ndvd_one hp,by push_cast; ring⟩
private lemma P_pow {p k : ℕ} (hp : p.Prime) {x : ℚ}
    (h:∃ u v:ℤ,¬ (p:ℤ) ∣ v ∧ x = (p:ℚ)^k * u / v) :
    ∀ n:ℕ,∃ u v:ℤ,¬ (p:ℤ) ∣ v ∧ x^n = (p:ℚ)^(n * k) * u / v
  | 0 => by simpa using P_int hp 1
  | n + 1 => by
    rw [pow_succ,Nat.succ_mul]
    exact P_mul hp (P_pow hp h n) h
private lemma P_div_val {p a n : ℕ} (hp : p.Prime) (hn : n ≠ 0) {x : ℚ}
    (hva:padicValNat p n ≤ a)
    (h:∃ u v:ℤ,¬ (p:ℤ) ∣ v ∧ x = (p:ℚ)^a * u / v) :
    ∃ u v:ℤ,¬ (p:ℤ) ∣ v ∧ x / (n:ℚ) = (p:ℚ)^(a - padicValNat p n) * u / v:=by
  have:Fact p.Prime:=⟨hp⟩
  set w:=padicValNat p n
  set n':=n / p^w
  have hn_eq:n = p^w * n':=(Nat.mul_div_cancel' pow_padicValNat_dvd).symm
  have hn'_nd:¬ p ∣ n':=by
    intro hd
    have hd1:p^(w + 1) ∣ n:=by rw [pow_succ,hn_eq]; exact Nat.mul_dvd_mul_left (p^w) hd
    have:=(padicValNat_dvd_iff_le hn).mp hd1
    omega
  obtain ⟨u,v,hv,rfl⟩:=h
  have hp0:(p:ℚ) ≠ 0:=Nat.cast_ne_zero.mpr hp.ne_zero
  have hn'z:¬ (p:ℤ) ∣ (n':ℤ):=by exact_mod_cast hn'_nd
  refine ⟨u,v * n',ndvd_mul hp hv hn'z,?_⟩
  rw [hn_eq,Nat.cast_mul,Nat.cast_pow]
  have hpow:(p:ℚ)^a = (p:ℚ)^w * (p:ℚ)^(a - w):=by
    rw [← pow_add,Nat.add_sub_of_le hva]
  rw [hpow]
  have hpv0:(p:ℚ)^w ≠ 0:=pow_ne_zero w hp0
  have hn'0:(n':ℚ) ≠ 0:=Nat.cast_ne_zero.mpr (by
    intro h0; rw [h0,Nat.mul_zero] at hn_eq; exact hn hn_eq)
  have hv0:=v_ne hv
  push_cast
  field_simp
private lemma exp_coeff_sum {f : PowerSeries ℚ} (hf : constantCoeff f = 0) (n : ℕ) :
    coeff n ((exp ℚ).subst f) =
      ∑ k ∈ range (n+1),(1 / (k.factorial:ℚ)) * coeff n (f^k):=by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hf)]
  simp only [coeff_exp,Algebra.algebraMap_self,RingHom.id_apply,smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  intro k hk
  apply mem_range.mpr
  by_contra! hn
  have hnk:(n:ℕ∞) < (k:ℕ∞):=by exact_mod_cast (show n < k by omega)
  have hd : coeff n (f^k) = 0 := PowerSeries.coeff_of_lt_order _
    (hnk.trans_le (PowerSeries.le_order_pow_of_constantCoeff_eq_zero _ hf))
  exact hk (by simp [hd])
private lemma pow_coeff_int {p : ℕ} (hp : p.Prime) (d : ℕ → ℚ)
    (hint:∀ i,∃ u v:ℤ,¬ (p:ℤ) ∣ v ∧ d i = (p:ℚ)^0 * u / v) :
    ∀ h n : ℕ, ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧
      coeff n (PowerSeries.mk d^h) = (p:ℚ)^0 * u / v:=by
  intro h
  induction h with
  | zero =>
    intro n
    rw [pow_zero,coeff_one]
    split_ifs
    · simpa using P_int hp 1
    · exact P_zero hp 0
  | succ h ih =>
    intro n
    rw [pow_succ,coeff_mul]
    apply P_sum hp
    intro x _
    rw [coeff_mk]
    exact P_mono (P_mul hp (ih x.1) (hint x.2)) (by norm_num)
private lemma core {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) (d : ℕ → ℚ) (hd0 : d 0 = 0)
    (hint:∀ i,∃ u v:ℤ,¬ (p:ℤ) ∣ v ∧ d i = (p:ℚ)^0 * u / v)
    (hdiv:∀ E t,p^E ∣ t → ∃ u v:ℤ,¬ (p:ℤ) ∣ v ∧ d (p * t) = (p:ℚ)^(2 * (E + 1)) * u / v)
    (hquad : ∀ j, ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧
      ∑ i ∈ (range (p * j + 1)).filter (fun i => ¬ p ∣ i), d i * d (p * j - i)
        = (p:ℚ)^1 * u / v)
    (N t e:ℕ) (ht:1 ≤ t) (hN:p^t ∣ N) (j:ℕ) (hj:p^e ∣ j) :
    ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧
      coeff (p * j) ((exp ℚ).subst (C (N:ℚ) * PowerSeries.mk d) - 1) =
        (p:ℚ)^(min (t + 2 + 2 * e) (2 * t + 1)) * u / v:=by
  have:Fact p.Prime:=⟨hp⟩
  have hd2:∀ i,p ∣ i → ∃ u v:ℤ,¬ (p:ℤ) ∣ v ∧ d i = (p:ℚ)^2 * u / v:=by
    rintro i ⟨s,rfl⟩
    exact P_mono (hdiv 0 s (by simp)) (by norm_num)
  have hc:constantCoeff (C (N:ℚ) * PowerSeries.mk d) = 0:=by
    rw [map_mul,← coeff_zero_eq_constantCoeff_apply (PowerSeries.mk d),coeff_mk,hd0,mul_zero]
  rw [map_sub,exp_coeff_sum hc,sum_range_succ']
  simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,one_mul,add_sub_cancel_right]
  apply P_sum hp
  intro h _
  rw [mul_pow,← map_pow,coeff_C_mul]
  have hN1:∃ u v:ℤ,¬ (p:ℤ) ∣ v ∧ (N:ℚ) = (p:ℚ)^t * u / v :=
    P_pow_dvd hp hN
  rcases h with _ | _ | h
  · have e1 : 1 / (((0 + 1).factorial : ℕ) : ℚ) *
        ((N:ℚ)^(0 + 1) * coeff (p * j) (PowerSeries.mk d^(0 + 1))) = (N:ℚ) * d (p * j):=by
      simp
    rw [e1]
    exact P_mono (P_mul hp hN1 (hdiv e j hj)) (by omega)
  · have hS : ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧
        coeff (p * j) (PowerSeries.mk d^2) = (p:ℚ)^1 * u / v:=by
      rw [pow_two,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp only [coeff_mk]
      rw [← Finset.sum_filter_add_sum_filter_not (range (p * j + 1)) (fun i => p ∣ i)]
      refine P_add hp ?_ (hquad j)
      apply P_sum hp
      intro i hi
      rw [Finset.mem_filter,Finset.mem_range] at hi
      have h2:p ∣ p * j - i:=Nat.dvd_sub (dvd_mul_right p j) hi.2
      exact P_mono (P_mul hp (hd2 i hi.2) (hd2 _ h2)) (by norm_num)
    have e2 : 1 / (((1 + 1).factorial : ℕ) : ℚ) *
        ((N:ℚ)^(1 + 1) * coeff (p * j) (PowerSeries.mk d^(1 + 1))) =
        ((N:ℚ)^2 * coeff (p * j) (PowerSeries.mk d^2)) / ((2:ℕ):ℚ):=by
      norm_num [Nat.factorial]
      ring
    rw [e2]
    have h2p:¬ p ∣ 2:=by
      intro hd
      have:=Nat.le_of_dvd (by norm_num) hd
      omega
    exact P_mono (P_div_nat hp (P_mul hp (P_pow hp hN1 2) hS) h2p) (by omega)
  · have e3 : 1 / (((h + 1 + 1 + 1).factorial : ℕ) : ℚ) *
        ((N:ℚ)^(h + 1 + 1 + 1) * coeff (p * j) (PowerSeries.mk d^(h + 1 + 1 + 1))) =
        ((N : ℚ) ^ (h + 3) / (((h + 3).factorial : ℕ) : ℚ)) *
          coeff (p * j) (PowerSeries.mk d^(h + 3)):=by
      ring
    rw [e3]
    have hleg:=sub_one_mul_padicValNat_factorial (p:=p) (h + 3)
    have hv:(p - 1) * padicValNat p (h + 3).factorial ≤ h + 3:=by omega
    have h6:6 * padicValNat p (h + 3).factorial ≤ h + 3 :=
      le_trans (Nat.mul_le_mul_right _ (by omega)) hv
    have hNp:=P_pow hp hN1 (h + 3)
    have hsplit:(h + 3) * t = (h + 1) * t + 2 * t:=by ring
    have hH1:h + 1 ≤ (h + 1) * t:=Nat.le_mul_of_pos_right _ ht
    have hq:=P_div_val hp (Nat.factorial_ne_zero (h + 3)) (by omega) hNp
    exact P_mono (P_mul hp hq (pow_coeff_int hp d hint (h + 3) (p * j))) (by omega)
private lemma d_div (p : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p)
    (hSeed : ∀ m s : ℕ, 0 < m → 0 < s →
      (p : ℤ) ^ (3 * s) ∣ (c (m * p ^ s - 1) : ℤ) -
        (c (m * p^(s - 1) - 1):ℤ))
    (E t:ℕ) (hE:p^E ∣ t) :
    ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧
      (if (p * t) % 2 = 1 then 2 * (c (p * t - 1) : ℚ) / ((p * t : ℕ) : ℚ) else 0) -
        (if ((p * t) / p) % 2 = 1 then
          2 * (c ((p * t) / p - 1):ℚ) / (((p * t) / p:ℕ):ℚ) else 0) / (p:ℚ)
      = (p:ℚ)^(2 * (E + 1)) * u / v:=by
  have hp2:p % 2 = 1:=Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  rw [Nat.mul_div_cancel_left t hp.pos]
  have hpt:(p * t) % 2 = t % 2:=by rw [Nat.mul_mod,hp2,one_mul,Nat.mod_mod]
  rw [hpt]
  by_cases hodd:t % 2 = 1
  swap
  · rw [if_neg hodd, if_neg hodd, zero_div, sub_zero]
    exact P_zero hp _
  rw [if_pos hodd,if_pos hodd]
  have ht0:t ≠ 0:=by rintro rfl; simp at hodd
  obtain ⟨e,n,hn,hte⟩:=Nat.exists_eq_pow_mul_and_not_dvd ht0 p hp.ne_one
  have hn0:0 < n:=Nat.pos_of_ne_zero (by rintro rfl; simp at hte; exact ht0 hte)
  subst hte
  have hEe:E ≤ e:=by
    have hcop:Nat.Coprime (p^E) n :=
      Nat.Coprime.pow_left E ((Nat.Prime.coprime_iff_not_dvd hp).mpr hn)
    exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp (hcop.dvd_of_dvd_mul_right hE)
  apply P_mono (k₂:=2 * (e + 1)) _ (by omega)
  obtain ⟨z,hz⟩:=hSeed n (e + 1) hn0 (by omega)
  have i1:n * p^(e + 1) = p * (p^e * n):=by ring
  have i2:n * p^(e + 1 - 1) = p^e * n:=by rw [Nat.add_sub_cancel,mul_comm]
  rw [i1,i2] at hz
  have hzq:(c (p * (p^e * n) - 1):ℚ) =
      (c (p^e * n - 1):ℚ) + (p:ℚ)^(3 * (e + 1)) * z:=by
    have h:=congrArg (fun x:ℤ => (x:ℚ)) hz
    push_cast at h
    linarith
  have hnz:¬ (p:ℤ) ∣ (n:ℤ):=by exact_mod_cast hn
  refine ⟨2 * z,n,hnz,?_⟩
  rw [hzq]
  have hp0:(p:ℚ) ≠ 0:=Nat.cast_ne_zero.mpr hp.ne_zero
  have hn0':(n:ℚ) ≠ 0:=Nat.cast_ne_zero.mpr (by omega)
  push_cast
  field_simp
  ring
theorem bound' (p : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p)
    (hSeed : ∀ m s : ℕ, 0 < m → 0 < s →
      (p:ℤ)^(3 * s) ∣ (c (m * p^s - 1):ℤ) - (c (m * p^(s - 1) - 1):ℤ))
    (hQuad : ∀ h : ℕ, ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧
      (∑ i ∈ (Finset.range (p * h + 1)).filter (fun i => ¬ p ∣ i),
        (if i % 2 = 1 then 2 * (c (i - 1):ℚ) / (i:ℚ) else 0) *
        (if (p * h - i) % 2 = 1 then 2 * (c (p * h - i - 1):ℚ) / ((p * h - i:ℕ):ℚ) else 0))
      = (p:ℚ) * u / v)
    (N:ℕ) (t e:ℕ) (ht:1 ≤ t) (hN:p^t ∣ N) (j:ℕ) (hj:p^e ∣ j) :
    ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧
      PowerSeries.coeff (p * j) ((PowerSeries.exp ℚ).subst (PowerSeries.C (N : ℚ) *
        PowerSeries.mk (fun i => if p ∣ i then
            (if i % 2 = 1 then 2 * (c (i - 1):ℚ) / (i:ℚ) else 0) -
            (if (i / p) % 2 = 1 then 2 * (c (i / p - 1):ℚ) / ((i / p:ℕ):ℚ) else 0) / (p:ℚ)
          else (if i % 2 = 1 then 2 * (c (i - 1):ℚ) / (i:ℚ) else 0))) - 1)
      = (p:ℚ)^(min (t + 2 + 2 * e) (2 * t + 1)) * u / v:=by
  refine core hp hp7 _ ?_ ?_ ?_ ?_ N t e ht hN j hj
  · simp
  · intro i
    by_cases hi:p ∣ i
    · obtain ⟨t, rfl⟩ := hi
      rw [if_pos (dvd_mul_right p t)]
      exact P_mono (d_div p hp hp7 hSeed 0 t (by simp)) (by norm_num)
    · rw [if_neg hi]
      split_ifs
      · have h1 : ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧
            2 * (c (i - 1):ℚ) = (p:ℚ)^0 * u / v :=
          ⟨2 * c (i - 1),1,ndvd_one hp,by push_cast; ring⟩
        exact P_div_nat hp h1 hi
      · exact P_zero hp 0
  · intro E s hE
    rw [if_pos (dvd_mul_right p s)]
    exact d_div p hp hp7 hSeed E s hE
  · intro j'
    obtain ⟨u,v,hv,h⟩:=hQuad j'
    refine ⟨u,v,hv,?_⟩
    rw [pow_one,← h]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_filter,Finset.mem_range] at hi
    have h2:¬ p ∣ p * j' - i:=by
      intro hd
      have h3:=Nat.dvd_sub (dvd_mul_right p j') hd
      rw [Nat.sub_sub_self (by omega)] at h3
      exact hi.2 h3
    rw [if_neg hi.2,if_neg h2]
end A727C2
namespace A727C3
variable {c:ℕ → ℤ}
open PowerSeries
theorem pdiv_add {p : ℕ} (hp : p.Prime) {k : ℕ} {x y : ℚ}
    (hx:∃ u v:ℤ,¬ (p:ℤ) ∣ v ∧ x = (p:ℚ)^k * u / v)
    (hy:∃ u v:ℤ,¬ (p:ℤ) ∣ v ∧ y = (p:ℚ)^k * u / v) :
    ∃ u v:ℤ,¬ (p:ℤ) ∣ v ∧ x + y = (p:ℚ)^k * u / v:=by
  obtain ⟨u1,v1,h1,rfl⟩:=hx
  obtain ⟨u2,v2,h2,rfl⟩:=hy
  have hpz:Prime (p:ℤ):=Nat.prime_iff_prime_int.mp hp
  refine ⟨u1 * v2 + u2 * v1,v1 * v2,?_,?_⟩
  · intro hd
    rcases hpz.dvd_or_dvd hd with h | h
    · exact h1 h
    · exact h2 h
  · have hv1:(v1:ℚ) ≠ 0:=by
      intro h0; apply h1; rw [Int.cast_eq_zero.mp h0]; exact dvd_zero _
    have hv2:(v2:ℚ) ≠ 0:=by
      intro h0; apply h2; rw [Int.cast_eq_zero.mp h0]; exact dvd_zero _
    push_cast
    field_simp
theorem pdiv_zero {p:ℕ} (hp:p.Prime) (k:ℕ):∃ u v:ℤ,¬ (p:ℤ) ∣ v ∧ (0:ℚ) = (p:ℚ)^k * u / v:=by
  refine ⟨0,1,?_,by simp⟩
  exact (Nat.prime_iff_prime_int.mp hp).not_dvd_one
theorem int_of_pdiv {p : ℕ} (hp : p.Prime) {k : ℕ} {x : ℚ} (z : ℤ) (hz : x = z)
    (hx:∃ u v:ℤ,¬ (p:ℤ) ∣ v ∧ x = (p:ℚ)^k * u / v) :
    ∃ w:ℤ,x = (p:ℚ)^k * w:=by
  obtain ⟨u,v,hv,hx⟩:=hx
  have hv0:(v:ℚ) ≠ 0:=by
    intro h0; apply hv; rw [Int.cast_eq_zero.mp h0]; exact dvd_zero _
  have key:z * v = (p:ℤ)^k * u:=by
    have:(z:ℚ) * v = (p:ℚ)^k * u:=by
      rw [← hz,hx]; field_simp
    exact_mod_cast this
  have hcop:IsCoprime ((p:ℤ)^k) v:=by
    apply IsCoprime.pow_left
    exact ((Nat.prime_iff_prime_int.mp hp).irreducible.coprime_iff_not_dvd).mpr hv
  have hd:(p:ℤ)^k ∣ z:=by
    have:(p:ℤ)^k ∣ z * v:=⟨u,key⟩
    exact hcop.dvd_of_dvd_mul_right this
  obtain ⟨w,hw⟩:=hd
  exact ⟨w,by rw [hz,hw]; push_cast; ring⟩
theorem pdiv_int_mul {p k : ℕ} {x : ℚ} (z : ℤ)
    (hx:∃ u v:ℤ,¬ (p:ℤ) ∣ v ∧ x = (p:ℚ)^k * u / v) :
    ∃ u v:ℤ,¬ (p:ℤ) ∣ v ∧ (z:ℚ) * x = (p:ℚ)^k * u / v:=by
  obtain ⟨u,v,hv,rfl⟩:=hx
  exact ⟨z * u,v,hv,by push_cast; ring⟩
theorem pdiv_sum {p : ℕ} (hp : p.Prime) {k : ℕ} {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf:∀ i ∈ s,∃ u v:ℤ,¬ (p:ℤ) ∣ v ∧ f i = (p:ℚ)^k * u / v) :
    ∃ u v:ℤ,¬ (p:ℤ) ∣ v ∧ ∑ i ∈ s,f i = (p:ℚ)^k * u / v:=by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using pdiv_zero hp k
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact pdiv_add hp (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
theorem pdiv_lower {p a b : ℕ} {x : ℚ} (hab : b ≤ a)
    (hx:∃ u v:ℤ,¬ (p:ℤ) ∣ v ∧ x = (p:ℚ)^a * u / v) :
    ∃ u v:ℤ,¬ (p:ℤ) ∣ v ∧ x = (p:ℚ)^b * u / v:=by
  obtain ⟨u,v,hv,rfl⟩:=hx
  refine ⟨(p:ℤ)^(a - b) * u,v,hv,?_⟩
  have h:(p:ℚ)^a = (p:ℚ)^b * (p:ℚ)^(a - b):=by
    rw [← pow_add]; congr 1; omega
  rw [h]; push_cast; ring
theorem pdiv_prod {p : ℕ} (hp : p.Prime) {e c m K : ℕ} {x y : ℚ} {w s : ℤ}
    (hw:¬ (p:ℤ) ∣ w) (hx:((p:ℚ)^e * w) * x = (p:ℚ)^(e + c) * s)
    (hy:∃ u v:ℤ,¬ (p:ℤ) ∣ v ∧ y = (p:ℚ)^m * u / v) (hK:K ≤ c + m) :
    ∃ u v:ℤ,¬ (p:ℤ) ∣ v ∧ x * y = (p:ℚ)^K * u / v:=by
  obtain ⟨u,v,hv,rfl⟩:=hy
  have hpz:Prime (p:ℤ):=Nat.prime_iff_prime_int.mp hp
  have hp0:(p:ℚ) ≠ 0:=by exact_mod_cast hp.ne_zero
  have hw0:(w:ℚ) ≠ 0:=by
    intro h0; apply hw; rw [Int.cast_eq_zero.mp h0]; exact dvd_zero _
  have hv0:(v:ℚ) ≠ 0:=by
    intro h0; apply hv; rw [Int.cast_eq_zero.mp h0]; exact dvd_zero _
  rw [pow_add] at hx
  have h2:(w:ℚ) * x = (p:ℚ)^c * s :=
    mul_left_cancel₀ (pow_ne_zero e hp0) (by linear_combination hx)
  have hx':x = (p:ℚ)^c * s / w:=by
    rw [eq_div_iff hw0]; linear_combination h2
  apply pdiv_lower hK
  refine ⟨s * u,w * v,?_,?_⟩
  · intro hd
    rcases hpz.dvd_or_dvd hd with h | h
    · exact hw h
    · exact hv h
  · rw [hx',pow_add]; push_cast; field_simp
theorem pow_logDeriv {F G : PowerSeries ℚ}
    (hD:PowerSeries.X * PowerSeries.derivative ℚ F = F * G) (n:ℕ) :
    PowerSeries.X * PowerSeries.derivative ℚ (F^n) = F^n * (PowerSeries.C (n:ℚ) * G):=by
  by_cases hn0:n = 0
  · subst hn0; simp
  · rw [PowerSeries.derivative_pow]
    have hpow:F^(n - 1) * F = F^n:=by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    calc PowerSeries.X * ((n : PowerSeries ℚ) * F ^ (n - 1) * PowerSeries.derivative ℚ F)
        = PowerSeries.C (n:ℚ) * (F^(n - 1) * (PowerSeries.X * PowerSeries.derivative ℚ F)):=by
          rw [← map_natCast PowerSeries.C n]; ring
      _ = PowerSeries.C (n:ℚ) * (F^(n - 1) * (F * G)):=by rw [hD]
      _ = (F^(n - 1) * F) * (PowerSeries.C (n:ℚ) * G):=by ring
      _ = F^n * (PowerSeries.C (n:ℚ) * G):=by rw [hpow]
theorem coeff_X_deriv (f : PowerSeries ℚ) (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.X * PowerSeries.derivative ℚ f) = (k:ℚ) * PowerSeries.coeff k f:=by
  rcases k with _ | m
  · simp
  · rw [PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_derivative]; push_cast; ring
theorem formalExp_derivative {f : PowerSeries ℚ} (hf : constantCoeff f = 0) :
    derivative ℚ ((exp ℚ).subst f) = derivative ℚ f * (exp ℚ).subst f:=by
  rw [derivative_subst (HasSubst.of_constantCoeff_zero' hf),derivative_exp,mul_comm]
theorem k_coeff (hint : ∀ n k : ℕ, ∃ z : ℤ, PowerSeries.coeff k (((PowerSeries.exp ℚ).subst (PowerSeries.mk (fun i => if i % 2 = 1 then 2 * (c (i - 1) : ℚ) / (i : ℚ) else 0))) ^ n) = (z : ℚ))
    (M k:ℕ):∃ z:ℤ,(k:ℚ) * PowerSeries.coeff k (((PowerSeries.exp ℚ).subst (PowerSeries.mk (fun i => if i % 2 = 1 then 2 * (c (i - 1):ℚ) / (i:ℚ) else 0)))^M) = (M:ℚ) * z:=by
  set L:=PowerSeries.mk (fun i => if i % 2 = 1 then 2 * (c (i - 1):ℚ) / (i:ℚ) else 0) with hLdef
  have hL0:PowerSeries.constantCoeff L = 0:=by
    rw [hLdef,← PowerSeries.coeff_zero_eq_constantCoeff_apply,PowerSeries.coeff_mk]; simp
  have hD:PowerSeries.X * PowerSeries.derivative ℚ ((PowerSeries.exp ℚ).subst L) =
      (PowerSeries.exp ℚ).subst L * (PowerSeries.X * PowerSeries.derivative ℚ L):=by
    rw [formalExp_derivative hL0]; ring
  have hP:=pow_logDeriv hD M
  have hG:∀ i,∃ g:ℤ,PowerSeries.coeff i (PowerSeries.X * PowerSeries.derivative ℚ L) = (g:ℚ):=by
    intro i
    rw [coeff_X_deriv,hLdef,PowerSeries.coeff_mk]
    split_ifs with h
    · refine ⟨2 * (c (i - 1) : ℤ), ?_⟩
      have hi:(i:ℚ) ≠ 0:=by
        have:i ≠ 0:=by omega
        exact_mod_cast this
      push_cast; field_simp
    · exact ⟨0,by simp⟩
  choose gf hgf using hG
  choose zf hzf using hint M
  refine ⟨∑ x ∈ Finset.HasAntidiagonal.antidiagonal k,zf x.1 * gf x.2,?_⟩
  rw [← coeff_X_deriv,hP,mul_left_comm,PowerSeries.coeff_C_mul,PowerSeries.coeff_mul]
  push_cast
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [hzf,hgf]
theorem level (p : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p)
    (ha:∀ m,OMA.S_oeis_a362727.a m = PowerSeries.coeff m (((PowerSeries.exp ℚ).subst (PowerSeries.mk (fun i => if i % 2 = 1 then 2 * (c (i - 1):ℚ) / (i:ℚ) else 0)))^m))
    (hint:∀ n k:ℕ,∃ z:ℤ,PowerSeries.coeff k (((PowerSeries.exp ℚ).subst (PowerSeries.mk (fun i => if i % 2 = 1 then 2 * (c (i - 1):ℚ) / (i:ℚ) else 0)))^n) = (z:ℚ))
    (hsplit:∀ (L:PowerSeries ℚ) (hL:PowerSeries.constantCoeff L = 0) (p M:ℕ) (hp:0 < p),
      PowerSeries.coeff (p * M) (((PowerSeries.exp ℚ).subst L)^(p * M)) - PowerSeries.coeff M (((PowerSeries.exp ℚ).subst L)^M) =
      ∑ j ∈ Finset.Icc 1 M, PowerSeries.coeff (M - j) (((PowerSeries.exp ℚ).subst L) ^ M) *
        PowerSeries.coeff (p * j) ((PowerSeries.exp ℚ).subst (PowerSeries.C ((p * M : ℕ) : ℚ) *
          PowerSeries.mk (fun i => if p ∣ i then PowerSeries.coeff i L - PowerSeries.coeff (i / p) L / (p:ℚ) else PowerSeries.coeff i L)) - 1))
    (hbound' : ∀ N : ℕ, ∀ t e : ℕ, 1 ≤ t → p ^ t ∣ N → ∀ j : ℕ, p ^ e ∣ j → ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧
      PowerSeries.coeff (p * j) ((PowerSeries.exp ℚ).subst (PowerSeries.C (N : ℚ) * PowerSeries.mk (fun i => if p ∣ i then
            (if i % 2 = 1 then 2 * (c (i - 1):ℚ) / (i:ℚ) else 0) -
            (if (i / p) % 2 = 1 then 2 * (c (i / p - 1):ℚ) / ((i / p:ℕ):ℚ) else 0) / (p:ℚ)
          else (if i % 2 = 1 then 2 * (c (i - 1):ℚ) / (i:ℚ) else 0))) - 1)
      = (p:ℚ)^(min (t + 2 + 2 * e) (2 * t + 1)) * u / v)
    (n r:ℕ) (hn:0 < n) (hr:0 < r) (hrv:r ≤ 2 * padicValNat p n + 1) :
    ∃ z:ℤ,OMA.S_oeis_a362727.a (n * p^r) - OMA.S_oeis_a362727.a (n * p^(r - 1)) = (p:ℚ)^(3 * r) * z:=by
  have hL0:PowerSeries.constantCoeff (PowerSeries.mk (fun i => if i % 2 = 1 then 2 * (c (i - 1):ℚ) / (i:ℚ) else 0)) = 0:=by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,PowerSeries.coeff_mk]; simp
  obtain ⟨r',rfl⟩:∃ r',r = r' + 1:=⟨r - 1,by omega⟩
  rw [Nat.add_sub_cancel] at *
  obtain ⟨z0,hz0⟩:∃ z:ℤ,OMA.S_oeis_a362727.a (n * p^(r' + 1)) - OMA.S_oeis_a362727.a (n * p^r') = (z:ℚ):=by
    obtain ⟨z1,h1⟩:=hint (n * p^(r' + 1)) (n * p^(r' + 1))
    obtain ⟨z2,h2⟩:=hint (n * p^r') (n * p^r')
    exact ⟨z1 - z2,by rw [ha,ha,h1,h2]; push_cast; ring⟩
  obtain ⟨n',hn'⟩:p^padicValNat p n ∣ n:=pow_padicValNat_dvd
  set v:=padicValNat p n with hvdef
  set M:=n * p^r' with hMdef
  have hNM:n * p^(r' + 1) = p * M:=by rw [hMdef,pow_succ]; ring
  have hMt:M = p^(v + r') * n':=by rw [hMdef,hn',pow_add]; ring
  have hpN:p^(v + r' + 1) ∣ p * M:=⟨n',by rw [hMt,pow_succ]; ring⟩
  have hs:=hsplit _ hL0 p M hp.pos
  simp only [PowerSeries.coeff_mk] at hs
  have hp3:∃ u w:ℤ,¬ (p:ℤ) ∣ w ∧ OMA.S_oeis_a362727.a (n * p^(r' + 1)) - OMA.S_oeis_a362727.a M =
      (p:ℚ)^(3 * (r' + 1)) * u / w:=by
    rw [ha,ha,hNM,hs]
    apply pdiv_sum hp
    intro j hj
    rw [Finset.mem_Icc] at hj
    obtain ⟨e,j',hj',hjeq⟩:=Nat.exists_eq_pow_mul_and_not_dvd (by omega:j ≠ 0) p hp.one_lt.ne'
    have hg:=hbound' (p * M) (v + r' + 1) e (by omega) hpN j ⟨j',hjeq⟩
    by_cases he:v + r' ≤ e
    · obtain ⟨w, hw⟩ := hint M (M - j)
      rw [hw]
      apply pdiv_int_mul
      exact pdiv_lower (by omega) hg
    · obtain ⟨z, hz⟩ := k_coeff hint M (M - j)
      have hpow:(p:ℚ)^(v + r') = (p:ℚ)^e * (p:ℚ)^(v + r' - e):=by
        rw [← pow_add]; congr 1; omega
      have hwnd:¬ (p:ℤ) ∣ (p:ℤ)^(v + r' - e) * (n':ℤ) - (j':ℤ):=by
        intro hd
        have h1:(p:ℤ) ∣ (p:ℤ)^(v + r' - e) * (n':ℤ) :=
          Dvd.dvd.mul_right (dvd_pow_self (p:ℤ) (by omega)) _
        have h2:(p:ℤ) ∣ (j':ℤ):=by
          have:=dvd_sub h1 hd
          simpa using this
        exact hj' (Int.natCast_dvd_natCast.mp h2)
      apply pdiv_prod hp (e:=e) (c:=v + r' - e) (s:=(n':ℤ) * z) hwnd _ hg (by omega)
      have hcast:((M - j:ℕ):ℚ) = (p:ℚ)^e * (((p:ℤ)^(v + r' - e) * (n':ℤ) - (j':ℤ):ℤ):ℚ):=by
        rw [Nat.cast_sub hj.2,hMt,hjeq]; push_cast; rw [hpow]; ring
      rw [← hcast,hz,show e + (v + r' - e) = v + r' by omega,hMt]; push_cast; ring
  obtain ⟨w,hw⟩:=int_of_pdiv hp z0 hz0 hp3
  exact ⟨w,by rw [hw]⟩
end A727C3
namespace A727E
open Finset
theorem term_alt {p : ℕ} [Fact p.Prime] (hp2 : p % 2 = 1) (a s q r : ℕ) (hs : s + 2 ≤ p) (hr : r < p) :
    (-1 : ZMod p) ^ (p*q+r) * ((p*a+s).choose (p*q+r) : ZMod p) *
        ((2 * (p*a+s+1) - (p*q+r) - 1).choose ((p*a+s+1) - (p*q+r)):ZMod p)^2
      = ((-1 : ZMod p) ^ q * (a.choose q : ZMod p) * ((2 * a - q).choose (a - q) : ZMod p) ^ 2) *
        ((-1:ZMod p)^r * (s.choose r:ZMod p) * ((2 * (s+1) - r - 1).choose ((s+1) - r):ZMod p)^2):=by
  have hp:0 < p:=(Fact.out:p.Prime).pos
  rw [A727B.lucas_split a s q r (by omega) hr]
  have hsign:(-1:ZMod p)^(p*q+r) = (-1:ZMod p)^q * (-1:ZMod p)^r:=by
    rw [pow_add,pow_mul]
    have:(-1:ZMod p)^p = -1:=Odd.neg_one_pow (Nat.odd_iff.mpr hp2)
    rw [this]
  rw [hsign]
  by_cases hrs:s < r
  · rw [Nat.choose_eq_zero_of_lt hrs]; ring
  rw [not_lt] at hrs
  by_cases hqa:a < q
  · rw [Nat.choose_eq_zero_of_lt hqa]; ring
  rw [not_lt] at hqa
  obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le hqa
  have m1:p * (q + d) = p * q + p * d:=by ring
  have e1:p * (q + d) + s + 1 - (p * q + r) = p * d + (s + 1 - r):=by rw [m1]; omega
  have e3:2 * (q + d) - q = q + 2 * d:=by omega
  have e4:q + d - q = d:=by omega
  have e5:2 * (s + 1) - r - 1 = 2 * s + 1 - r:=by omega
  rw [e1,e3,e4,e5]
  by_cases hlt:2 * s + 1 - r < p
  · have m2 : p * (q + 2 * d) = p * q + 2 * (p * d) := by ring
    have e2:2 * (p * (q + d) + s + 1) - (p * q + r) - 1 = p * (q + 2 * d) + (2 * s + 1 - r):=by
      rw [m1,m2]; omega
    rw [e2,A727B.lucas_split (q + 2 * d) (2 * s + 1 - r) d (s + 1 - r) hlt (by omega)]
    ring
  · rw [not_lt] at hlt
    have m2:p * (q + 2 * d + 1) = p * q + 2 * (p * d) + p:=by ring
    have e2:2 * (p * (q + d) + s + 1) - (p * q + r) - 1 = p * (q + 2 * d + 1) + (2 * s + 1 - r - p):=by
      rw [m1,m2]; omega
    rw [e2,A727B.lucas_split (q + 2 * d + 1) (2 * s + 1 - r - p) d (s + 1 - r) (by omega) (by omega),
      Nat.choose_eq_zero_of_lt (by omega:2 * s + 1 - r - p < s + 1 - r)]
    have h3:((2 * s + 1 - r).choose (s + 1 - r):ZMod p) = 0:=by
      rw [A727B.lucas (2 * s + 1 - r) (s + 1 - r),Nat.mod_eq_sub_mod hlt,
        Nat.mod_eq_of_lt (by omega:2 * s + 1 - r - p < p),
        Nat.mod_eq_of_lt (by omega:s + 1 - r < p),Nat.choose_eq_zero_of_lt (by omega:2 * s + 1 - r - p < s + 1 - r)]
      simp
    rw [h3]; ring
theorem lucas_alt {p : ℕ} [Fact p.Prime] (hp7 : 7 ≤ p) (A : ℕ → ℤ) (hA : ∀ k, A k = (∑ i ∈ Finset.range k, (-1 : ℤ) ^ i * (((k) - 1).choose i : ℤ) * ((2 * (k) - i - 1).choose ((k) - i) : ℤ) ^ 2)) :
    ∃ F:ℕ → ZMod p,∀ a s,s + 2 ≤ p → ((A (p*a+s+1):ℤ):ZMod p) = F a * ((A (s+1):ℤ):ZMod p):=by
  have hp:0 < p:=(Fact.out:p.Prime).pos
  have hp2:p % 2 = 1:=A727B.p_odd hp7
  refine ⟨fun a => ∑ q ∈ range (a+1),(-1:ZMod p)^q * (a.choose q:ZMod p) * ((2 * a - q).choose (a - q):ZMod p)^2,?_⟩
  intro a s hs
  rw [hA,hA]
  push_cast
  have ext1 : ∑ i ∈ range (p*a+s+1), (-1 : ZMod p) ^ i * ((p*a+s).choose i : ZMod p) *
        ((2 * (p*a+s+1) - i - 1).choose ((p*a+s+1) - i):ZMod p)^2
      = ∑ i ∈ range (p*(a+1)), (-1 : ZMod p) ^ i * ((p*a+s).choose i : ZMod p) *
        ((2 * (p*a+s+1) - i - 1).choose ((p*a+s+1) - i):ZMod p)^2:=by
    apply Finset.sum_subset
    · intro k hk
      simp only [mem_range] at hk ⊢
      have:p*(a+1) = p*a+p:=by ring
      omega
    · intro k _ hk'
      simp only [mem_range] at hk'
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
  have ext2 : ∑ r ∈ range (s+1), (-1 : ZMod p) ^ r * (s.choose r : ZMod p) *
        ((2 * (s+1) - r - 1).choose ((s+1) - r):ZMod p)^2
      = ∑ r ∈ range p, (-1 : ZMod p) ^ r * (s.choose r : ZMod p) *
        ((2 * (s+1) - r - 1).choose ((s+1) - r):ZMod p)^2:=by
    apply Finset.sum_subset
    · intro k hk
      simp only [mem_range] at hk ⊢
      omega
    · intro k _ hk'
      simp only [mem_range] at hk'
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
  rw [ext1,ext2,A727B.block_sum,Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro r hr
  exact term_alt hp2 a s q r hs (mem_range.1 hr)
end A727E
namespace A727F
open PowerSeries Finset
theorem bridge (A : ℕ → ℤ) (hA : ∀ k, A k = (∑ i ∈ Finset.range k, (-1 : ℤ) ^ i * (((k) - 1).choose i : ℤ) * ((2 * (k) - i - 1).choose ((k) - i) : ℤ) ^ 2)) (m : ℕ) :
    OMA.S_oeis_a362727.a m = PowerSeries.coeff m (((PowerSeries.exp ℚ).subst (PowerSeries.mk (fun i => if i % 2 = 1 then 2 * ((A (i - 1 + 1):ℤ):ℚ) / (i:ℚ) else 0)))^m):=by
  set S:=PowerSeries.mk (fun i => if i % 2 = 1 then 2 * ((A (i - 1 + 1):ℤ):ℚ) / (i:ℚ) else 0) with hS
  have hS0:constantCoeff S = 0:=by
    rw [hS,← coeff_zero_eq_constantCoeff_apply,coeff_mk]; simp
  have hSeq : (PowerSeries.mk fun k => if Odd k then 2 * (∑ i ∈ Finset.range k, (-1 : ℚ) ^ i * (k - 1).choose i *
      ((2 * k - i - 1).choose (k - i):ℚ)^2) / k else 0) = S:=by
    rw [hS]
    ext k
    rw [coeff_mk,coeff_mk]
    by_cases hk:k % 2 = 1
    · have hk' : Odd k := Nat.odd_iff.mpr hk
      rw [if_pos hk',if_pos hk,Nat.sub_add_cancel (by omega:1 ≤ k),hA]
      push_cast
      ring
    · have hk' : ¬ Odd k := fun h => hk (Nat.odd_iff.mp h)
      rw [if_neg hk',if_neg hk]
  unfold OMA.S_oeis_a362727.a
  rw [hSeq,← A727A.formalExp_C_nat_mul hS0 m,A727A.exp_coeff_sum (by simp [hS0])]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_pow,← map_pow,coeff_C_mul]
  ring
end A727F
namespace A727D
variable {A:ℕ → ℤ}
theorem gauss_of_H1
    (h1 : ∀ p : ℕ, p.Prime → 3 ≤ p → ∀ m s : ℕ, 0 < m → 0 < s →
      (p:ℤ)^(if 7 ≤ p then 3 * s else s) ∣ A (m * p^s) - A (m * p^(s - 1))) :
    ∀ q : ℕ, q.Prime → 3 ≤ q → ∀ m s : ℕ, 0 < m → 0 < s →
      (q:ℤ)^s ∣ A (m * q^s - 1 + 1) - A (m * q^(s - 1) - 1 + 1):=by
  intro q hq hq3 m s hm hs
  have p1:0 < m * q^s:=Nat.mul_pos hm (pow_pos hq.pos _)
  have p2:0 < m * q^(s - 1):=Nat.mul_pos hm (pow_pos hq.pos _)
  rw [Nat.sub_add_cancel p1,Nat.sub_add_cancel p2]
  refine dvd_trans (pow_dvd_pow (q:ℤ) ?_) (h1 q hq hq3 m s hm hs)
  split_ifs <;> omega
theorem seed_of_H1
    (h1 : ∀ p : ℕ, p.Prime → 3 ≤ p → ∀ m s : ℕ, 0 < m → 0 < s →
      (p:ℤ)^(if 7 ≤ p then 3 * s else s) ∣ A (m * p^s) - A (m * p^(s - 1)))
    (p:ℕ) (hp:p.Prime) (hp7:7 ≤ p) :
    ∀ m s : ℕ, 0 < m → 0 < s →
      (p:ℤ)^(3 * s) ∣ A (m * p^s - 1 + 1) - A (m * p^(s - 1) - 1 + 1):=by
  intro m s hm hs
  have p1:0 < m * p^s:=Nat.mul_pos hm (pow_pos hp.pos _)
  have p2:0 < m * p^(s - 1):=Nat.mul_pos hm (pow_pos hp.pos _)
  rw [Nat.sub_add_cancel p1,Nat.sub_add_cancel p2]
  have:=h1 p hp (by omega) m s hm hs
  rwa [if_pos hp7] at this
theorem S_of_H2 (p : ℕ) [Fact p.Prime]
    (h2:(∑ s ∈ Finset.Ico 1 p,((A s * A (p - s):ℤ):ZMod p) * ((s:ZMod p)^2)⁻¹) = 0) :
    (∑ s ∈ Finset.Ico 1 p,((A (s - 1 + 1) * A (p - s - 1 + 1):ℤ):ZMod p) / ((s:ZMod p)^2)) = 0:=by
  rw [← h2]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finset.mem_Ico] at hs
  rw [Nat.sub_add_cancel hs.1,Nat.sub_add_cancel (by omega:1 ≤ p - s),div_eq_mul_inv]
end A727D
namespace OMA.R_oeis_a362727_R1
def H1:Prop :=
  ∀ p : ℕ, p.Prime → 3 ≤ p → ∀ m s : ℕ, 0 < m → 0 < s →
    (p : ℤ) ^ (if 7 ≤ p then 3 * s else s) ∣
      (∑ i ∈ Finset.range (m * p^s),(-1:ℤ)^i * (((m * p^s) - 1).choose i:ℤ) * ((2 * (m * p^s) - i - 1).choose ((m * p^s) - i):ℤ)^2) - (∑ i ∈ Finset.range (m * p^(s - 1)),(-1:ℤ)^i * (((m * p^(s - 1)) - 1).choose i:ℤ) * ((2 * (m * p^(s - 1)) - i - 1).choose ((m * p^(s - 1)) - i):ℤ)^2)
def H2:Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p →
    (∑ s ∈ Finset.Ico 1 p,(((∑ i ∈ Finset.range s,(-1:ℤ)^i * (((s) - 1).choose i:ℤ) * ((2 * (s) - i - 1).choose ((s) - i):ℤ)^2) * (∑ i ∈ Finset.range (p - s),(-1:ℤ)^i * (((p - s) - 1).choose i:ℤ) * ((2 * (p - s) - i - 1).choose ((p - s) - i):ℤ)^2):ℤ):ZMod p) * ((s:ZMod p)^2)⁻¹) = 0
def H3:Prop :=
  ∀ p n r : ℕ, p.Prime → 7 ≤ p → 0 < n → 2 * padicValNat p n + 2 ≤ r →
    ∃ z:ℤ,OMA.S_oeis_a362727.a (n * p^r) - OMA.S_oeis_a362727.a (n * p^(r - 1)) = (p:ℚ)^(3 * r) * z
theorem main:H1 → H2 → H3 → type_of% @OMA.S_oeis_a362727.main:=by
  intro h1 h2 h3
  unfold H1 at h1
  unfold H2 at h2
  unfold H3 at h3
  intro p hp hp7 n r hn hr
  by_cases hrv:r ≤ 2 * padicValNat p n + 1
  · obtain ⟨A, hA⟩ : ∃ A : ℕ → ℤ, ∀ k, A k = (∑ i ∈ Finset.range k, (-1 : ℤ) ^ i * (((k) - 1).choose i : ℤ) * ((2 * (k) - i - 1).choose ((k) - i) : ℤ) ^ 2) := ⟨_, fun k => rfl⟩
    have h1A : ∀ p : ℕ, p.Prime → 3 ≤ p → ∀ m s : ℕ, 0 < m → 0 < s →
        (p:ℤ)^(if 7 ≤ p then 3 * s else s) ∣ A (m * p^s) - A (m * p^(s - 1)):=by
      intro p hp hp3 m s hm hs
      rw [hA,hA]
      exact h1 p hp hp3 m s hm hs
    have:Fact p.Prime:=⟨hp⟩
    have h2A:(∑ s ∈ Finset.Ico 1 p,((A s * A (p - s):ℤ):ZMod p) * ((s:ZMod p)^2)⁻¹) = 0:=by
      simp only [hA]
      exact h2 p hp hp7
    have hint:=A727A.integral (c:=fun k => A (k + 1)) (A727D.gauss_of_H1 h1A)
    have hseed:=A727D.seed_of_H1 h1A p hp hp7
    have hS:=A727D.S_of_H2 p h2A
    have hLuc:=A727E.lucas_alt hp7 A hA
    have hquad:=fun h => A727B.quad (c:=fun k => A (k + 1)) p hp hp7 hS hLuc h
    have hbd:=fun N t e ht hN j hj => A727C2.bound' (c:=fun k => A (k + 1)) p hp hp7 hseed hquad N t e ht hN j hj
    exact A727C3.level (c := fun k => A (k + 1)) p hp hp7 (A727F.bridge A hA) hint
      (fun L hL q M hq => A727C1.split L hL q M hq) hbd n r hn hr hrv
  · exact h3 p n r hp hp7 hn (by omega)
end OMA.R_oeis_a362727_R1
namespace A727H3B
open PowerSeries Finset
variable {g:ℕ → ℤ}
section Val
variable {p:ℕ} [Fact p.Prime]
theorem vdiv_nat {x : ℚ} {k : ℤ} (hx : x = 0 ∨ k ≤ padicValRat p x) (j : ℕ) (hj : j ≠ 0) :
    x / (j:ℚ) = 0 ∨ k - (padicValNat p j:ℤ) ≤ padicValRat p (x / (j:ℚ)):=by
  by_cases hx0:x = 0
  · left; rw [hx0,zero_div]
  · right
    have hj':(j:ℚ) ≠ 0:=by exact_mod_cast hj
    rw [padicValRat.div hx0 hj',padicValRat.of_nat]
    rcases hx with h | h
    · exact absurd h hx0
    · linarith
theorem valGE_of_pdiv {x : ℚ} {k : ℕ} (hx : ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ x = (p : ℚ) ^ k * u / v) :
    x = 0 ∨ (k:ℤ) ≤ padicValRat p x:=by
  obtain ⟨u,v,hv,rfl⟩:=hx
  by_cases hu:(u:ℚ) = 0
  · left; rw [hu]; simp
  have hv0:(v:ℚ) ≠ 0:=by
    intro h0; apply hv; rw [Int.cast_eq_zero.mp h0]; exact dvd_zero _
  right
  have hp:=Fact.out (p:=p.Prime)
  have hp0:(p:ℚ) ≠ 0:=by exact_mod_cast hp.ne_zero
  rw [padicValRat.div (mul_ne_zero (pow_ne_zero _ hp0) hu) hv0,padicValRat.mul (pow_ne_zero _ hp0) hu,
    ← Nat.cast_pow,padicValRat.of_nat,padicValNat.prime_pow,padicValRat.of_int,padicValRat.of_int]
  have:padicValInt p v = 0:=padicValInt.eq_zero_of_not_dvd hv
  rw [this]
  push_cast
  have:(0:ℤ) ≤ (padicValInt p u:ℤ):=Int.natCast_nonneg _
  linarith
theorem pdiv_of_valGE {x : ℚ} {k : ℕ} (hx : x = 0 ∨ (k : ℤ) ≤ padicValRat p x) :
    ∃ u v:ℤ,¬ (p:ℤ) ∣ v ∧ x = (p:ℚ)^k * u / v:=by
  have hp:=Fact.out (p:=p.Prime)
  have hp0:(p:ℚ) ≠ 0:=by exact_mod_cast hp.ne_zero
  by_cases hx0:x = 0
  · exact ⟨0,1,(Nat.prime_iff_prime_int.mp hp).not_dvd_one,by simp [hx0]⟩
  set y:=x / (p:ℚ)^k with hy
  have hyv:y = 0 ∨ (0:ℤ) ≤ padicValRat p y:=by
    right
    rw [hy,padicValRat.div hx0 (pow_ne_zero _ hp0),← Nat.cast_pow,padicValRat.of_nat,padicValNat.prime_pow]
    rcases hx with h | h
    · exact absurd h hx0
    · linarith
  have hd:=A727A.local_den hyv
  refine ⟨y.num,y.den,?_,?_⟩
  · intro h; exact hd (Int.natCast_dvd_natCast.mp h)
  · rw [mul_div_assoc, Int.cast_natCast, Rat.num_div_den, hy]
    field_simp
end Val
section Engine
variable {p:ℕ} [Fact p.Prime]
theorem engine (μ : ℕ → ℕ → ℕ → ℚ) (Dc : ℕ → ℕ → ℚ)
    (hD:∀ e k,Dc e k = 0 ∨ (0:ℤ) ≤ padicValRat p (Dc e k))
    (hrec : ∀ r, 1 ≤ r → ∀ d j, μ (r + 1) d j = (p : ℚ) ^ d * ∑ i ∈ range (d + 1), (d.choose i : ℚ) *
        ∑ k ∈ range (p * j + 1),Dc (d - i) (p * j - k) * μ r i k)
    (h0:∀ r j,1 ≤ r → μ r 0 j = 0)
    (h1:∀ r j,1 ≤ r → μ r 1 j = 0 ∨ 3 * (r:ℤ) ≤ padicValRat p (μ r 1 j))
    (h2:∀ r j,1 ≤ r → μ r 2 j = 0 ∨ 3 * (r:ℤ) ≤ padicValRat p (μ r 2 j))
    (hb:∀ d j,3 ≤ d → μ 1 d j = 0 ∨ (d:ℤ) ≤ padicValRat p (μ 1 d j)) :
    ∀ r,1 ≤ r → ∀ d j,3 ≤ d → μ r d j = 0 ∨ 3 * (r:ℤ) + d - 3 ≤ padicValRat p (μ r d j):=by
  intro r hr
  induction r,hr using Nat.le_induction with
  | base =>
    intro d j hd
    exact A727A.valGE_mono (by push_cast; omega) (hb d j hd)
  | succ r hr ih =>
    intro d j hd
    rw [hrec r hr d j]
    have hsum : (∑ i ∈ range (d + 1), (d.choose i : ℚ) *
        ∑ k ∈ range (p * j + 1),Dc (d - i) (p * j - k) * μ r i k) = 0 ∨
        3 * (r:ℤ) ≤ padicValRat p (∑ i ∈ range (d + 1),(d.choose i:ℚ) *
        ∑ k ∈ range (p * j + 1),Dc (d - i) (p * j - k) * μ r i k):=by
      apply A727A.valGE_sum
      intro i _
      have hin : (∑ k ∈ range (p * j + 1), Dc (d - i) (p * j - k) * μ r i k) = 0 ∨
          3 * (r:ℤ) ≤ padicValRat p (∑ k ∈ range (p * j + 1),Dc (d - i) (p * j - k) * μ r i k):=by
        apply A727A.valGE_sum
        intro k _
        have hm:μ r i k = 0 ∨ 3 * (r:ℤ) ≤ padicValRat p (μ r i k):=by
          rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i by omega) with h | h | h | h
          · left; subst h; exact h0 r k hr
          · subst h; exact h1 r k hr
          · subst h; exact h2 r k hr
          · exact A727A.valGE_mono (by omega) (ih i k h)
        exact A727A.valGE_mono (by simp) (A727A.valGE_mul (hD _ _) hm)
      exact A727A.valGE_mono (by simp) (A727A.valGE_mul (A727A.valGE_nat (p:=p) (d.choose i)) hin)
    exact A727A.valGE_mono (by push_cast; omega) (A727A.valGE_mul (A727A.valGE_p_pow (p:=p) d) hsum)
end Engine
section Series
variable {p:ℕ} [Fact p.Prime]
theorem T_one (T : ℕ → PowerSeries ℚ)
    (hT : ∀ q i, coeff i (T q) = (q : ℚ) * ((g i : ℚ) / (i : ℚ)) -
      if q ∣ i then (g (i / q):ℚ) / ((i / q:ℕ):ℚ) else 0):T 1 = 0:=by
  ext i
  rw [hT]
  simp
theorem T_rec (T : ℕ → PowerSeries ℚ)
    (hT : ∀ q i, coeff i (T q) = (q : ℚ) * ((g i : ℚ) / (i : ℚ)) -
      if q ∣ i then (g (i / q):ℚ) / ((i / q:ℕ):ℚ) else 0)
    (D : PowerSeries ℚ) (hD : ∀ i, coeff i D = if p ∣ i then (g i : ℚ) / (i : ℚ) -
      (g (i / p):ℚ) / ((i / p:ℕ):ℚ) / (p:ℚ) else (g i:ℚ) / (i:ℚ))
    (r:ℕ) (hne:p^r ≠ 0) :
    T (p^(r + 1)) = C (p:ℚ) * (T (p^r) + PowerSeries.expand (p^r) hne D):=by
  have hp:=Fact.out (p:=p.Prime)
  have hp0:(p:ℚ) ≠ 0:=by exact_mod_cast hp.ne_zero
  have hpr:0 < p^r:=pow_pos hp.pos r
  ext i
  rw [coeff_C_mul,map_add,hT,hT,coeff_expand]
  by_cases h1:p^r ∣ i
  · obtain ⟨k, rfl⟩ := h1
    rw [if_pos (dvd_mul_right _ _),if_pos (dvd_mul_right _ _),Nat.mul_div_cancel_left k hpr,hD k]
    by_cases h2:p ∣ k
    · obtain ⟨m, rfl⟩ := h2
      have e1:p^r * (p * m) = p^(r + 1) * m:=by ring
      rw [if_pos (show p^(r + 1) ∣ p^r * (p * m) from ⟨m,e1⟩),if_pos (dvd_mul_right _ _),e1,
        Nat.mul_div_cancel_left m (pow_pos hp.pos (r + 1)),Nat.mul_div_cancel_left m hp.pos]
      generalize ((g (p^(r + 1) * m):ℚ) / ((p^(r + 1) * m:ℕ):ℚ)) = A
      generalize ((g (p * m):ℚ) / ((p * m:ℕ):ℚ)) = B
      generalize ((g m:ℚ) / ((m:ℕ):ℚ)) = Cm
      push_cast
      field_simp
      ring
    · have h3:¬ p^(r + 1) ∣ p^r * k:=by
        intro h; apply h2; rw [pow_succ] at h; exact (Nat.mul_dvd_mul_iff_left hpr).mp h
      rw [if_neg h3,if_neg h2]
      push_cast
      ring
  · have h3 : ¬ p ^ (r + 1) ∣ i := fun h => h1 (dvd_trans (pow_dvd_pow p (Nat.le_succ r)) h)
    rw [if_neg h1,if_neg h3,if_neg h1]
    push_cast
    ring
theorem R_rec (T : ℕ → PowerSeries ℚ)
    (hT : ∀ q i, coeff i (T q) = (q : ℚ) * ((g i : ℚ) / (i : ℚ)) -
      if q ∣ i then (g (i / q):ℚ) / ((i / q:ℕ):ℚ) else 0)
    (D : PowerSeries ℚ) (hD : ∀ i, coeff i D = if p ∣ i then (g i : ℚ) / (i : ℚ) -
      (g (i / p):ℚ) / ((i / p:ℕ):ℚ) / (p:ℚ) else (g i:ℚ) / (i:ℚ))
    (r d j:ℕ) :
    coeff (p ^ (r + 1) * j) (T (p ^ (r + 1)) ^ d) = (p : ℚ) ^ d * ∑ i ∈ range (d + 1), (d.choose i : ℚ) *
      ∑ k ∈ range (p * j + 1),coeff (p * j - k) (D^(d - i)) * coeff (p^r * k) (T (p^r)^i):=by
  have hp:=Fact.out (p:=p.Prime)
  have hpr:0 < p^r:=pow_pos hp.pos r
  rw [T_rec T hT D hD r hpr.ne',mul_pow,← map_pow,coeff_C_mul,add_pow,map_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  have e:T (p^r)^i * (PowerSeries.expand (p^r) hpr.ne' D)^(d - i) * ((d.choose i:ℕ):PowerSeries ℚ) =
      C ((d.choose i:ℕ):ℚ) * (PowerSeries.expand (p^r) hpr.ne' (D^(d - i)) * T (p^r)^i):=by
    rw [map_pow,map_natCast]; ring
  rw [e,coeff_C_mul,show p^(r + 1) * j = p^r * (p * j) by ring,A727C1.coeff_expand_mul_conv _ _ hpr (p * j)]
theorem mu_rec (T : ℕ → PowerSeries ℚ)
    (hT : ∀ q i, coeff i (T q) = (q : ℚ) * ((g i : ℚ) / (i : ℚ)) -
      if q ∣ i then (g (i / q):ℚ) / ((i / q:ℕ):ℚ) else 0)
    (D : PowerSeries ℚ) (hD : ∀ i, coeff i D = if p ∣ i then (g i : ℚ) / (i : ℚ) -
      (g (i / p):ℚ) / ((i / p:ℕ):ℚ) / (p:ℚ) else (g i:ℚ) / (i:ℚ))
    (r:ℕ) (hr:1 ≤ r) (d j:ℕ) :
    coeff (p^(r + 1) * j) (T (p^(r + 1))^d) - coeff (p^(r + 1 - 1) * j) (T (p^(r + 1 - 1))^d) =
      (p:ℚ)^d * ∑ i ∈ range (d + 1),(d.choose i:ℚ) *
      ∑ k ∈ range (p * j + 1), coeff (p * j - k) (D ^ (d - i)) *
        (coeff (p^r * k) (T (p^r)^i) - coeff (p^(r - 1) * k) (T (p^(r - 1))^i)):=by
  obtain ⟨s,rfl⟩:∃ s,r = s + 1:=⟨r - 1,by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [R_rec T hT D hD (s + 1),R_rec T hT D hD s,← mul_sub,← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [← mul_sub,← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro k _
  ring
end Series
section Bounds
variable {p:ℕ} [Fact p.Prime]
theorem seed1 (hs : ∀ m s : ℕ, 0 < m → 0 < s →
      (p:ℤ)^(3 * s) ∣ (g (m * p^s):ℤ) - (g (m * p^(s - 1)):ℤ))
    (m:ℕ) (hm:m ≠ 0) :
    ((g (p * m) : ℚ) - (g m : ℚ)) = 0 ∨
      3 * ((padicValNat p m:ℤ) + 1) ≤ padicValRat p ((g (p * m):ℚ) - (g m:ℚ)):=by
  obtain ⟨m0,hm0⟩:p^(padicValNat p m) ∣ m:=pow_padicValNat_dvd
  have hm0pos:0 < m0:=by
    rcases Nat.eq_zero_or_pos m0 with h | h
    · rw [h,mul_zero] at hm0; exact absurd hm0 hm
    · exact h
  have h:=hs m0 (padicValNat p m + 1) hm0pos (by omega)
  have e1 : m0 * p ^ (padicValNat p m + 1) = p * m := by conv_rhs => rw [hm0]
                                                         ring
  have e2:m0 * p^(padicValNat p m + 1 - 1) = m:=by
    rw [Nat.add_sub_cancel]
    conv_rhs => rw [hm0]
    ring
  rw [e1,e2] at h
  obtain ⟨w,hw⟩:=h
  have hwq:=congrArg (Int.cast:ℤ → ℚ) hw
  push_cast at hwq
  rw [hwq]
  have ht:=A727A.valGE_mul (A727A.valGE_p_pow (p:=p) (3 * (padicValNat p m + 1))) (A727A.valGE_int (p:=p) w)
  exact A727A.valGE_mono (by push_cast; omega) ht
theorem vp_mul_p (m:ℕ) (hm:m ≠ 0):padicValNat p (p * m) = padicValNat p m + 1:=by
  have hp:=Fact.out (p:=p.Prime)
  rw [padicValNat.mul hp.ne_zero hm,padicValNat_self]; ring
theorem D_int (D : PowerSeries ℚ) (hD : ∀ i, coeff i D = if p ∣ i then (g i : ℚ) / (i : ℚ) -
      (g (i / p):ℚ) / ((i / p:ℕ):ℚ) / (p:ℚ) else (g i:ℚ) / (i:ℚ))
    (hs : ∀ m s : ℕ, 0 < m → 0 < s →
      (p:ℤ)^(3 * s) ∣ (g (m * p^s):ℤ) - (g (m * p^(s - 1)):ℤ))
    (i:ℕ):coeff i D = 0 ∨ (0:ℤ) ≤ padicValRat p (coeff i D):=by
  have hp:=Fact.out (p:=p.Prime)
  have hp0:(p:ℚ) ≠ 0:=by exact_mod_cast hp.ne_zero
  rw [hD]
  by_cases h:p ∣ i
  · rw [if_pos h]
    obtain ⟨m,rfl⟩:=h
    rcases eq_or_ne m 0 with rfl | hm
    · left; simp
    rw [Nat.mul_div_cancel_left m hp.pos]
    have hm':(m:ℚ) ≠ 0:=by exact_mod_cast hm
    have e:(g (p * m):ℚ) / ((p * m:ℕ):ℚ) - (g m:ℚ) / (m:ℚ) / (p:ℚ) =
        ((g (p * m):ℚ) - (g m:ℚ)) / ((p * m:ℕ):ℚ):=by
      push_cast; field_simp
    rw [e]
    have:=vdiv_nat (seed1 hs m hm) (p * m) (Nat.mul_ne_zero hp.ne_zero hm)
    rw [vp_mul_p m hm] at this
    exact A727A.valGE_mono (by omega) this
  · rw [if_neg h]
    have hi:i ≠ 0:=by rintro rfl; exact h (dvd_zero p)
    have:=vdiv_nat (A727A.valGE_int (p:=p) (g i)) i hi
    rw [padicValNat.eq_zero_of_not_dvd h] at this
    simpa using this
theorem Tp_dvd (T : ℕ → PowerSeries ℚ)
    (hT : ∀ q i, coeff i (T q) = (q : ℚ) * ((g i : ℚ) / (i : ℚ)) -
      if q ∣ i then (g (i / q):ℚ) / ((i / q:ℕ):ℚ) else 0)
    (hs : ∀ m s : ℕ, 0 < m → 0 < s →
      (p:ℤ)^(3 * s) ∣ (g (m * p^s):ℤ) - (g (m * p^(s - 1)):ℤ))
    (i:ℕ) (hi:p ∣ i):coeff i (T p) = 0 ∨ (3:ℤ) ≤ padicValRat p (coeff i (T p)):=by
  have hp:=Fact.out (p:=p.Prime)
  have hp0:(p:ℚ) ≠ 0:=by exact_mod_cast hp.ne_zero
  rw [hT,if_pos hi]
  obtain ⟨m,rfl⟩:=hi
  rcases eq_or_ne m 0 with rfl | hm
  · left; simp
  rw [Nat.mul_div_cancel_left m hp.pos]
  have hm':(m:ℚ) ≠ 0:=by exact_mod_cast hm
  have e:(p:ℚ) * ((g (p * m):ℚ) / ((p * m:ℕ):ℚ)) - (g m:ℚ) / (m:ℚ) =
      ((g (p * m):ℚ) - (g m:ℚ)) / (m:ℚ):=by
    push_cast; field_simp
  rw [e]
  have:=vdiv_nat (seed1 hs m hm) m hm
  exact A727A.valGE_mono (by omega) this
theorem Tp_all (T : ℕ → PowerSeries ℚ)
    (hT : ∀ q i, coeff i (T q) = (q : ℚ) * ((g i : ℚ) / (i : ℚ)) -
      if q ∣ i then (g (i / q):ℚ) / ((i / q:ℕ):ℚ) else 0)
    (hs : ∀ m s : ℕ, 0 < m → 0 < s →
      (p:ℤ)^(3 * s) ∣ (g (m * p^s):ℤ) - (g (m * p^(s - 1)):ℤ))
    (i:ℕ):coeff i (T p) = 0 ∨ (1:ℤ) ≤ padicValRat p (coeff i (T p)):=by
  by_cases h:p ∣ i
  · exact A727A.valGE_mono (by norm_num) (Tp_dvd T hT hs i h)
  · rw [hT, if_neg h, sub_zero]
    have hi:i ≠ 0:=by rintro rfl; exact h (dvd_zero p)
    have h2:=vdiv_nat (A727A.valGE_int (p:=p) (g i)) i hi
    rw [padicValNat.eq_zero_of_not_dvd h] at h2
    have h3:=A727A.valGE_mul (A727A.valGE_p_pow (p:=p) 1) h2
    rw [pow_one] at h3
    exact A727A.valGE_mono (by norm_num) h3
theorem mu_zero (T : ℕ → PowerSeries ℚ) (r j : ℕ) :
    coeff (p^r * j) (T (p^r)^0) - coeff (p^(r - 1) * j) (T (p^(r - 1))^0) = 0:=by
  have hp:=Fact.out (p:=p.Prime)
  rcases eq_or_ne j 0 with rfl | hj
  · simp
  · simp [coeff_one,hj,hp.ne_zero]
theorem mu_one (T : ℕ → PowerSeries ℚ)
    (hT : ∀ q i, coeff i (T q) = (q : ℚ) * ((g i : ℚ) / (i : ℚ)) -
      if q ∣ i then (g (i / q):ℚ) / ((i / q:ℕ):ℚ) else 0)
    (hs : ∀ m s : ℕ, 0 < m → 0 < s →
      (p:ℤ)^(3 * s) ∣ (g (m * p^s):ℤ) - (g (m * p^(s - 1)):ℤ))
    (r j:ℕ) (hr:1 ≤ r) :
    (coeff (p ^ r * j) (T (p ^ r) ^ 1) - coeff (p ^ (r - 1) * j) (T (p ^ (r - 1)) ^ 1)) = 0 ∨
      3 * (r:ℤ) ≤ padicValRat p (coeff (p^r * j) (T (p^r)^1) - coeff (p^(r - 1) * j) (T (p^(r - 1))^1)):=by
  have hp:=Fact.out (p:=p.Prime)
  have hp0:(p:ℚ) ≠ 0:=by exact_mod_cast hp.ne_zero
  obtain ⟨s,rfl⟩:∃ s,r = s + 1:=⟨r - 1,by omega⟩
  simp only [Nat.add_sub_cancel,pow_one]
  rcases eq_or_ne j 0 with rfl | hj
  · left; simp [hT]
  rw [hT,hT,if_pos (dvd_mul_right _ _),if_pos (dvd_mul_right _ _),
    Nat.mul_div_cancel_left j (pow_pos hp.pos _),Nat.mul_div_cancel_left j (pow_pos hp.pos _)]
  have hj':(j:ℚ) ≠ 0:=by exact_mod_cast hj
  have e : ((p ^ (s + 1) : ℕ) : ℚ) * ((g (p ^ (s + 1) * j) : ℚ) / ((p ^ (s + 1) * j : ℕ) : ℚ)) -
      (g j:ℚ) / (j:ℚ) -
      (((p^s:ℕ):ℚ) * ((g (p^s * j):ℚ) / ((p^s * j:ℕ):ℚ)) - (g j:ℚ) / (j:ℚ)) =
      ((g (p * (p^s * j)):ℚ) - (g (p^s * j):ℚ)) / (j:ℚ):=by
    rw [show p * (p^s * j) = p^(s + 1) * j by ring]
    push_cast; field_simp; ring
  rw [e]
  have hm:p^s * j ≠ 0:=Nat.mul_ne_zero (pow_ne_zero _ hp.ne_zero) hj
  have:=vdiv_nat (seed1 hs (p^s * j) hm) j hj
  rw [padicValNat.mul (pow_ne_zero _ hp.ne_zero) hj,padicValNat.prime_pow] at this
  exact A727A.valGE_mono (by omega) this
omit [Fact p.Prime] in
theorem mu_base (T : ℕ → PowerSeries ℚ)
    (hT : ∀ q i, coeff i (T q) = (q : ℚ) * ((g i : ℚ) / (i : ℚ)) -
      if q ∣ i then (g (i / q):ℚ) / ((i / q:ℕ):ℚ) else 0)
    (d j:ℕ) (hd:d ≠ 0) :
    coeff (p^1 * j) (T (p^1)^d) - coeff (p^(1 - 1) * j) (T (p^(1 - 1))^d) =
      coeff (p * j) (T p^d):=by
  simp [T_one T hT,zero_pow hd]
theorem mu_high1 (T : ℕ → PowerSeries ℚ)
    (hT : ∀ q i, coeff i (T q) = (q : ℚ) * ((g i : ℚ) / (i : ℚ)) -
      if q ∣ i then (g (i / q):ℚ) / ((i / q:ℕ):ℚ) else 0)
    (hs : ∀ m s : ℕ, 0 < m → 0 < s →
      (p:ℤ)^(3 * s) ∣ (g (m * p^s):ℤ) - (g (m * p^(s - 1)):ℤ))
    (d j:ℕ):coeff (p * j) (T p^d) = 0 ∨ (d:ℤ) ≤ padicValRat p (coeff (p * j) (T p^d)):=by
  have:=A727A.coeff_pow_valGE (n:=p * j) (fun i _ => Tp_all T hT hs i) d
  simpa using this
theorem mu_two1 (T : ℕ → PowerSeries ℚ)
    (hT : ∀ q i, coeff i (T q) = (q : ℚ) * ((g i : ℚ) / (i : ℚ)) -
      if q ∣ i then (g (i / q):ℚ) / ((i / q:ℕ):ℚ) else 0)
    (hs : ∀ m s : ℕ, 0 < m → 0 < s →
      (p:ℤ)^(3 * s) ∣ (g (m * p^s):ℤ) - (g (m * p^(s - 1)):ℤ))
    (j:ℕ)
    (hq : ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧
      (∑ i ∈ (Finset.range (p * j + 1)).filter (fun i => ¬ p ∣ i),
        (g i:ℚ) / (i:ℚ) * ((g (p * j - i):ℚ) / ((p * j - i:ℕ):ℚ))) = (p:ℚ) * u / v) :
    coeff (p * j) (T p^2) = 0 ∨ (3:ℤ) ≤ padicValRat p (coeff (p * j) (T p^2)):=by
  rw [pow_two,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← sum_filter_add_sum_filter_not _ (fun i => p ∣ i)]
  apply A727A.valGE_add
  · apply A727A.valGE_sum
    intro i hi
    rw [mem_filter,mem_range] at hi
    have h2:p ∣ p * j - i:=Nat.dvd_sub (dvd_mul_right p j) hi.2
    exact A727A.valGE_mono (by norm_num) (A727A.valGE_mul (Tp_dvd T hT hs i hi.2) (Tp_dvd T hT hs _ h2))
  · have e : ∑ i ∈ (range (p * j + 1)).filter (fun i => ¬ p ∣ i), coeff i (T p) * coeff (p * j - i) (T p) =
        (p:ℚ)^2 * ∑ i ∈ (Finset.range (p * j + 1)).filter (fun i => ¬ p ∣ i),
          (g i:ℚ) / (i:ℚ) * ((g (p * j - i):ℚ) / ((p * j - i:ℕ):ℚ)):=by
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      rw [mem_filter,mem_range] at hi
      have h2:¬ p ∣ p * j - i:=by
        intro hd
        apply hi.2
        have e:i = p * j - (p * j - i):=by omega
        rw [e]
        exact Nat.dvd_sub (dvd_mul_right p j) hd
      rw [hT,hT,if_neg hi.2,if_neg h2]
      ring
    rw [e]
    have hq':=valGE_of_pdiv (p:=p) (k:=1) (by simpa only [pow_one] using hq)
    exact A727A.valGE_mono (by norm_num) (A727A.valGE_mul (A727A.valGE_p_pow (p:=p) 2) hq')
end Bounds
section Assembly
variable {p:ℕ} [Fact p.Prime]
theorem T_const (T : ℕ → PowerSeries ℚ)
    (hT : ∀ q i, coeff i (T q) = (q : ℚ) * ((g i : ℚ) / (i : ℚ)) -
      if q ∣ i then (g (i / q):ℚ) / ((i / q:ℕ):ℚ) else 0) (q:ℕ) :
    constantCoeff (T q) = 0:=by
  rw [← coeff_zero_eq_constantCoeff_apply,hT]; simp
theorem split_T (T : ℕ → PowerSeries ℚ)
    (hT : ∀ q i, coeff i (T q) = (q : ℚ) * ((g i : ℚ) / (i : ℚ)) -
      if q ∣ i then (g (i / q):ℚ) / ((i / q:ℕ):ℚ) else 0)
    (q n:ℕ) (hq:0 < q) :
    coeff (q * n) (((exp ℚ).subst (PowerSeries.mk fun i => (g i : ℚ) / (i : ℚ))) ^ (q * n)) -
      coeff n (((exp ℚ).subst (PowerSeries.mk fun i => (g i:ℚ) / (i:ℚ)))^n) =
    ∑ j ∈ Finset.Icc 1 n, coeff (n - j) (((exp ℚ).subst (PowerSeries.mk fun i => (g i : ℚ) / (i : ℚ))) ^ n) *
      ∑ d ∈ range (q * j + 1),1 / (d.factorial:ℚ) * ((n:ℚ)^d * coeff (q * j) (T q^d)):=by
  have hL0:constantCoeff (PowerSeries.mk fun i => (g i:ℚ) / (i:ℚ)) = 0:=by
    rw [← coeff_zero_eq_constantCoeff_apply,coeff_mk]; simp
  have hq0:(q:ℚ) ≠ 0:=by exact_mod_cast hq.ne'
  rw [A727C1.split _ hL0 q n hq]
  apply sum_congr rfl
  intro j hj
  have hj1:1 ≤ j:=(mem_Icc.mp hj).1
  congr 1
  have hCT:C ((q * n:ℕ):ℚ) * PowerSeries.mk (fun i => if q ∣ i then
      coeff i (PowerSeries.mk fun i => (g i : ℚ) / (i : ℚ)) -
        coeff (i / q) (PowerSeries.mk fun i => (g i:ℚ) / (i:ℚ)) / (q:ℚ)
      else coeff i (PowerSeries.mk fun i => (g i:ℚ) / (i:ℚ))) = C (n:ℚ) * T q:=by
    ext i
    rw [coeff_C_mul,coeff_C_mul,coeff_mk,hT]
    simp only [coeff_mk]
    split_ifs with h
    · push_cast; field_simp
    · push_cast; ring
  have hc:constantCoeff (C (n:ℚ) * T q) = 0:=by simp [T_const T hT q]
  have hqj:q * j ≠ 0:=Nat.mul_ne_zero hq.ne' (by omega)
  rw [hCT,map_sub,coeff_one,if_neg hqj,sub_zero,A727A.exp_coeff_sum hc]
  apply sum_congr rfl
  intro d _
  rw [mul_pow,← map_pow,coeff_C_mul]
theorem term_bound (hp7 : 7 ≤ p) (x : ℚ) (d n r : ℕ) (h0 : d = 0 → x = 0)
    (h12:1 ≤ d → d ≤ 2 → x = 0 ∨ 3 * (r:ℤ) ≤ padicValRat p x)
    (h3:3 ≤ d → x = 0 ∨ 3 * (r:ℤ) + d - 3 ≤ padicValRat p x) :
    1 / (d.factorial : ℚ) * ((n : ℚ) ^ d * x) = 0 ∨
      3 * (r:ℤ) ≤ padicValRat p (1 / (d.factorial:ℚ) * ((n:ℚ)^d * x)):=by
  rcases eq_or_ne d 0 with hd | hd
  · left; rw [h0 hd]; simp
  have hfact:(1 / (d.factorial:ℚ) = 0 ∨ -(padicValNat p (d.factorial):ℤ) ≤ padicValRat p (1 / (d.factorial:ℚ))):=by
    right
    rw [one_div,padicValRat.inv,padicValRat.of_nat]
  have hn:((n:ℚ)^d = 0 ∨ (0:ℤ) ≤ padicValRat p ((n:ℚ)^d)):=by
    rw [← Nat.cast_pow]; exact A727A.valGE_nat _
  have hlt:=sub_one_mul_padicValNat_factorial_lt_of_ne_zero (p:=p) hd
  have h6:6 * padicValNat p d.factorial ≤ (p - 1) * padicValNat p d.factorial :=
    Nat.mul_le_mul_right _ (by omega)
  rcases (show d ≤ 2 ∨ 3 ≤ d by omega) with hd2 | hd3
  · have hv : padicValNat p d.factorial = 0 := by omega
    have:=A727A.valGE_mul hfact (A727A.valGE_mul hn (h12 (by omega) hd2))
    rw [hv] at this
    exact A727A.valGE_mono (by simp) this
  · have := A727A.valGE_mul hfact (A727A.valGE_mul hn (h3 hd3))
    exact A727A.valGE_mono (by omega) this
theorem deep (hp7 : 7 ≤ p) (T : ℕ → PowerSeries ℚ)
    (hT : ∀ q i, coeff i (T q) = (q : ℚ) * ((g i : ℚ) / (i : ℚ)) -
      if q ∣ i then (g (i / q):ℚ) / ((i / q:ℕ):ℚ) else 0)
    (D : PowerSeries ℚ) (hD : ∀ i, coeff i D = if p ∣ i then (g i : ℚ) / (i : ℚ) -
      (g (i / p):ℚ) / ((i / p:ℕ):ℚ) / (p:ℚ) else (g i:ℚ) / (i:ℚ))
    (hs : ∀ m s : ℕ, 0 < m → 0 < s →
      (p:ℤ)^(3 * s) ∣ (g (m * p^s):ℤ) - (g (m * p^(s - 1)):ℤ))
    (hint:∀ n k:ℕ,∃ z:ℤ,coeff k (((exp ℚ).subst (PowerSeries.mk fun i => (g i:ℚ) / (i:ℚ)))^n) = (z:ℚ))
    (hquad : ∀ h : ℕ, ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧
      (∑ i ∈ (Finset.range (p * h + 1)).filter (fun i => ¬ p ∣ i),
        (g i:ℚ) / (i:ℚ) * ((g (p * h - i):ℚ) / ((p * h - i:ℕ):ℚ))) = (p:ℚ) * u / v)
    (hHQ : ∀ r j : ℕ, 2 ≤ r → 0 < j → ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧
      coeff (p^r * j) (T (p^r)^2) - coeff (p^(r - 1) * j) (T (p^(r - 1))^2) = (p:ℚ)^(3 * r) * u / v)
    (n r:ℕ) (hr:1 ≤ r) :
    ∃ z : ℤ, coeff (n * p ^ r) (((exp ℚ).subst (PowerSeries.mk fun i => (g i : ℚ) / (i : ℚ))) ^ (n * p ^ r)) -
      coeff (n * p^(r - 1)) (((exp ℚ).subst (PowerSeries.mk fun i => (g i:ℚ) / (i:ℚ)))^(n * p^(r - 1))) =
      (p:ℚ)^(3 * r) * z:=by
  have hp:=Fact.out (p:=p.Prime)
  set F:=(exp ℚ).subst (PowerSeries.mk fun i => (g i:ℚ) / (i:ℚ)) with hF
  have h0:∀ r j:ℕ,1 ≤ r → coeff (p^r * j) (T (p^r)^0) - coeff (p^(r - 1) * j) (T (p^(r - 1))^0) = 0 :=
    fun r j _ => mu_zero T r j
  have h1:=fun (r j:ℕ) (hr:1 ≤ r) => mu_one T hT hs r j hr
  have h2 : ∀ r j : ℕ, 1 ≤ r → (coeff (p ^ r * j) (T (p ^ r) ^ 2) - coeff (p ^ (r - 1) * j) (T (p ^ (r - 1)) ^ 2)) = 0 ∨
      3 * (r:ℤ) ≤ padicValRat p (coeff (p^r * j) (T (p^r)^2) - coeff (p^(r - 1) * j) (T (p^(r - 1))^2)):=by
    intro r j hr
    rcases (show r = 1 ∨ 2 ≤ r by omega) with rfl | hr2
    · rw [mu_base T hT 2 j two_ne_zero]
      exact A727A.valGE_mono (by norm_num) (mu_two1 T hT hs j (hquad j))
    · rcases eq_or_ne j 0 with rfl | hj
      · left
        simp only [mul_zero,coeff_zero_eq_constantCoeff,map_pow,T_const T hT]
        ring
      · exact valGE_of_pdiv (hHQ r j hr2 (Nat.pos_of_ne_zero hj))
  have hb : ∀ d j : ℕ, 3 ≤ d → (coeff (p ^ 1 * j) (T (p ^ 1) ^ d) - coeff (p ^ (1 - 1) * j) (T (p ^ (1 - 1)) ^ d)) = 0 ∨
      (d:ℤ) ≤ padicValRat p (coeff (p^1 * j) (T (p^1)^d) - coeff (p^(1 - 1) * j) (T (p^(1 - 1))^d)):=by
    intro d j hd
    rw [mu_base T hT d j (by omega)]
    exact mu_high1 T hT hs d j
  have hDc:∀ e k,coeff k (D^e) = 0 ∨ (0:ℤ) ≤ padicValRat p (coeff k (D^e)):=by
    intro e k
    have:=A727A.coeff_pow_valGE (n:=k) (fun i _ => D_int D hD hs i) e
    simpa using this
  have hhigh := engine (p := p) (fun r d j => coeff (p ^ r * j) (T (p ^ r) ^ d) - coeff (p ^ (r - 1) * j) (T (p ^ (r - 1)) ^ d))
    (fun e k => coeff k (D^e)) hDc (fun r hr d j => mu_rec T hT D hD r hr d j) h0 h1 h2 hb
  have hpr:0 < p^r:=pow_pos hp.pos r
  have hpr1:0 < p^(r - 1):=pow_pos hp.pos (r - 1)
  have hX:coeff (n * p^r) (F^(n * p^r)) - coeff (n * p^(r - 1)) (F^(n * p^(r - 1))) =
      ∑ j ∈ Finset.Icc 1 n, coeff (n - j) (F ^ n) *
        ∑ d ∈ range (p ^ r * j + 1), 1 / (d.factorial : ℚ) * ((n : ℚ) ^ d *
          (coeff (p^r * j) (T (p^r)^d) - coeff (p^(r - 1) * j) (T (p^(r - 1))^d))):=by
    have e1:=split_T T hT (p^r) n hpr
    have e2:=split_T T hT (p^(r - 1)) n hpr1
    rw [mul_comm n (p^r),mul_comm n (p^(r - 1)),
      show coeff (p^r * n) (F^(p^r * n)) - coeff (p^(r - 1) * n) (F^(p^(r - 1) * n)) =
        (coeff (p^r * n) (F^(p^r * n)) - coeff n (F^n)) -
        (coeff (p^(r - 1) * n) (F^(p^(r - 1) * n)) - coeff n (F^n)) by ring,e1,e2,← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    have hsub:∑ d ∈ range (p^(r - 1) * j + 1),1 / (d.factorial:ℚ) * ((n:ℚ)^d * coeff (p^(r - 1) * j) (T (p^(r - 1))^d)) =
        ∑ d ∈ range (p^r * j + 1),1 / (d.factorial:ℚ) * ((n:ℚ)^d * coeff (p^(r - 1) * j) (T (p^(r - 1))^d)):=by
      apply sum_subset
      · intro d hd
        have hle:p^(r - 1) ≤ p^r:=Nat.pow_le_pow_right hp.pos (by omega)
        have:=mem_range.mp hd
        exact mem_range.mpr (by nlinarith)
      · intro d _ hd
        have hlt:p^(r - 1) * j < d:=by have:=mem_range.mpr.mt hd; omega
        have hz:coeff (p^(r - 1) * j) (T (p^(r - 1))^d) = 0:=by
          apply PowerSeries.coeff_of_lt_order
          exact lt_of_lt_of_le (by exact_mod_cast hlt)
            (PowerSeries.le_order_pow_of_constantCoeff_eq_zero d (T_const T hT _))
        rw [hz]; simp
    rw [hsub,← mul_sub,← sum_sub_distrib]
    congr 1
    apply sum_congr rfl
    intro d _
    ring
  have hval : (coeff (n * p ^ r) (F ^ (n * p ^ r)) - coeff (n * p ^ (r - 1)) (F ^ (n * p ^ (r - 1)))) = 0 ∨
      ((3 * r:ℕ):ℤ) ≤ padicValRat p (coeff (n * p^r) (F^(n * p^r)) - coeff (n * p^(r - 1)) (F^(n * p^(r - 1)))):=by
    rw [hX]
    apply A727A.valGE_sum
    intro j _
    obtain ⟨z,hz⟩:=hint n (n - j)
    rw [hz]
    refine A727A.valGE_mono (l:=0 + 3 * (r:ℤ)) (by push_cast; omega) (A727A.valGE_mul (A727A.valGE_int (p:=p) z) ?_)
    apply A727A.valGE_sum
    intro d _
    apply term_bound hp7 _ d n r
    · intro hd; subst hd; exact h0 r j hr
    · intro hd1 hd2
      rcases (show d = 1 ∨ d = 2 by omega) with rfl | rfl
      · exact h1 r j hr
      · exact h2 r j hr
    · intro hd3
      exact hhigh r hr d j hd3
  obtain ⟨z1,hz1⟩:=hint (n * p^r) (n * p^r)
  obtain ⟨z2,hz2⟩:=hint (n * p^(r - 1)) (n * p^(r - 1))
  have hzz:coeff (n * p^r) (F^(n * p^r)) - coeff (n * p^(r - 1)) (F^(n * p^(r - 1))) = ((z1 - z2:ℤ):ℚ):=by
    rw [hz1,hz2]; push_cast; ring
  exact A727C3.int_of_pdiv hp (z1 - z2) hzz (pdiv_of_valGE hval)
end Assembly
end A727H3B
namespace OMA.R_oeis_a362727_R1_H3_R1
def H1:Prop :=
  ∀ p : ℕ, p.Prime → 3 ≤ p → ∀ m s : ℕ, 0 < m → 0 < s →
    (p : ℤ) ^ (if 7 ≤ p then 3 * s else s) ∣
      (∑ i ∈ Finset.range (m * p^s),(-1:ℤ)^i * (((m * p^s) - 1).choose i:ℤ) * ((2 * (m * p^s) - i - 1).choose ((m * p^s) - i):ℤ)^2) - (∑ i ∈ Finset.range (m * p^(s - 1)),(-1:ℤ)^i * (((m * p^(s - 1)) - 1).choose i:ℤ) * ((2 * (m * p^(s - 1)) - i - 1).choose ((m * p^(s - 1)) - i):ℤ)^2)
def H2:Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p →
    (∑ s ∈ Finset.Ico 1 p,(((∑ i ∈ Finset.range s,(-1:ℤ)^i * (((s) - 1).choose i:ℤ) * ((2 * (s) - i - 1).choose ((s) - i):ℤ)^2) * (∑ i ∈ Finset.range (p - s),(-1:ℤ)^i * (((p - s) - 1).choose i:ℤ) * ((2 * (p - s) - i - 1).choose ((p - s) - i):ℤ)^2):ℤ):ZMod p) * ((s:ZMod p)^2)⁻¹) = 0
def H3:Prop :=
  ∀ A:ℕ → ℤ,(∀ k,A k = (∑ i ∈ Finset.range k,(-1:ℤ)^i * (((k) - 1).choose i:ℤ) * ((2 * (k) - i - 1).choose ((k) - i):ℤ)^2)) →
  ∀ p : ℕ, p.Prime → 7 ≤ p → ∀ r j : ℕ, 2 ≤ r → 0 < j → ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧
    PowerSeries.coeff (p ^ r * j) ((PowerSeries.mk fun i : ℕ => ((p ^ r : ℕ) : ℚ) *
        (if i % 2 = 1 then 2 * (A i:ℚ) / (i:ℚ) else 0) - if p^r ∣ i then
        (if (i / p^r) % 2 = 1 then 2 * (A (i / p^r):ℚ) / ((i / p^r:ℕ):ℚ) else 0) else 0)^2) -
      PowerSeries.coeff (p ^ (r - 1) * j) ((PowerSeries.mk fun i : ℕ => ((p ^ (r - 1) : ℕ) : ℚ) *
        (if i % 2 = 1 then 2 * (A i:ℚ) / (i:ℚ) else 0) - if p^(r - 1) ∣ i then
        (if (i / p^(r - 1)) % 2 = 1 then 2 * (A (i / p^(r - 1)):ℚ) / ((i / p^(r - 1):ℕ):ℚ) else 0) else 0)^2) =
      (p:ℚ)^(3 * r) * u / v
theorem main:H1 → H2 → H3 → OMA.R_oeis_a362727_R1.H3:=by
  intro h1 h2 h3
  unfold H1 at h1
  unfold H2 at h2
  unfold H3 at h3
  unfold OMA.R_oeis_a362727_R1.H3
  intro p n r hp hp7 hn hr
  obtain ⟨A,hA⟩:∃ A:ℕ → ℤ,∀ k,A k = (∑ i ∈ Finset.range k,(-1:ℤ)^i * (((k) - 1).choose i:ℤ) * ((2 * (k) - i - 1).choose ((k) - i):ℤ)^2):=⟨_,fun k => rfl⟩
  have h1A : ∀ p : ℕ, p.Prime → 3 ≤ p → ∀ m s : ℕ, 0 < m → 0 < s →
      (p:ℤ)^(if 7 ≤ p then 3 * s else s) ∣ A (m * p^s) - A (m * p^(s - 1)):=by
    intro p hp hp3 m s hm hs
    rw [hA,hA]
    exact h1 p hp hp3 m s hm hs
  have:Fact p.Prime:=⟨hp⟩
  have h2A:(∑ s ∈ Finset.Ico 1 p,((A s * A (p - s):ℤ):ZMod p) * ((s:ZMod p)^2)⁻¹) = 0:=by
    simp only [hA]
    exact h2 p hp hp7
  have hS:=A727D.S_of_H2 p h2A
  have hLuc:=A727E.lucas_alt hp7 A hA
  obtain ⟨g,hg⟩:∃ g:ℕ → ℤ,∀ i,g i = if i % 2 = 1 then 2 * A i else 0:=⟨_,fun _ => rfl⟩
  have hgq:∀ i:ℕ,(g i:ℚ) / (i:ℚ) = if i % 2 = 1 then 2 * (A i:ℚ) / (i:ℚ) else 0:=by
    intro i
    rw [hg i]
    split_ifs <;> push_cast <;> simp
  have hgq':∀ i:ℕ,(g i:ℚ) / (i:ℚ) = if i % 2 = 1 then 2 * ((A (i - 1 + 1):ℤ):ℚ) / (i:ℚ) else 0:=by
    intro i
    rw [hgq i]
    split_ifs with h
    · rw [Nat.sub_add_cancel (by omega:1 ≤ i)]
    · rfl
  have hL:(PowerSeries.mk fun i:ℕ => (g i:ℚ) / (i:ℚ)) =
      PowerSeries.mk (fun i => if i % 2 = 1 then 2 * ((A (i - 1 + 1):ℤ):ℚ) / (i:ℚ) else 0):=by
    ext i
    simp only [PowerSeries.coeff_mk,hgq']
  have ha : ∀ m, OMA.S_oeis_a362727.a m = PowerSeries.coeff m (((PowerSeries.exp ℚ).subst
      (PowerSeries.mk fun i:ℕ => (g i:ℚ) / (i:ℚ)))^m):=by
    intro m
    rw [A727F.bridge A hA m,hL]
  have hp2:p % 2 = 1:=(hp.eq_two_or_odd).resolve_left (by omega)
  have hseed:=A727D.seed_of_H1 h1A p hp hp7
  have hs:∀ m s:ℕ,0 < m → 0 < s → (p:ℤ)^(3 * s) ∣ g (m * p^s) - g (m * p^(s - 1)):=by
    intro m s hm hs
    have hpar:(m * p^s) % 2 = (m * p^(s - 1)) % 2:=by
      have e:m * p^s = m * p^(s - 1) * p:=by
        rw [mul_assoc,← pow_succ,Nat.sub_add_cancel hs]
      rw [e,Nat.mul_mod,hp2,mul_one,Nat.mod_mod]
    have hpos:0 < p^(s - 1):=pow_pos hp.pos _
    have hpos':0 < p^s:=pow_pos hp.pos _
    have e1:m * p^s - 1 + 1 = m * p^s:=Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (by positivity))
    have e2:m * p^(s - 1) - 1 + 1 = m * p^(s - 1):=Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (by positivity))
    have hsd:=hseed m s hm hs
    rw [e1,e2] at hsd
    rw [hg,hg,hpar]
    split_ifs
    · rw [← mul_sub]
      exact dvd_mul_of_dvd_right hsd _
    · simp
  rw [ha,ha]
  exact A727H3B.deep (p := p) hp7
    (fun q => PowerSeries.mk fun i : ℕ => (q : ℚ) * ((g i : ℚ) / (i : ℚ)) -
      if q ∣ i then (g (i / q):ℚ) / ((i / q:ℕ):ℚ) else 0)
    (fun q i => PowerSeries.coeff_mk _ _)
    (PowerSeries.mk fun i : ℕ => if p ∣ i then (g i : ℚ) / (i : ℚ) -
      (g (i / p):ℚ) / ((i / p:ℕ):ℚ) / (p:ℚ) else (g i:ℚ) / (i:ℚ))
    (fun i => PowerSeries.coeff_mk _ _)
    hs
    (by
      intro n' k
      rw [hL]
      exact A727A.integral (c:=fun k => A (k + 1)) (A727D.gauss_of_H1 h1A) n' k)
    (by
      intro h
      simp only [hgq']
      exact A727B.quad (c:=fun k => A (k + 1)) p hp hp7 hS hLuc h)
    (by
      intro r' j hr' hj
      simp only [hgq]
      exact h3 A hA p hp hp7 r' j hr' hj)
    n r (by omega)
end OMA.R_oeis_a362727_R1_H3_R1
namespace OMA.SisterSeed
open Finset
theorem filter_succ_dvd (p k : ℕ) (h : p ∣ k + 1) :
    (range (k + 1 + 1)).filter (fun i => ¬ p ∣ i) = (range (k + 1)).filter (fun i => ¬ p ∣ i):=by
  rw [range_add_one (n:=k + 1),filter_insert,if_neg (not_not.mpr h)]
theorem filter_succ_ndvd (p k : ℕ) (h : ¬ p ∣ k + 1) :
    (range (k + 1 + 1)).filter (fun i => ¬ p ∣ i) =
      insert (k + 1) ((range (k + 1)).filter (fun i => ¬ p ∣ i)):=by
  rw [range_add_one (n:=k + 1),filter_insert,if_pos h]
theorem not_mem_filter_succ (p k : ℕ) :
    k + 1 ∉ (range (k + 1)).filter (fun i => ¬ p ∣ i):=by
  simp
theorem filter_one (p:ℕ):(range 1).filter (fun i => ¬ p ∣ i) = ∅:=by
  ext i
  simp only [mem_filter,mem_range,Finset.notMem_empty,iff_false,not_and,not_not]
  intro hi; rw [Nat.lt_one_iff.mp hi]; exact dvd_zero p
theorem choose_add_id (p M:ℕ):∀ k:ℕ,
    (((p * M + k).choose k:ℕ):ℤ) * ∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i),(i:ℤ) =
      (((M + k / p).choose (k / p) : ℕ) : ℤ) *
        ∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i),((p:ℤ) * M + (i:ℤ))
  | 0 => by rw [filter_one]; simp
  | k + 1 => by
    have IH:=choose_add_id p M k
    have e1:((p:ℤ) * M + k + 1) * (((p * M + k).choose k:ℕ):ℤ) =
        (((p * M + k + 1).choose (k + 1):ℕ):ℤ) * ((k:ℤ) + 1):=by
      exact_mod_cast Nat.add_one_mul_choose_eq (p * M + k) k
    rw [show p * M + (k + 1) = p * M + k + 1 by ring]
    set P:=∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i),(i:ℤ) with hP
    set Q:=∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i),((p:ℤ) * M + (i:ℤ)) with hQ
    by_cases h:p ∣ k + 1
    · rw [filter_succ_dvd p k h, Nat.succ_div_of_dvd h, ← hP, ← hQ]
      have hkN:k + 1 = p * (k / p + 1):=by
        have:=Nat.div_mul_cancel h
        rw [Nat.succ_div_of_dvd h] at this
        rw [mul_comm]; exact this.symm
      generalize k / p = q at IH hkN ⊢
      have hk:(k:ℤ) + 1 = (p:ℤ) * ((q:ℤ) + 1):=by exact_mod_cast hkN
      have e2:((M:ℤ) + q + 1) * (((M + q).choose q:ℕ):ℤ) =
          (((M + q + 1).choose (q + 1):ℕ):ℤ) * ((q:ℤ) + 1):=by
        exact_mod_cast Nat.add_one_mul_choose_eq (M + q) q
      rw [show M + (q + 1) = M + q + 1 by ring]
      have hpos:(k:ℤ) + 1 ≠ 0:=by positivity
      apply mul_right_cancel₀ hpos
      linear_combination (-P) * e1 + ((p : ℤ) * M + k + 1) * IH
        + ((((M + q).choose q:ℕ):ℤ) * Q - (((M + q + 1).choose (q + 1):ℕ):ℤ) * Q) * hk
        + ((p:ℤ) * Q) * e2
    · rw [filter_succ_ndvd p k h,prod_insert (not_mem_filter_succ p k),
        prod_insert (not_mem_filter_succ p k),Nat.succ_div_of_not_dvd h,← hP,← hQ]
      push_cast
      linear_combination (-P) * e1 + ((p:ℤ) * M + k + 1) * IH
theorem choose_sub_id (p M:ℕ) (hM:0 < M) (hp:0 < p):∀ k:ℕ,
    (((p * M - 1).choose k:ℕ):ℤ) * ∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i),(i:ℤ) =
      (((M - 1).choose (k / p) : ℕ) : ℤ) *
        ∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i),((p:ℤ) * M - (i:ℤ))
  | 0 => by rw [filter_one]; simp
  | k + 1 => by
    have IH:=choose_sub_id p M hM hp k
    have hpM:1 ≤ p * M:=Nat.one_le_iff_ne_zero.mpr (by positivity)
    have e1:(((p * M - 1).choose (k + 1):ℕ):ℤ) * ((k:ℤ) + 1) =
        (((p * M - 1).choose k:ℕ):ℤ) * ((p:ℤ) * M - 1 - k):=by
      have:=Nat.choose_succ_right_eq (p * M - 1) k
      rcases le_or_gt k (p * M - 1) with hk | hk
      · have hc:(((p * M - 1 - k:ℕ)):ℤ) = (p:ℤ) * M - 1 - k:=by
          rw [Nat.cast_sub hk,Nat.cast_sub hpM]; push_cast; ring
        rw [← hc]; exact_mod_cast this
      · rw [Nat.choose_eq_zero_of_lt hk, Nat.choose_eq_zero_of_lt (by omega : p * M - 1 < k + 1)]
        simp
    set P:=∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i),(i:ℤ) with hP
    set Q:=∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i),((p:ℤ) * M - (i:ℤ)) with hQ
    by_cases h:p ∣ k + 1
    · rw [filter_succ_dvd p k h, Nat.succ_div_of_dvd h, ← hP, ← hQ]
      have hkN:k + 1 = p * (k / p + 1):=by
        have:=Nat.div_mul_cancel h
        rw [Nat.succ_div_of_dvd h] at this
        rw [mul_comm]; exact this.symm
      generalize k / p = q at IH hkN ⊢
      have hk:(k:ℤ) + 1 = (p:ℤ) * ((q:ℤ) + 1):=by exact_mod_cast hkN
      have e2:(((M - 1).choose (q + 1):ℕ):ℤ) * ((q:ℤ) + 1) =
          (((M - 1).choose q:ℕ):ℤ) * ((M:ℤ) - 1 - q):=by
        have:=Nat.choose_succ_right_eq (M - 1) q
        rcases le_or_gt q (M - 1) with hq | hq
        · have hc:(((M - 1 - q:ℕ)):ℤ) = (M:ℤ) - 1 - q:=by
            rw [Nat.cast_sub hq,Nat.cast_sub hM]; push_cast; ring
          rw [← hc]; exact_mod_cast this
        · rw [Nat.choose_eq_zero_of_lt hq, Nat.choose_eq_zero_of_lt (by omega : M - 1 < q + 1)]
          simp
      have hpos:(k:ℤ) + 1 ≠ 0:=by positivity
      apply mul_right_cancel₀ hpos
      linear_combination P * e1 + ((p : ℤ) * M - 1 - k) * IH
        - ((((M - 1).choose q:ℕ):ℤ) * Q + (((M - 1).choose (q + 1):ℕ):ℤ) * Q) * hk
        - ((p:ℤ) * Q) * e2
    · rw [filter_succ_ndvd p k h,prod_insert (not_mem_filter_succ p k),
        prod_insert (not_mem_filter_succ p k),Nat.succ_div_of_not_dvd h,← hP,← hQ]
      push_cast
      linear_combination P * e1 + ((p:ℤ) * M - 1 - k) * IH
end OMA.SisterSeed
namespace OMA.SisterSeed
open Finset
theorem choose_pred_add_mul (n j : ℕ) (hn : 0 < n) :
    (n + j - 1).choose j * (n + j) = (n + j).choose j * n:=by
  have:=Nat.choose_mul_succ_eq (n + j - 1) j
  rw [show n + j - 1 + 1 = n + j by omega,show n + j - j = n by omega] at this
  exact this
theorem choose_mul_sub (n j : ℕ) (hn : 0 < n) :
    (n - 1).choose j * n = n.choose j * (n - j):=by
  have:=Nat.choose_mul_succ_eq (n - 1) j
  rw [show n - 1 + 1 = n by omega] at this
  exact this
theorem term_id (p M k : ℕ) (hp : 0 < p) (hM : 0 < M) (hk : k < M) :
    ((((p * M).choose (p * k) * (p * M - 1).choose (p * k) * (p * M + p * k - 1).choose (p * k)
       :ℕ):ℤ)) * (∏ i ∈ (range (p * k + 1)).filter (fun i => ¬ p ∣ i),(i:ℤ))^3 =
      (((M.choose k * (M - 1).choose k * (M + k - 1).choose k : ℕ) : ℤ)) *
        (∏ i ∈ (range (p * k + 1)).filter (fun i => ¬ p ∣ i),((p:ℤ) * M - (i:ℤ)))^2 *
        ∏ i ∈ (range (p * k + 1)).filter (fun i => ¬ p ∣ i),((p:ℤ) * M + (i:ℤ)):=by
  have hdiv:p * k / p = k:=Nat.mul_div_cancel_left k hp
  have ha:=choose_sub_id p M hM hp (p * k)
  have hb:=choose_add_id p M (p * k)
  rw [hdiv] at ha hb
  set F:=∏ i ∈ (range (p * k + 1)).filter (fun i => ¬ p ∣ i),(i:ℤ)
  set Q:=∏ i ∈ (range (p * k + 1)).filter (fun i => ¬ p ∣ i),((p:ℤ) * M - (i:ℤ))
  set R:=∏ i ∈ (range (p * k + 1)).filter (fun i => ¬ p ∣ i),((p:ℤ) * M + (i:ℤ))
  have hpk:p * k ≤ p * M:=Nat.mul_le_mul_left p hk.le
  have hpM:0 < p * M:=Nat.mul_pos hp hM
  have hc:(((p * M).choose (p * k):ℕ):ℤ) * F = ((M.choose k:ℕ):ℤ) * Q:=by
    have c1:=choose_mul_sub (p * M) (p * k) hpM
    have c2:=choose_mul_sub M k hM
    have c1':(((p * M - 1).choose (p * k):ℕ):ℤ) * ((p:ℤ) * M) =
        (((p * M).choose (p * k):ℕ):ℤ) * ((p:ℤ) * M - p * k):=by
      have:=congrArg (fun x:ℕ => (x:ℤ)) c1
      simp only [Nat.cast_mul,Nat.cast_sub hpk] at this
      exact this
    have c2':(((M - 1).choose k:ℕ):ℤ) * (M:ℤ) =
        ((M.choose k:ℕ):ℤ) * ((M:ℤ) - k):=by
      have:=congrArg (fun x:ℕ => (x:ℤ)) c2
      simp only [Nat.cast_mul,Nat.cast_sub hk.le] at this
      exact this
    have hne:(p:ℤ) * ((M:ℤ) - k) ≠ 0:=by
      have:(k:ℤ) < M:=by exact_mod_cast hk
      have:(0:ℤ) < p:=by exact_mod_cast hp
      positivity
    apply mul_right_cancel₀ hne
    linear_combination (-F) * c1' + ((p:ℤ) * M) * ha + ((p:ℤ) * Q) * c2'
  have hd:(((p * M + p * k - 1).choose (p * k):ℕ):ℤ) * F =
      (((M + k - 1).choose k:ℕ):ℤ) * R:=by
    have d1:=choose_pred_add_mul (p * M) (p * k) hpM
    have d2:=choose_pred_add_mul M k hM
    have d1':(((p * M + p * k - 1).choose (p * k):ℕ):ℤ) * ((p:ℤ) * M + p * k) =
        (((p * M + p * k).choose (p * k):ℕ):ℤ) * ((p:ℤ) * M):=by
      exact_mod_cast d1
    have d2':(((M + k - 1).choose k:ℕ):ℤ) * ((M:ℤ) + k) =
        (((M + k).choose k:ℕ):ℤ) * (M:ℤ):=by
      exact_mod_cast d2
    have hne:(p:ℤ) * ((M:ℤ) + k) ≠ 0:=by
      have:(0:ℤ) < M:=by exact_mod_cast hM
      have:(0:ℤ) < p:=by exact_mod_cast hp
      positivity
    apply mul_right_cancel₀ hne
    linear_combination F * d1' + ((p:ℤ) * M) * hb - ((p:ℤ) * R) * d2'
  push_cast
  linear_combination ((((M - 1).choose k : ℕ) : ℤ) * Q * (((M + k - 1).choose k : ℕ) : ℤ) * R) * hc
    + ((((p * M).choose (p * k):ℕ):ℤ) * F * (((M + k - 1).choose k:ℕ):ℤ) * R) * ha
    + ((((p * M).choose (p * k):ℕ):ℤ) * F * (((p * M - 1).choose (p * k):ℕ):ℤ) * F) * hd
theorem coprime_of_not_dvd {p m : ℕ} (hp : p.Prime) (h : ¬ p ∣ m) (k : ℕ) :
    Nat.Coprime m (p^k) :=
  Nat.Coprime.pow_right k ((Nat.coprime_comm).1 ((Nat.Prime.coprime_iff_not_dvd hp).2 h))
theorem isUnit_F (p E Y : ℕ) (hp : p.Prime) :
    IsUnit (∏ i ∈ (range Y).filter (fun i => ¬ p ∣ i),((i:ℕ):ZMod (p^E))):=by
  apply IsUnit.prod_iff.mpr
  intro i hi
  rw [mem_filter] at hi
  exact (ZMod.isUnit_iff_coprime i (p^E)).2 (coprime_of_not_dvd hp hi.2 E)
theorem term_modE (p M k E : ℕ) (hp : p.Prime) (hM : 0 < M) (hE : p ^ E ∣ p * M) :
    ((p ^ E : ℕ) : ℤ) ∣
      ((((p * M).choose (p * k) * (p * M - 1).choose (p * k) * (p * M + p * k - 1).choose (p * k)
       :ℕ):ℤ)) - (((M.choose k * (M - 1).choose k * (M + k - 1).choose k:ℕ):ℤ)):=by
  rcases lt_or_ge k M with hk | hk
  · have hid := term_id p M k hp.pos hM hk
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hN:(((p * M:ℕ):ℤ):ZMod (p^E)) = 0:=by
      rw [Int.cast_natCast]; exact (ZMod.natCast_eq_zero_iff _ _).2 hE
    have h2:=congrArg (Int.cast:ℤ → ZMod (p^E)) hid
    push_cast at h2 hN
    simp only [hN,zero_sub,zero_add] at h2
    have hQ:(∏ i ∈ (range (p * k + 1)).filter (fun i => ¬ p ∣ i),(-((i:ℕ):ZMod (p^E))))^2 =
        (∏ i ∈ (range (p * k + 1)).filter (fun i => ¬ p ∣ i),((i:ℕ):ZMod (p^E)))^2:=by
      rw [← prod_pow,← prod_pow]
      apply prod_congr rfl
      intro i _
      ring
    rw [hQ] at h2
    have hu:=isUnit_F p E (p * k + 1) hp
    set F:=∏ i ∈ (range (p * k + 1)).filter (fun i => ¬ p ∣ i),((i:ℕ):ZMod (p^E))
    have hu3:IsUnit (F^3):=hu.pow 3
    push_cast
    have : ((((p * M).choose (p * k) : ℕ) : ZMod (p ^ E)) * (((p * M - 1).choose (p * k) : ℕ) : ZMod (p ^ E))
        * (((p * M + p * k - 1).choose (p * k):ℕ):ZMod (p^E))
        - ((M.choose k:ℕ):ZMod (p^E)) * (((M - 1).choose k:ℕ):ZMod (p^E))
        * (((M + k - 1).choose k:ℕ):ZMod (p^E))) * F^3 = 0:=by
      push_cast at h2
      linear_combination h2
    exact (hu3.mul_left_eq_zero).1 this
  · have h1:(p * M - 1).choose (p * k) = 0:=by
      apply Nat.choose_eq_zero_of_lt
      have:p * M ≤ p * k:=Nat.mul_le_mul_left p hk
      have:=Nat.mul_pos hp.pos hM
      omega
    have h2:(M - 1).choose k = 0:=Nat.choose_eq_zero_of_lt (by omega)
    simp [h1,h2]
theorem term_unit (p N j E : ℕ) (hp : p.Prime) (hj : ¬ p ∣ j) (hE : p ^ E ∣ N) :
    p^E ∣ N.choose j:=by
  rcases Nat.eq_zero_or_pos j with h0 | hj0
  · exact absurd (h0 ▸ dvd_zero p) hj
  rcases Nat.eq_zero_or_pos N with hN0 | hN0
  · rw [hN0,Nat.choose_eq_zero_of_lt hj0]; exact dvd_zero _
  have e:=Nat.add_one_mul_choose_eq (N - 1) (j - 1)
  rw [show N - 1 + 1 = N by omega,show j - 1 + 1 = j by omega] at e
  have:p^E ∣ N.choose j * j:=e ▸ dvd_mul_of_dvd_left hE _
  exact (Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.symm (coprime_of_not_dvd hp hj E)) this)
theorem split_sum (p M : ℕ) (hp : 0 < p) (f : ℕ → ℤ) :
    ∑ j ∈ range (p * M + 1),f j =
      ∑ k ∈ range (M + 1),f (p * k) + ∑ j ∈ (range (p * M + 1)).filter (fun j => ¬ p ∣ j),f j:=by
  rw [← sum_filter_add_sum_filter_not (range (p * M + 1)) (fun j => p ∣ j)]
  congr 1
  have himg:(range (p * M + 1)).filter (fun j => p ∣ j) = (range (M + 1)).image (fun k => p * k):=by
    ext j
    simp only [mem_filter,mem_range,mem_image]
    constructor
    · rintro ⟨hj, ⟨k, rfl⟩⟩
      refine ⟨k,?_,rfl⟩
      by_contra h
      have:p * (M + 1) ≤ p * k:=Nat.mul_le_mul_left p (by omega)
      rw [mul_add] at this
      omega
    · rintro ⟨k, hk, rfl⟩
      refine ⟨?_,dvd_mul_right p k⟩
      have:p * k ≤ p * M:=Nat.mul_le_mul_left p (by omega)
      omega
  rw [himg,sum_image]
  intro a _ b _ h
  exact Nat.eq_of_mul_eq_mul_left hp h
theorem seed_modE (p M E : ℕ) (hp : p.Prime) (hM : 0 < M) (hE : p ^ E ∣ p * M) :
    ((p ^ E : ℕ) : ℤ) ∣
      ((∑ j ∈ range (p * M + 1),
          (p * M).choose j * (p * M - 1).choose j * (p * M + j - 1).choose j:ℕ):ℤ) -
      ((∑ j ∈ range (M + 1),M.choose j * (M - 1).choose j * (M + j - 1).choose j:ℕ):ℤ):=by
  push_cast
  rw [split_sum p M hp.pos]
  have e:∀ x y z:ℤ,x + y - z = (x - z) + y:=fun x y z => by ring
  rw [e,← sum_sub_distrib]
  apply dvd_add
  · apply dvd_sum
    intro k _
    have:=term_modE p M k E hp hM hE
    push_cast at this
    exact this
  · apply dvd_sum
    intro j hj
    rw [mem_filter] at hj
    have:=term_unit p (p * M) j E hp hj.2 hE
    have h':((p^E:ℕ):ℤ) ∣ (((p * M).choose j:ℕ):ℤ):=Int.natCast_dvd_natCast.2 this
    push_cast at h'
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_right h' _) _
end OMA.SisterSeed
namespace OMA.SisterSeed
open Finset
theorem prod_add_sq {ι R : Type*} [CommRing R] [DecidableEq ι] (a b : ι → R) (t : R)
    (ht:t^2 = 0):∀ s:Finset ι,(∀ i ∈ s,a i * b i = 1) →
    ∏ i ∈ s,(a i + t) = (∏ i ∈ s,a i) * (1 + t * ∑ i ∈ s,b i):=by
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | insert x s hx ih =>
    intro hab
    rw [prod_insert hx,prod_insert hx,sum_insert hx,
      ih (fun i hi => hab i (mem_insert_of_mem hi))]
    have hx1:=hab x (mem_insert_self x s)
    linear_combination (-((∏ i ∈ s,a i) * t)) * hx1 + ((∏ i ∈ s,a i) * ∑ i ∈ s,b i) * ht
theorem units_inv_sq_sum (n : ℕ) [NeZero n] (h2 : Nat.Coprime 2 n) (h3 : Nat.Coprime 3 n) :
    ∑ u:(ZMod n)ˣ,(((u⁻¹:(ZMod n)ˣ):ZMod n))^2 = 0:=by
  set S:=∑ u:(ZMod n)ˣ,(((u⁻¹:(ZMod n)ˣ):ZMod n))^2 with hS
  set v:(ZMod n)ˣ:=ZMod.unitOfCoprime 2 h2
  have hre:S = ((v⁻¹:(ZMod n)ˣ):ZMod n)^2 * S:=by
    rw [hS,mul_sum]
    rw [← Equiv.sum_comp (Equiv.mulLeft v)]
    apply sum_congr rfl
    intro u _
    simp only [Equiv.coe_mulLeft,mul_inv_rev,Units.val_mul]
    ring
  have hv:(2:ZMod n) * ((v⁻¹:(ZMod n)ˣ):ZMod n) = 1:=by
    have:((v:ZMod n)) = 2:=by simp [v]
    rw [← this,← Units.val_mul,mul_inv_cancel,Units.val_one]
  have hw:(3:ZMod n) * ((3:ℕ):ZMod n)⁻¹ = 1:=by
    have:=ZMod.coe_mul_inv_eq_one 3 h3
    simpa using this
  linear_combination ((((3 : ℕ) : ZMod n)⁻¹) * S * (2 * ((v⁻¹ : (ZMod n)ˣ) : ZMod n) + 1)) * hv
    + (((3:ℕ):ZMod n)⁻¹ * 4) * hre - S * hw
theorem filter_inv_sq_sum (p r : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hr : 1 ≤ r) :
    ∑ m ∈ (range (p^r)).filter (fun m => ¬ p ∣ m),(((m:ℕ):ZMod (p^r))⁻¹)^2 = 0:=by
  have:NeZero (p^r):=⟨pow_ne_zero _ hp.ne_zero⟩
  have h2:¬ p ∣ 2:=fun h => by have:=Nat.le_of_dvd (by norm_num) h; omega
  have h3:¬ p ∣ 3:=fun h => by have:=Nat.le_of_dvd (by norm_num) h; omega
  have himg:(range (p^r)).filter (fun m => ¬ p ∣ m) =
      (univ:Finset (ZMod (p^r))ˣ).image (fun u:(ZMod (p^r))ˣ => ((u:ZMod (p^r))).val):=by
    ext m
    simp only [mem_filter,mem_range,mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨hm, hpm⟩
      refine ⟨ZMod.unitOfCoprime m (coprime_of_not_dvd hp hpm r),?_⟩
      rw [ZMod.coe_unitOfCoprime,ZMod.val_natCast,Nat.mod_eq_of_lt hm]
    · rintro ⟨u, rfl⟩
      refine ⟨ZMod.val_lt _,fun hd => ?_⟩
      have hc := Nat.Coprime.coprime_dvd_right (dvd_pow_self p (by omega : r ≠ 0))
        (ZMod.val_coe_unit_coprime u)
      exact (Nat.Prime.coprime_iff_not_dvd hp).1 hc.symm hd
  rw [himg,sum_image (fun u _ v _ h => Units.ext (ZMod.val_injective _ h))]
  have:=units_inv_sq_sum (p^r) (coprime_of_not_dvd hp h2 r) (coprime_of_not_dvd hp h3 r)
  rw [← this]
  apply sum_congr rfl
  intro u _
  rw [ZMod.natCast_zmod_val,ZMod.inv_coe_unit]
theorem sum_mul_blocks {R:Type*} [AddCommMonoid R] (f:ℕ → R) (n:ℕ):∀ L:ℕ,
    ∑ j ∈ range (n * L),f j = ∑ l ∈ range L,∑ a ∈ range n,f (n * l + a)
  | 0 => by simp
  | L + 1 => by rw [mul_add,mul_one,sum_range_add,sum_mul_blocks f n L,sum_range_succ]
theorem periodic_shift {R : Type*} (f : ℕ → R) (n : ℕ) (hf : ∀ i, f (n + i) = f i) :
    ∀ b a:ℕ,f (n * b + a) = f a
  | 0,a => by simp
  | b + 1,a => by
    rw [show n * (b + 1) + a = n + (n * b + a) by ring,hf,periodic_shift f n hf b a]
theorem periodic_sum {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) (hf : ∀ i, f (n + i) = f i)
    (B c:ℕ) (hB:n ∣ B) :
    ∑ a ∈ range (n * c),f (B + a) = c • ∑ a ∈ range n,f a:=by
  obtain ⟨b,rfl⟩:=hB
  rw [sum_mul_blocks (fun a => f (n * b + a)) n c]
  have:∀ l a,f (n * b + (n * l + a)) = f a:=by
    intro l a
    rw [show n * b + (n * l + a) = n * (b + l) + a by ring,periodic_shift f n hf]
  simp only [this]
  rw [sum_const,card_range]
theorem unit_int (p E : ℕ) (hp : p.Prime) (z : ℤ) (h : ¬ (p : ℤ) ∣ z) :
    IsUnit ((z:ZMod (p^E))):=by
  have hc:IsCoprime z ((p:ℤ)^E) :=
    ((Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp)).mpr h).symm.pow_right
  obtain ⟨a,b,hab⟩:=hc
  have h2:=congrArg (Int.cast:ℤ → ZMod (p^E)) hab
  push_cast at h2
  have hz:((p:ZMod (p^E)))^E = 0:=by exact_mod_cast ZMod.natCast_self (p^E)
  rw [hz,mul_zero,add_zero] at h2
  exact isUnit_iff_exists_inv'.mpr ⟨_,h2⟩
theorem cast_inv (p E w n : ℕ) (hp : p.Prime) (hwE : w ≤ E) (hn : ¬ p ∣ n) :
    ZMod.castHom (pow_dvd_pow p hwE) (ZMod (p^w)) (((n:ℕ):ZMod (p^E))⁻¹) =
      ((n:ℕ):ZMod (p^w))⁻¹:=by
  have h1:=ZMod.coe_mul_inv_eq_one n (coprime_of_not_dvd hp hn E)
  have h2:=ZMod.coe_mul_inv_eq_one n (coprime_of_not_dvd hp hn w)
  have h3:=congrArg (ZMod.castHom (pow_dvd_pow p hwE) (ZMod (p^w))) h1
  rw [map_mul,map_natCast,map_one] at h3
  linear_combination (((n : ℕ) : ZMod (p ^ w))⁻¹) * h3 -
    (ZMod.castHom (pow_dvd_pow p hwE) (ZMod (p^w)) (((n:ℕ):ZMod (p^E))⁻¹)) * h2
theorem ker_mul (p E w : ℕ) (hp : p.Prime) (hwE : w ≤ E) (x : ZMod (p ^ E))
    (hx:ZMod.castHom (pow_dvd_pow p hwE) (ZMod (p^w)) x = 0) :
    ∃ y:ZMod (p^E),x = (p:ZMod (p^E))^w * y:=by
  have:NeZero (p^E):=⟨pow_ne_zero _ hp.ne_zero⟩
  have hv:(x.val:ZMod (p^w)) = 0:=by
    have:=map_natCast (ZMod.castHom (pow_dvd_pow p hwE) (ZMod (p^w))) x.val
    rw [ZMod.natCast_zmod_val] at this
    rw [← this]; exact hx
  obtain ⟨y,hy⟩:=(ZMod.natCast_eq_zero_iff _ _).1 hv
  refine ⟨(y:ZMod (p^E)),?_⟩
  rw [← ZMod.natCast_zmod_val x,hy]
  push_cast; ring
theorem blk (p E w B c : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hwE : w ≤ E) (hB : p ^ w ∣ B) :
    ∃ y:ZMod (p^E),∑ a ∈ range (p^w * c),
      (if ¬ p ∣ (B + a) then (((B + a:ℕ):ZMod (p^E))⁻¹)^2 else 0) =
        (p:ZMod (p^E))^w * y:=by
  rcases Nat.eq_zero_or_pos w with hw0 | hw1
  · subst hw0
    simp only [pow_zero,one_mul]
    exact ⟨_,rfl⟩
  apply ker_mul p E w hp hwE
  rw [map_sum]
  have hφ : ∀ a ∈ range (p ^ w * c), ZMod.castHom (pow_dvd_pow p hwE) (ZMod (p ^ w))
      (if ¬ p ∣ (B + a) then (((B + a:ℕ):ZMod (p^E))⁻¹)^2 else 0) =
      (fun i:ℕ => if ¬ p ∣ i then (((i:ℕ):ZMod (p^w))⁻¹)^2 else 0) (B + a):=by
    intro a _
    by_cases h:p ∣ B + a
    · simp [h]
    · simp only [h, not_false_eq_true, if_true, map_pow]
      rw [cast_inv p E w (B + a) hp hwE h]
  rw [sum_congr rfl hφ]
  have hper:∀ i,(fun i:ℕ => if ¬ p ∣ i then (((i:ℕ):ZMod (p^w))⁻¹)^2 else 0) (p^w + i) =
      (fun i:ℕ => if ¬ p ∣ i then (((i:ℕ):ZMod (p^w))⁻¹)^2 else 0) i:=by
    intro i
    have e:p ∣ p^w + i ↔ p ∣ i:=Nat.dvd_add_right (dvd_pow_self p (by omega))
    simp only [e,Nat.cast_add,ZMod.natCast_self,zero_add]
  rw [periodic_sum (fun i : ℕ => if ¬ p ∣ i then (((i : ℕ) : ZMod (p ^ w))⁻¹) ^ 2 else 0)
    (p^w) hper B c hB]
  have h0 : ∑ a ∈ range (p ^ w), (fun i : ℕ => if ¬ p ∣ i then (((i : ℕ) : ZMod (p ^ w))⁻¹) ^ 2 else 0) a
      = 0:=by
    simp only
    rw [← sum_filter]
    exact filter_inv_sq_sum p w hp h5 hw1
  rw [h0,smul_zero]
end OMA.SisterSeed
namespace OMA.SisterSeed
open Finset
theorem reflect_gen {M : Type*} [CommMonoid M] (p Y : ℕ) (hpY : p ∣ Y) (f : ℕ → M) :
    ∏ i ∈ (range Y).filter (fun i => ¬ p ∣ i),f (Y - i) =
      ∏ i ∈ (range Y).filter (fun i => ¬ p ∣ i),f i:=by
  have key:∀ a ∈ (range Y).filter (fun i => ¬ p ∣ i),
      Y - a ∈ (range Y).filter (fun i => ¬ p ∣ i):=by
    intro a ha
    rw [mem_filter,mem_range] at ha ⊢
    have ha0:a ≠ 0:=by rintro rfl; exact ha.2 (dvd_zero p)
    refine ⟨by omega,fun hd => ha.2 ?_⟩
    have:=Nat.dvd_sub hpY hd
    rwa [Nat.sub_sub_self ha.1.le] at this
  refine prod_nbij' (fun i => Y - i) (fun i => Y - i) key key ?_ ?_ (fun _ _ => rfl)
  · intro a ha
    rw [mem_filter,mem_range] at ha
    omega
  · intro a ha
    rw [mem_filter,mem_range] at ha
    omega
theorem core_gen (p E u w c : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (X : ℤ) (hX : (p : ℤ) ∣ X)
    (hw1:1 ≤ w) (hwE:w ≤ E) (hu1:E ≤ u + w) (hu2:E ≤ 2 * u)
    (hT:(p:ℤ)^u ∣ X * (X + ((p^w * c:ℕ):ℤ))) :
    (p : ℤ) ^ E ∣ ∏ i ∈ (range (p ^ w * c)).filter (fun i => ¬ p ∣ i), (X + (i : ℤ)) -
      ∏ i ∈ (range (p^w * c)).filter (fun i => ¬ p ∣ i),(i:ℤ):=by
  set Y:=p^w * c with hY
  have hpY:p ∣ Y:=Dvd.dvd.mul_right (dvd_pow_self p (by omega)) c
  set U:=(range Y).filter (fun i => ¬ p ∣ i) with hU
  have memU:∀ i ∈ U,i < Y ∧ ¬ p ∣ i:=by
    intro i hi; rw [hU,mem_filter,mem_range] at hi; exact hi
  have memU':∀ i ∈ U,¬ p ∣ Y - i:=by
    intro i hi hd
    have h:=memU i hi
    have:=Nat.dvd_sub hpY hd
    rw [Nat.sub_sub_self h.1.le] at this
    exact h.2 this
  have hGF:¬ (p:ℤ) ∣ (∏ i ∈ U,(X + (i:ℤ))) + ∏ i ∈ U,(i:ℤ):=by
    have:Fact p.Prime:=⟨hp⟩
    intro hd
    have h0:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hd
    have hX0:((X:ℤ):ZMod p) = 0:=(ZMod.intCast_zmod_eq_zero_iff_dvd X p).2 hX
    push_cast at h0
    rw [hX0] at h0
    simp only [zero_add] at h0
    have hF0:(∏ i ∈ U,((i:ℕ):ZMod p)) ≠ 0:=by
      rw [prod_ne_zero_iff]
      intro i hi h
      exact (memU i hi).2 ((ZMod.natCast_eq_zero_iff i p).1 h)
    have h20:((2:ℕ):ZMod p) ≠ 0:=by
      intro h
      have:=Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).1 h)
      omega
    apply mul_ne_zero h20 hF0
    push_cast
    linear_combination h0
  have hunit:=unit_int p E hp _ hGF
  rw [show (p:ℤ)^E = ((p^E:ℕ):ℤ) by push_cast; ring,← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast at hunit ⊢
  set x:ZMod (p^E):=((X:ℤ):ZMod (p^E)) with hx
  have hz:((p:ZMod (p^E)))^E = 0:=by exact_mod_cast ZMod.natCast_self (p^E)
  obtain ⟨τ,hτ⟩:=hT
  have hTz:x * (x + ((Y:ℕ):ZMod (p^E))) = (p:ZMod (p^E))^u * (τ:ZMod (p^E)):=by
    have:=congrArg (Int.cast:ℤ → ZMod (p^E)) hτ
    push_cast at this
    rw [hx]
    push_cast
    exact this
  set T:=x * (x + ((Y:ℕ):ZMod (p^E))) with hTdef
  have hT2:T^2 = 0:=by
    have h2u:(p:ZMod (p^E))^(2 * u) = 0:=pow_eq_zero_of_le hu2 hz
    rw [hTz]
    calc ((p : ZMod (p ^ E)) ^ u * (τ : ZMod (p ^ E))) ^ 2
        = (p:ZMod (p^E))^(2 * u) * (τ:ZMod (p^E))^2:=by ring
      _ = 0:=by rw [h2u,zero_mul]
  have hTw:T * (p:ZMod (p^E))^w = 0:=by
    have huw:(p:ZMod (p^E))^(u + w) = 0:=pow_eq_zero_of_le hu1 hz
    rw [hTz]
    calc (p : ZMod (p ^ E)) ^ u * (τ : ZMod (p ^ E)) * (p : ZMod (p ^ E)) ^ w
        = (p:ZMod (p^E))^(u + w) * (τ:ZMod (p^E)):=by ring
      _ = 0:=by rw [huw,zero_mul]
  have hcast:∀ i ∈ U,((Y - i:ℕ):ZMod (p^E)) = ((Y:ℕ):ZMod (p^E)) - (i:ZMod (p^E)):=by
    intro i hi
    rw [Nat.cast_sub (memU i hi).1.le]
  set G:=∏ i ∈ U,(x + ((i:ℕ):ZMod (p^E))) with hG
  set F:=∏ i ∈ U,((i:ℕ):ZMod (p^E)) with hF
  have hG2:G * G = ∏ i ∈ U,(((i:ℕ):ZMod (p^E)) * ((Y - i:ℕ):ZMod (p^E)) + T):=by
    have hr:=reflect_gen p Y hpY (fun i => x + ((i:ℕ):ZMod (p^E)))
    nth_rewrite 2 [hG]
    rw [← hr,hG,← prod_mul_distrib]
    apply prod_congr rfl
    intro i hi
    rw [hcast i hi,hTdef]
    ring
  have hF2:F * F = ∏ i ∈ U,(((i:ℕ):ZMod (p^E)) * ((Y - i:ℕ):ZMod (p^E))):=by
    have hr:=reflect_gen p Y hpY (fun i => ((i:ℕ):ZMod (p^E)))
    nth_rewrite 2 [hF]
    rw [← hr,hF,← prod_mul_distrib]
  have hinv:∀ i ∈ U,((i:ℕ):ZMod (p^E)) * ((i:ℕ):ZMod (p^E))⁻¹ = 1 :=
    fun i hi => ZMod.coe_mul_inv_eq_one i (coprime_of_not_dvd hp (memU i hi).2 E)
  have hinv':∀ i ∈ U,((Y - i:ℕ):ZMod (p^E)) * ((Y - i:ℕ):ZMod (p^E))⁻¹ = 1 :=
    fun i hi => ZMod.coe_mul_inv_eq_one (Y - i) (coprime_of_not_dvd hp (memU' i hi) E)
  have hsq:G * G = F * F:=by
    rw [hG2, hF2, prod_add_sq (fun i : ℕ => ((i : ℕ) : ZMod (p ^ E)) * ((Y - i : ℕ) : ZMod (p ^ E)))
      (fun i:ℕ => ((i:ℕ):ZMod (p^E))⁻¹ * ((Y - i:ℕ):ZMod (p^E))⁻¹) T hT2 U]
    · have hb : ∀ i ∈ U, ((i : ℕ) : ZMod (p ^ E))⁻¹ * ((Y - i : ℕ) : ZMod (p ^ E))⁻¹ =
          -(((i : ℕ) : ZMod (p ^ E))⁻¹) ^ 2 +
            ((Y:ℕ):ZMod (p^E)) * ((((i:ℕ):ZMod (p^E))⁻¹)^2 * ((Y - i:ℕ):ZMod (p^E))⁻¹):=by
        intro i hi
        have h1:=hinv i hi
        have h2:=hinv' i hi
        have h3:=hcast i hi
        linear_combination (-(((i : ℕ) : ZMod (p ^ E))⁻¹ * ((Y - i : ℕ) : ZMod (p ^ E))⁻¹)) * h1
          - (((i:ℕ):ZMod (p^E))⁻¹)^2 * h2
          + ((((i:ℕ):ZMod (p^E))⁻¹)^2 * ((Y - i:ℕ):ZMod (p^E))⁻¹) * h3
      rw [sum_congr rfl hb,sum_add_distrib,← mul_sum,sum_neg_distrib]
      obtain ⟨y,hy⟩:=blk p E w 0 c hp h5 hwE (dvd_zero _)
      rw [← hY] at hy
      simp only [zero_add] at hy
      have hs:∑ i ∈ U,(((i:ℕ):ZMod (p^E))⁻¹)^2 = (p:ZMod (p^E))^w * y:=by
        rw [hU,sum_filter]; exact hy
      have hYc:((Y:ℕ):ZMod (p^E)) = (p:ZMod (p^E))^w * (c:ZMod (p^E)):=by
        rw [hY]; push_cast; ring
      rw [hs,hYc]
      linear_combination (-y + (c:ZMod (p^E)) * ∑ i ∈ U,
        (((i:ℕ):ZMod (p^E))⁻¹)^2 * ((Y - i:ℕ):ZMod (p^E))⁻¹) *
        (∏ i ∈ U,(((i:ℕ):ZMod (p^E)) * ((Y - i:ℕ):ZMod (p^E)))) * hTw
    · intro i hi
      have h1:=hinv i hi
      have h2:=hinv' i hi
      linear_combination (((Y - i:ℕ):ZMod (p^E)) * ((Y - i:ℕ):ZMod (p^E))⁻¹) * h1 + h2
  have hprod:(G - F) * (G + F) = 0:=by linear_combination hsq
  exact (hunit.mul_left_eq_zero).1 hprod
end OMA.SisterSeed
namespace OMA.SisterSeed
open Finset
theorem pow_dvd_of_mul {p a b x k' : ℕ} (hp : p.Prime) (h : p ^ (a + b) ∣ x * (p ^ a * k'))
    (hk':¬ p ∣ k'):p^b ∣ x:=by
  rw [pow_add,show x * (p^a * k') = p^a * (x * k') by ring] at h
  have h2:=Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos a) h
  exact Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.symm (coprime_of_not_dvd hp hk' b)) h2
theorem filter_mul_succ (p k : ℕ) :
    (range (p * k + 1)).filter (fun i => ¬ p ∣ i) = (range (p * k)).filter (fun i => ¬ p ∣ i):=by
  rw [range_add_one,filter_insert,if_neg (not_not.mpr (dvd_mul_right p k))]
theorem int_coprime_F (p E Y : ℕ) (hp : p.Prime) :
    IsCoprime (∏ i ∈ (range Y).filter (fun i => ¬ p ∣ i),(i:ℤ)) ((p:ℤ)^E):=by
  apply IsCoprime.prod_left
  intro i hi
  rw [mem_filter] at hi
  have:=Nat.isCoprime_iff_coprime.2 (coprime_of_not_dvd hp hi.2 E)
  push_cast at this
  exact this
theorem partA (p s M k : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hs : 1 ≤ s) (hM : 0 < M)
    (hMs:p^(s - 1) ∣ M) :
    (p : ℤ) ^ (3 * s) ∣
      ((((p * M).choose (p * k) * (p * M - 1).choose (p * k) * (p * M + p * k - 1).choose (p * k)
       :ℕ):ℤ)) - (((M.choose k * (M - 1).choose k * (M + k - 1).choose k:ℕ):ℤ)):=by
  rcases le_or_gt M k with hk | hk
  · have h1:(p * M - 1).choose (p * k) = 0:=by
      apply Nat.choose_eq_zero_of_lt
      have:p * M ≤ p * k:=Nat.mul_le_mul_left p hk
      have:=Nat.mul_pos hp.pos hM
      omega
    have h2:(M - 1).choose k = 0:=Nat.choose_eq_zero_of_lt (by omega)
    simp [h1,h2]
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · subst hk0; simp
  obtain ⟨a,k',hk',hkk⟩:=Nat.exists_eq_pow_mul_and_not_dvd hk0.ne' p hp.one_lt.ne'
  set σ:=min (a + 1) s with hσ
  have hσ1:1 ≤ σ:=by omega
  have hσs:σ ≤ s:=by omega
  have hσa:σ ≤ a + 1:=by omega
  have hid:=term_id p M k hp.pos hM hk
  rw [filter_mul_succ] at hid
  have hpk:p * k = p^σ * (p^(a + 1 - σ) * k'):=by
    rw [hkk,← mul_assoc (p^σ),← pow_add,show σ + (a + 1 - σ) = a + 1 by omega,pow_succ]; ring
  rw [hpk] at hid
  set U:=(range (p^σ * (p^(a + 1 - σ) * k'))).filter (fun i => ¬ p ∣ i) with hU
  set F:=∏ i ∈ U,(i:ℤ) with hF
  set Q:=∏ i ∈ U,((p:ℤ) * M - (i:ℤ)) with hQ
  set R:=∏ i ∈ U,((p:ℤ) * M + (i:ℤ)) with hR
  set Q':=∏ i ∈ U,(-((p:ℤ) * M) + (i:ℤ)) with hQ'
  have hQQ:Q^2 = Q'^2:=by
    rw [hQ,hQ',← prod_pow,← prod_pow]
    apply prod_congr rfl
    intro i _; ring
  have hpsN:(p:ℤ)^s ∣ (p:ℤ) * M:=by
    obtain ⟨d,hd⟩:=hMs
    refine ⟨d,?_⟩
    rw [hd]; push_cast
    rw [← mul_assoc,← pow_succ',show s - 1 + 1 = s by omega]
  have hpσN:(p:ℤ)^σ ∣ (p:ℤ) * M:=(pow_dvd_pow (p:ℤ) hσs).trans hpsN
  have hpσY:(p:ℤ)^σ ∣ (((p^σ * (p^(a + 1 - σ) * k')):ℕ):ℤ):=by
    push_cast; exact dvd_mul_right _ _
  have hpX:(p:ℤ) ∣ (p:ℤ) * M:=dvd_mul_right _ _
  have hR' := core_gen p (s + 2 * σ) (s + σ) σ (p ^ (a + 1 - σ) * k') hp h5 ((p : ℤ) * M) hpX
    hσ1 (by omega) (by omega) (by omega)
    (by rw [pow_add]; exact mul_dvd_mul hpsN (dvd_add hpσN hpσY))
  have hQ'' := core_gen p (s + 2 * σ) (s + σ) σ (p ^ (a + 1 - σ) * k') hp h5 (-((p : ℤ) * M))
    ((dvd_neg).2 hpX) hσ1 (by omega) (by omega) (by omega)
    (by rw [pow_add]; exact mul_dvd_mul ((dvd_neg).2 hpsN) (dvd_add ((dvd_neg).2 hpσN) hpσY))
  rw [← hU,← hF] at hR' hQ''
  rw [← hR] at hR'
  rw [← hQ'] at hQ''
  have hmain:(p:ℤ)^(s + 2 * σ) ∣ Q^2 * R - F^3:=by
    have:Q^2 * R - F^3 = (Q' - F) * ((Q' + F) * R) + F^2 * (R - F):=by rw [hQQ]; ring
    rw [this]
    exact dvd_add (Dvd.dvd.mul_right hQ'' _) (Dvd.dvd.mul_left hR' _)
  have htM : (p : ℤ) ^ (2 * (s - σ)) ∣
      (((M.choose k * (M - 1).choose k * (M + k - 1).choose k:ℕ):ℤ)):=by
    rcases eq_or_lt_of_le hσs with heq | hlt
    · rw [heq,Nat.sub_self,mul_zero,pow_zero]; exact one_dvd _
    have hσa':σ = a + 1:=by omega
    have hsplit:s - 1 = a + (s - σ):=by omega
    have hMs':p^(a + (s - σ)) ∣ M:=hsplit ▸ hMs
    have h1:p^(s - σ) ∣ M.choose k:=by
      have e:=Nat.add_one_mul_choose_eq (M - 1) (k - 1)
      rw [show M - 1 + 1 = M by omega,show k - 1 + 1 = k by omega] at e
      refine pow_dvd_of_mul (a:=a) (k':=k') hp ?_ hk'
      rw [← hkk,← e]
      exact Dvd.dvd.mul_right hMs' _
    have h2:p^(s - σ) ∣ (M + k - 1).choose k:=by
      have e:=Nat.choose_succ_right_eq (M + k - 1) (k - 1)
      rw [show k - 1 + 1 = k by omega,show M + k - 1 - (k - 1) = M by omega] at e
      refine pow_dvd_of_mul (a:=a) (k':=k') hp ?_ hk'
      rw [← hkk,e]
      exact Dvd.dvd.mul_left hMs' _
    have h3:p^(2 * (s - σ)) ∣ M.choose k * (M - 1).choose k * (M + k - 1).choose k:=by
      rw [two_mul,pow_add]
      exact mul_dvd_mul (Dvd.dvd.mul_right h1 _) h2
    exact_mod_cast Int.natCast_dvd_natCast.2 h3
  have htot : (p : ℤ) ^ (3 * s) ∣
      ((((p * M).choose (p * k) * (p * M - 1).choose (p * k) * (p * M + p * k - 1).choose (p * k)
       :ℕ):ℤ) - (((M.choose k * (M - 1).choose k * (M + k - 1).choose k:ℕ):ℤ))) * F^3:=by
    rw [show 3 * s = 2 * (s - σ) + (s + 2 * σ) by omega,pow_add]
    rw [hpk]
    have : ((((p * M).choose (p ^ σ * (p ^ (a + 1 - σ) * k')) * (p * M - 1).choose (p ^ σ * (p ^ (a + 1 - σ) * k'))
        * (p * M + p^σ * (p^(a + 1 - σ) * k') - 1).choose (p^σ * (p^(a + 1 - σ) * k')):ℕ):ℤ)
        - (((M.choose k * (M - 1).choose k * (M + k - 1).choose k:ℕ):ℤ))) * F^3 =
        (((M.choose k * (M - 1).choose k * (M + k - 1).choose k:ℕ):ℤ)) * (Q^2 * R - F^3):=by
      rw [sub_mul,hid]; ring
    rw [this]
    exact mul_dvd_mul htM hmain
  have hcop:IsCoprime (F^3) ((p:ℤ)^(3 * s)):=by
    have:=int_coprime_F p (3 * s) (p^σ * (p^(a + 1 - σ) * k')) hp
    rw [← hU,← hF] at this
    exact this.pow_left
  exact hcop.symm.dvd_of_dvd_mul_right htot
end OMA.SisterSeed
namespace OMA.SisterSeed
open Finset
theorem ch_succ_int (n k : ℕ) :
    ((n.choose (k + 1):ℕ):ℤ) * ((k:ℤ) + 1) = ((n.choose k:ℕ):ℤ) * ((n:ℤ) - k):=by
  rcases le_or_gt k n with h | h
  · have := Nat.choose_succ_right_eq n k
    have hc:((n - k:ℕ):ℤ) = (n:ℤ) - k:=by push_cast [Nat.cast_sub h]; ring
    rw [← hc]
    exact_mod_cast this
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega : n < k + 1)]
    simp
theorem t_id (N j : ℕ) (hN : 0 < N) (hj : 0 < j) :
    ((N.choose j * (N - 1).choose j * (N + j - 1).choose j:ℕ):ℤ) * (j:ℤ)^3 =
      (N : ℤ) ^ 2 * ((N : ℤ) - j) *
        ((((N - 1).choose (j - 1))^2 * (N + (j - 1)).choose (j - 1):ℕ):ℤ):=by
  have a:=Nat.add_one_mul_choose_eq (N - 1) (j - 1)
  rw [show N - 1 + 1 = N by omega,show j - 1 + 1 = j by omega] at a
  have a':(N:ℤ) * (((N - 1).choose (j - 1):ℕ):ℤ) = ((N.choose j:ℕ):ℤ) * (j:ℤ):=by
    exact_mod_cast a
  have b:=ch_succ_int (N - 1) (j - 1)
  rw [show j - 1 + 1 = j by omega] at b
  have hj1:((j - 1:ℕ):ℤ) = (j:ℤ) - 1:=by rw [Nat.cast_sub hj]; simp
  have hN1:((N - 1:ℕ):ℤ) = (N:ℤ) - 1:=by rw [Nat.cast_sub hN]; simp
  rw [hj1,hN1] at b
  have c:=Nat.choose_succ_right_eq (N + j - 1) (j - 1)
  rw [show j - 1 + 1 = j by omega,show N + j - 1 - (j - 1) = N by omega,
    show N + j - 1 = N + (j - 1) by omega] at c
  have c':(((N + (j - 1)).choose j:ℕ):ℤ) * (j:ℤ) =
      (((N + (j - 1)).choose (j - 1):ℕ):ℤ) * (N:ℤ):=by exact_mod_cast c
  rw [show N + j - 1 = N + (j - 1) by omega]
  push_cast
  set A:=(((N - 1).choose (j - 1):ℕ):ℤ)
  set B:=(((N + (j - 1)).choose (j - 1):ℕ):ℤ)
  linear_combination (((N - 1).choose j : ℤ) * (j : ℤ) * (((N + (j - 1)).choose j : ℤ) * (j : ℤ))) * (-a')
    + ((N:ℤ) * A * (((N + (j - 1)).choose j:ℤ) * (j:ℤ))) * b
    + ((N:ℤ) * A * (A * ((N:ℤ) - j))) * c'
theorem K_rec (p M' t x : ℕ) (hp : p.Prime) (hM : 0 < M') (ht : p ^ t ∣ p * M') :
    (p : ℤ) ^ t ∣ ((((p * M' - 1).choose x) ^ 2 * (p * M' + x).choose x : ℕ) : ℤ) -
      ((((M' - 1).choose (x / p))^2 * (M' + x / p).choose (x / p):ℕ):ℤ):=by
  have ha:=choose_sub_id p M' hM hp.pos x
  have hb:=choose_add_id p M' x
  rw [show (p:ℤ)^t = ((p^t:ℕ):ℤ) by push_cast; ring,← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hN:((p:ZMod (p^t)) * (M':ZMod (p^t))) = 0:=by
    have:=(ZMod.natCast_eq_zero_iff (p * M') (p^t)).2 ht
    push_cast at this; exact this
  have ha2:=congrArg (Int.cast:ℤ → ZMod (p^t)) ha
  have hb2:=congrArg (Int.cast:ℤ → ZMod (p^t)) hb
  push_cast at ha2 hb2
  rw [hN] at ha2 hb2
  simp only [zero_sub,zero_add] at ha2 hb2
  have hQ:(∏ i ∈ (range (x + 1)).filter (fun i => ¬ p ∣ i),(-((i:ℕ):ZMod (p^t))))^2 =
      (∏ i ∈ (range (x + 1)).filter (fun i => ¬ p ∣ i),((i:ℕ):ZMod (p^t)))^2:=by
    rw [← prod_pow,← prod_pow]
    apply prod_congr rfl
    intro i _; ring
  have hu:=isUnit_F p t (x + 1) hp
  set P:=∏ i ∈ (range (x + 1)).filter (fun i => ¬ p ∣ i),((i:ℕ):ZMod (p^t))
  set Q:=∏ i ∈ (range (x + 1)).filter (fun i => ¬ p ∣ i),(-((i:ℕ):ZMod (p^t)))
  push_cast
  have : ((((p * M' - 1).choose x : ℕ) : ZMod (p ^ t)) ^ 2 * (((p * M' + x).choose x : ℕ) : ZMod (p ^ t))
      - (((M' - 1).choose (x / p):ℕ):ZMod (p^t))^2 * (((M' + x / p).choose (x / p):ℕ):ZMod (p^t)))
      * P^3 = 0:=by
    linear_combination ((((p * M' - 1).choose x : ℕ) : ZMod (p ^ t)) * P
        * (((p * M' + x).choose x:ℕ):ZMod (p^t)) * P
        + (((M' - 1).choose (x / p):ℕ):ZMod (p^t)) * Q * (((p * M' + x).choose x:ℕ):ZMod (p^t)) * P) * ha2
      + ((((M' - 1).choose (x / p):ℕ):ZMod (p^t)) * Q)^2 * hb2
      + (((M' - 1).choose (x / p):ℕ):ZMod (p^t))^2 * (((M' + x / p).choose (x / p):ℕ):ZMod (p^t)) * P * hQ
  exact ((hu.pow 3).mul_left_eq_zero).1 this
end OMA.SisterSeed
namespace OMA.SisterSeed
open Finset
theorem pow_self_zero (p s:ℕ):(p:ZMod (p^s))^s = 0:=by
  rw [← Nat.cast_pow,ZMod.natCast_self]
theorem tele_base (p s m : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (G : ℕ → ZMod (p ^ s)) :
    ∑ j ∈ range (p^s * m),
      (if ¬ p ∣ j then (((j:ℕ):ZMod (p^s))⁻¹)^2 else 0) * G (j / p^s) = 0:=by
  rw [sum_mul_blocks]
  apply sum_eq_zero
  intro l _
  have hpos:0 < p^s:=pow_pos hp.pos s
  have e:∀ a ∈ range (p^s),(p^s * l + a) / p^s = l:=by
    intro a ha
    rw [Nat.mul_add_div hpos,Nat.div_eq_of_lt (mem_range.1 ha),add_zero]
  rw [sum_congr rfl (fun a ha => by rw [e a ha]),← sum_mul]
  obtain ⟨y,hy⟩:=blk p s s (p^s * l) 1 hp h5 le_rfl (dvd_mul_right _ _)
  rw [mul_one] at hy
  rw [hy,pow_self_zero,zero_mul,zero_mul]
theorem tele_step (p s m u : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hu : u + 1 ≤ s)
    (K:ℕ → ℕ → ZMod (p^s))
    (hK:∀ l,∃ z,K (m * p^(u + 1)) l - K (m * p^u) (l / p) = (p:ZMod (p^s))^(u + 1) * z) :
    ∑ j ∈ range (p^s * m),
      (if ¬ p ∣ j then (((j:ℕ):ZMod (p^s))⁻¹)^2 else 0) * K (m * p^(u + 1)) (j / p^(s - (u + 1))) =
    ∑ j ∈ range (p^s * m),
      (if ¬ p ∣ j then (((j:ℕ):ZMod (p^s))⁻¹)^2 else 0) * K (m * p^u) (j / p^(s - u)):=by
  rw [← sub_eq_zero,← sum_sub_distrib]
  have hN:p^s * m = p^(s - (u + 1)) * (m * p^(u + 1)):=by
    rw [mul_comm m,← mul_assoc,← pow_add,show s - (u + 1) + (u + 1) = s by omega]
  rw [hN,sum_mul_blocks]
  apply sum_eq_zero
  intro l _
  have hpos:0 < p^(s - (u + 1)):=pow_pos hp.pos _
  have e1:∀ a ∈ range (p^(s - (u + 1))),(p^(s - (u + 1)) * l + a) / p^(s - (u + 1)) = l:=by
    intro a ha
    rw [Nat.mul_add_div hpos,Nat.div_eq_of_lt (mem_range.1 ha),add_zero]
  have e2:∀ a ∈ range (p^(s - (u + 1))),(p^(s - (u + 1)) * l + a) / p^(s - u) = l / p:=by
    intro a ha
    rw [show s - u = s - (u + 1) + 1 by omega,pow_succ,← Nat.div_div_eq_div_mul,e1 a ha]
  rw [sum_congr rfl (fun a ha => by rw [← mul_sub,e1 a ha,e2 a ha]),← sum_mul]
  obtain ⟨z,hz⟩:=hK l
  obtain ⟨y,hy⟩:=blk p s (s - (u + 1)) (p^(s - (u + 1)) * l) 1 hp h5 (by omega) (dvd_mul_right _ _)
  rw [mul_one] at hy
  rw [hy,hz]
  calc (p : ZMod (p ^ s)) ^ (s - (u + 1)) * y * ((p : ZMod (p ^ s)) ^ (u + 1) * z)
      = (p:ZMod (p^s))^(s - (u + 1) + (u + 1)) * (y * z):=by rw [pow_add]; ring
    _ = 0:=by rw [show s - (u + 1) + (u + 1) = s by omega,pow_self_zero,zero_mul]
theorem telescope (p s m : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (K : ℕ → ℕ → ZMod (p ^ s))
    (hK:∀ u,u + 1 ≤ s → ∀ l,∃ z,
      K (m * p^(u + 1)) l - K (m * p^u) (l / p) = (p:ZMod (p^s))^(u + 1) * z) :
    ∑ j ∈ range (p^s * m),
      (if ¬ p ∣ j then (((j:ℕ):ZMod (p^s))⁻¹)^2 else 0) * K (m * p^s) j = 0:=by
  have key:∀ t,t ≤ s → ∑ j ∈ range (p^s * m),
      (if ¬ p ∣ j then (((j:ℕ):ZMod (p^s))⁻¹)^2 else 0) * K (m * p^t) (j / p^(s - t)) = 0:=by
    intro t
    induction t with
    | zero =>
      intro _
      simp only [pow_zero,mul_one,Nat.sub_zero]
      exact tele_base p s m hp h5 (K m)
    | succ u ih =>
      intro hu
      rw [tele_step p s m u hp h5 hu K (hK u hu)]
      exact ih (by omega)
  have:=key s le_rfl
  simpa using this
end OMA.SisterSeed
namespace OMA.SisterSeed
open Finset
theorem pred_div_of_not_dvd (p j:ℕ) (hp:0 < p) (hj:¬ p ∣ j):(j - 1) / p = j / p:=by
  have h1:j % p ≠ 0:=fun h => hj (Nat.dvd_of_mod_eq_zero h)
  have h2:j % p < p:=Nat.mod_lt j hp
  have e:j - 1 = p * (j / p) + (j % p - 1):=by
    have:=Nat.div_add_mod j p
    generalize p * (j / p) = a at this ⊢
    generalize j % p = b at this h1 ⊢
    omega
  rw [e,Nat.mul_add_div hp,Nat.div_eq_of_lt (show j % p - 1 < p by omega),add_zero]
theorem K_rec_z (p M' t x E : ℕ) (hp : p.Prime) (hM : 0 < M') (ht : p ^ t ∣ p * M') :
    ∃ z:ZMod (p^E),
      ((((p * M' - 1).choose x)^2 * (p * M' + x).choose x:ℕ):ZMod (p^E)) =
        ((((M' - 1).choose (x / p)) ^ 2 * (M' + x / p).choose (x / p) : ℕ) : ZMod (p ^ E)) +
          (p:ZMod (p^E))^t * z:=by
  obtain ⟨z,hz⟩:=K_rec p M' t x hp hM ht
  refine ⟨(z:ZMod (p^E)),?_⟩
  have h2:=congrArg (Int.cast:ℤ → ZMod (p^E)) hz
  push_cast at h2 ⊢
  linear_combination h2
theorem X_zero (p s m : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hs : 1 ≤ s) (hm : 0 < m) :
    ∑ j ∈ (range (m * p^s + 1)).filter (fun j => ¬ p ∣ j),
      (((j : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 *
        ((((m * p^s - 1).choose (j - 1))^2 * (m * p^s + (j - 1)).choose (j - 1):ℕ):ZMod (p^s)) = 0:=by
  set K : ℕ → ℕ → ZMod (p ^ s) := fun n x => ((((n - 1).choose x) ^ 2 * (n + x).choose x : ℕ) : ZMod (p ^ s))
    with hKdef
  have hN:m * p^s = p * (m * p^(s - 1)):=by
    rw [mul_left_comm,← pow_succ',show s - 1 + 1 = s by omega]
  have hM':0 < m * p^(s - 1):=Nat.mul_pos hm (pow_pos hp.pos _)
  have hsN:p^s ∣ p * (m * p^(s - 1)):=by rw [← hN]; exact dvd_mul_left _ _
  have hshift:∀ j ∈ (range (m * p^s + 1)).filter (fun j => ¬ p ∣ j),
      (((j : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 *
        ((((m * p^s - 1).choose (j - 1))^2 * (m * p^s + (j - 1)).choose (j - 1):ℕ):ZMod (p^s)) =
      (if ¬ p ∣ j then (((j:ℕ):ZMod (p^s))⁻¹)^2 else 0) * K (m * p^s) j:=by
    intro j hj
    rw [mem_filter] at hj
    rw [if_pos hj.2]
    congr 1
    simp only [hKdef]
    obtain ⟨z1,h1⟩:=K_rec_z p (m * p^(s - 1)) s (j - 1) s hp hM' hsN
    obtain ⟨z2,h2⟩:=K_rec_z p (m * p^(s - 1)) s j s hp hM' hsN
    rw [← hN,pred_div_of_not_dvd p j hp.pos hj.2] at h1
    rw [← hN] at h2
    rw [h1,h2,pow_self_zero,zero_mul,zero_mul]
  rw [sum_congr rfl hshift]
  rw [sum_filter_of_ne (fun x _ hx => by
    by_contra hc
    exact hx (by rw [if_neg (not_not.2 hc),zero_mul]))]
  rw [sum_range_succ,if_neg (not_not.2 (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) m)),
    zero_mul,add_zero]
  rw [show range (m * p^s) = range (p^s * m) by rw [mul_comm]]
  apply telescope p s m hp h5 K
  intro u hu l
  obtain ⟨z, hz⟩ := K_rec_z p (m * p ^ u) (u + 1) l s hp (Nat.mul_pos hm (pow_pos hp.pos _))
    (by rw [mul_left_comm,← pow_succ']; exact dvd_mul_left _ _)
  refine ⟨z,?_⟩
  simp only [hKdef]
  rw [show m * p^(u + 1) = p * (m * p^u) by rw [mul_left_comm,← pow_succ'],hz]
  ring
end OMA.SisterSeed
namespace OMA.SisterSeed
open Finset
theorem G0 (p s m : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hs : 1 ≤ s) (hm : 0 < m) :
    (p:ℤ)^(3 * s) ∣ ∑ j ∈ (range (m * p^s + 1)).filter (fun j => ¬ p ∣ j),
      (((m * p^s).choose j * (m * p^s - 1).choose j * (m * p^s + j - 1).choose j:ℕ):ℤ):=by
  have hN0:0 < m * p^s:=Nat.mul_pos hm (pow_pos hp.pos _)
  rw [show (p:ℤ)^(3 * s) = ((p^(3 * s):ℕ):ℤ) by push_cast; rfl,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sum]
  simp only [Int.cast_natCast]
  set X:ZMod (p^(3 * s)):=∑ j ∈ (range (m * p^s + 1)).filter (fun j => ¬ p ∣ j),
      (((j : ℕ) : ZMod (p ^ (3 * s)))⁻¹) ^ 2 *
        ((((m * p ^ s - 1).choose (j - 1)) ^ 2 * (m * p ^ s + (j - 1)).choose (j - 1) : ℕ) :
          ZMod (p^(3 * s))) with hXdef
  have hX:ZMod.castHom (pow_dvd_pow p (by omega:s ≤ 3 * s)) (ZMod (p^s)) X = 0:=by
    rw [hXdef,map_sum]
    rw [← X_zero p s m hp h5 hs hm]
    apply sum_congr rfl
    intro j hj
    rw [mem_filter] at hj
    rw [map_mul,map_pow,cast_inv p (3 * s) s j hp (by omega) hj.2,map_natCast]
  obtain ⟨y,hy⟩:=ker_mul p (3 * s) s hp (by omega) X hX
  have hNz:((m * p^s:ℕ):ZMod (p^(3 * s))) = (m:ZMod (p^(3 * s))) * (p:ZMod (p^(3 * s)))^s:=by
    push_cast; ring
  have hterm:∀ j ∈ (range (m * p^s + 1)).filter (fun j => ¬ p ∣ j),
      ((((m * p ^ s).choose j * (m * p ^ s - 1).choose j * (m * p ^ s + j - 1).choose j : ℕ)) :
        ZMod (p^(3 * s))) =
      -((m * p ^ s : ℕ) : ZMod (p ^ (3 * s))) ^ 2 * ((((j : ℕ) : ZMod (p ^ (3 * s)))⁻¹) ^ 2 *
        ((((m * p ^ s - 1).choose (j - 1)) ^ 2 * (m * p ^ s + (j - 1)).choose (j - 1) : ℕ) :
          ZMod (p^(3 * s)))) +
      ((m * p ^ s : ℕ) : ZMod (p ^ (3 * s))) ^ 3 * ((((j : ℕ) : ZMod (p ^ (3 * s)))⁻¹) ^ 3 *
        ((((m * p ^ s - 1).choose (j - 1)) ^ 2 * (m * p ^ s + (j - 1)).choose (j - 1) : ℕ) :
          ZMod (p^(3 * s)))):=by
    intro j hj
    rw [mem_filter] at hj
    have hj0:0 < j:=Nat.pos_of_ne_zero (fun h => hj.2 (h ▸ dvd_zero p))
    have h:=congrArg (Int.cast:ℤ → ZMod (p^(3 * s))) (t_id (m * p^s) j hN0 hj0)
    simp only [Int.cast_mul,Int.cast_pow,Int.cast_natCast,Int.cast_sub] at h
    have hu:((j:ℕ):ZMod (p^(3 * s))) * ((j:ℕ):ZMod (p^(3 * s)))⁻¹ = 1 :=
      ZMod.coe_mul_inv_eq_one j (coprime_of_not_dvd hp hj.2 _)
    set T := ((((m * p ^ s).choose j * (m * p ^ s - 1).choose j * (m * p ^ s + j - 1).choose j : ℕ)) :
        ZMod (p^(3 * s)))
    set Kc := ((((m * p ^ s - 1).choose (j - 1)) ^ 2 * (m * p ^ s + (j - 1)).choose (j - 1) : ℕ) :
          ZMod (p^(3 * s)))
    set Nz:=((m * p^s:ℕ):ZMod (p^(3 * s)))
    set J:=((j:ℕ):ZMod (p^(3 * s)))
    linear_combination (-T * ((J * J⁻¹)^2 + J * J⁻¹ + 1) - Nz^2 * Kc * (J⁻¹)^2) * hu + (J⁻¹)^3 * h
  rw [sum_congr rfl hterm,sum_add_distrib,← mul_sum,← mul_sum,← hXdef,hy,hNz]
  have h0:(p:ZMod (p^(3 * s)))^(3 * s) = 0:=pow_self_zero p (3 * s)
  calc -((m : ZMod (p ^ (3 * s))) * (p : ZMod (p ^ (3 * s))) ^ s) ^ 2 * ((p : ZMod (p ^ (3 * s))) ^ s * y) +
      ((m : ZMod (p ^ (3 * s))) * (p : ZMod (p ^ (3 * s))) ^ s) ^ 3 *
        ∑ j ∈ (range (m * p^s + 1)).filter (fun j => ¬ p ∣ j),((((j:ℕ):ZMod (p^(3 * s)))⁻¹)^3 *
        ((((m * p ^ s - 1).choose (j - 1)) ^ 2 * (m * p ^ s + (j - 1)).choose (j - 1) : ℕ) :
          ZMod (p^(3 * s))))
      = (p : ZMod (p ^ (3 * s))) ^ (3 * s) * (-(m : ZMod (p ^ (3 * s))) ^ 2 * y +
        (m:ZMod (p^(3 * s)))^3 *
        ∑ j ∈ (range (m * p^s + 1)).filter (fun j => ¬ p ∣ j),((((j:ℕ):ZMod (p^(3 * s)))⁻¹)^3 *
        ((((m * p ^ s - 1).choose (j - 1)) ^ 2 * (m * p ^ s + (j - 1)).choose (j - 1) : ℕ) :
          ZMod (p^(3 * s))))):=by ring
    _ = 0:=by rw [h0,zero_mul]
theorem seed_strong (p s m : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hs : 1 ≤ s) (hm : 0 < m) :
    (p : ℤ) ^ (3 * s) ∣
      ((∑ j ∈ range (m * p^s + 1),
          (m * p^s).choose j * (m * p^s - 1).choose j * (m * p^s + j - 1).choose j:ℕ):ℤ) -
      ((∑ j ∈ range (m * p^(s - 1) + 1),
          (m * p^(s - 1)).choose j * (m * p^(s - 1) - 1).choose j * (m * p^(s - 1) + j - 1).choose j
         :ℕ):ℤ):=by
  have hG:=G0 p s m hp h5 hs hm
  set M:=m * p^(s - 1) with hMdef
  have hM:0 < M:=Nat.mul_pos hm (pow_pos hp.pos _)
  have hN:m * p^s = p * M:=by
    rw [hMdef,mul_left_comm,← pow_succ',show s - 1 + 1 = s by omega]
  rw [hN] at hG ⊢
  rw [Nat.cast_sum,Nat.cast_sum,
    split_sum p M hp.pos (fun j => (((p * M).choose j * (p * M - 1).choose j * (p * M + j - 1).choose j:ℕ):ℤ))]
  rw [show ∀ a b c:ℤ,a + b - c = (a - c) + b by intros; ring,← sum_sub_distrib]
  refine dvd_add (dvd_sum fun k _ => ?_) hG
  exact partA p s M k hp h5 hs hM (dvd_mul_left _ _)
theorem seed_full : ∀ p : ℕ, p.Prime → ∀ m s : ℕ, 0 < m → 0 < s →
    (p : ℤ) ^ (if 7 ≤ p then 3 * s else s) ∣
      ((∑ j ∈ range (m * p^s + 1),
          (m * p^s).choose j * (m * p^s - 1).choose j * (m * p^s + j - 1).choose j:ℕ):ℤ) -
      ((∑ j ∈ range (m * p^(s - 1) + 1),
          (m * p^(s - 1)).choose j * (m * p^(s - 1) - 1).choose j * (m * p^(s - 1) + j - 1).choose j
         :ℕ):ℤ):=by
  intro p hp m s hm hs
  split_ifs with h7
  · exact seed_strong p s m hp (by omega) hs hm
  · have hM : 0 < m * p ^ (s - 1) := Nat.mul_pos hm (pow_pos hp.pos _)
    have hN:m * p^s = p * (m * p^(s - 1)):=by
      rw [mul_left_comm,← pow_succ',show s - 1 + 1 = s by omega]
    have:=seed_modE p (m * p^(s - 1)) s hp hM (by rw [← hN]; exact dvd_mul_left _ _)
    rw [← hN] at this
    push_cast at this
    exact_mod_cast this
end OMA.SisterSeed
namespace OMA.SisterRank1
open Finset
open scoped Nat
theorem cq (N a b : ℕ) (h : N = a + b) :
    (N.choose a:ℚ) = (N !:ℚ) / ((a !:ℚ) * (b !:ℚ)):=by
  subst h; exact Nat.cast_add_choose ℚ
theorem f1 (N x:ℕ) (h:N = x + 1):(N !:ℚ) = ((x:ℚ) + 1) * (x !:ℚ):=by
  subst h; rw [Nat.factorial_succ]; push_cast; ring
theorem f2 (N x : ℕ) (h : N = x + 2) :
    (N !:ℚ) = ((x:ℚ) + 2) * ((x:ℚ) + 1) * (x !:ℚ):=by
  subst h; rw [show x + 2 = x + 1 + 1 from rfl,Nat.factorial_succ,Nat.factorial_succ]; push_cast; ring
theorem f0 (N x:ℕ) (h:N = x):(N !:ℚ) = (x !:ℚ):=by subst h; rfl
theorem Gt_ex:∃ f:ℕ → ℕ → ℚ,∀ n:ℕ,f n 0 = 0 ∧ ∀ k:ℕ,f n (k + 1) = ((n + 1).choose k:ℚ)^2 * ((n + k + 1).choose k:ℚ) * (-11 * (n:ℚ)^2 + (6 * (k:ℚ) - 31) * n + (k:ℚ)^2 + 9 * k - 22) :=
  ⟨fun n k => match k with
    | 0 => 0
    | k + 1 => ((n + 1).choose k:ℚ)^2 * ((n + k + 1).choose k:ℚ) * (-11 * (n:ℚ)^2 + (6 * (k:ℚ) - 31) * n + (k:ℚ)^2 + 9 * k - 22),fun _ => ⟨rfl,fun _ => rfl⟩⟩
theorem Gt_zero (n:ℕ):Classical.choose Gt_ex n 0 = 0:=(Classical.choose_spec Gt_ex n).1
theorem Gt_succ (n k:ℕ):Classical.choose Gt_ex n (k + 1) = ((n + 1).choose k:ℚ)^2 * ((n + k + 1).choose k:ℚ) * (-11 * (n:ℚ)^2 + (6 * (k:ℚ) - 31) * n + (k:ℚ)^2 + 9 * k - 22):=(Classical.choose_spec Gt_ex n).2 k
theorem wz_term (n k : ℕ) :
    ((n : ℚ) + 2) ^ 2 * ((n + 2).choose k : ℚ) ^ 2 * ((n + 2 + k).choose k : ℚ)
      - (11 * ((n : ℚ) + 1) ^ 2 + 11 * ((n : ℚ) + 1) + 3) * ((n + 1).choose k : ℚ) ^ 2 *
          ((n + 1 + k).choose k:ℚ)
      - ((n:ℚ) + 1)^2 * (n.choose k:ℚ)^2 * ((n + k).choose k:ℚ)
      = (Classical.choose Gt_ex) n (k + 1) - (Classical.choose Gt_ex) n k:=by
  rcases k with _ | j
  · simp [Gt_zero,Gt_succ]; ring
  · simp only [Gt_zero, Gt_succ]
    rcases (by omega:j + 1 ≤ n ∨ j = n ∨ j = n + 1 ∨ n + 2 ≤ j) with h | h | h | h
    · obtain ⟨t, ht⟩ : ∃ t, n = j + 1 + t := ⟨n - (j + 1), by omega⟩
      rw [cq (n + 2) (j + 1) (t + 2) (by omega),cq (n + 2 + (j + 1)) (j + 1) (n + 2) (by omega),
        cq (n + 1) (j + 1) (t + 1) (by omega),cq (n + 1 + (j + 1)) (j + 1) (n + 1) (by omega),
        cq n (j + 1) t (by omega),cq (n + (j + 1)) (j + 1) n (by omega),
        cq (n + (j + 1) + 1) (j + 1) (n + 1) (by omega),cq (n + 1) j (t + 2) (by omega),
        cq (n + j + 1) j (n + 1) (by omega)]
      rw [f2 (n + 2) n rfl,f1 (n + 1) n rfl,f1 (j + 1) j rfl,f2 (t + 2) t rfl,f1 (t + 1) t rfl,
        f2 (n + 2 + (j + 1)) (n + j + 1) (by omega),f1 (n + 1 + (j + 1)) (n + j + 1) (by omega),
        f1 (n + (j + 1) + 1) (n + j + 1) (by omega),f0 (n + (j + 1)) (n + j + 1) (by omega)]
      have hq:(n:ℚ) = (j:ℚ) + 1 + (t:ℚ):=by rw [ht]; push_cast; ring
      have h1:(n !:ℚ) ≠ 0:=by positivity
      have h2:(t !:ℚ) ≠ 0:=by positivity
      have h3:(j !:ℚ) ≠ 0:=by positivity
      have h4:((n + j + 1) !:ℚ) ≠ 0:=by positivity
      push_cast
      rw [hq]
      field_simp
      ring
    · subst h
      rw [Nat.choose_eq_zero_of_lt (by omega:j < j + 1)]
      rw [cq (j + 2) (j + 1) 1 (by omega),cq (j + 2 + (j + 1)) (j + 1) (j + 2) (by omega),
        cq (j + 1) (j + 1) 0 (by omega),cq (j + 1 + (j + 1)) (j + 1) (j + 1) (by omega),
        cq (j + (j + 1) + 1) (j + 1) (j + 1) (by omega),cq (j + 1) j 1 (by omega),
        cq (j + j + 1) j (j + 1) (by omega)]
      rw [f2 (j + 2) j rfl,f1 (j + 1) j rfl,
        f2 (j + 2 + (j + 1)) (j + j + 1) (by omega),f1 (j + 1 + (j + 1)) (j + j + 1) (by omega),
        f1 (j + (j + 1) + 1) (j + j + 1) (by omega)]
      have h1:(j !:ℚ) ≠ 0:=by positivity
      have h4:((j + j + 1) !:ℚ) ≠ 0:=by positivity
      simp only [Nat.factorial_zero,Nat.factorial_one,Nat.cast_one]
      push_cast
      field_simp
      ring
    · subst h
      rw [Nat.choose_eq_zero_of_lt (by omega:n + 1 < n + 1 + 1),
        Nat.choose_eq_zero_of_lt (by omega:n < n + 1 + 1)]
      simp only [Nat.choose_self]
      rw [cq (n + 2 + (n + 1 + 1)) (n + 1 + 1) (n + 2) (by omega),
        cq (n + (n + 1) + 1) (n + 1) (n + 1) (by omega)]
      rw [f2 (n + 2 + (n + 1 + 1)) (n + (n + 1) + 1) (by omega),f1 (n + 2) (n + 1) rfl]
      have h1:((n + 1) !:ℚ) ≠ 0:=by positivity
      have h4:((n + (n + 1) + 1) !:ℚ) ≠ 0:=by positivity
      push_cast
      field_simp
      ring
    · rw [Nat.choose_eq_zero_of_lt (by omega:n + 2 < j + 1),
        Nat.choose_eq_zero_of_lt (by omega:n + 1 < j + 1),
        Nat.choose_eq_zero_of_lt (by omega:n < j + 1),
        Nat.choose_eq_zero_of_lt (by omega:n + 1 < j)]
      simp
theorem Ht_ex:∃ f:ℕ → ℕ → ℚ,∀ n:ℕ,f n 0 = 0 ∧ ∀ k:ℕ,f n (k + 1) = 2 * (n.choose k:ℚ)^2 * ((n + k + 1).choose k:ℚ) :=
  ⟨fun n k => match k with
    | 0 => 0
    | k + 1 => 2 * (n.choose k:ℚ)^2 * ((n + k + 1).choose k:ℚ),fun _ => ⟨rfl,fun _ => rfl⟩⟩
theorem Ht_zero (n:ℕ):Classical.choose Ht_ex n 0 = 0:=(Classical.choose_spec Ht_ex n).1
theorem Ht_succ (n k:ℕ):Classical.choose Ht_ex n (k + 1) = 2 * (n.choose k:ℚ)^2 * ((n + k + 1).choose k:ℚ):=(Classical.choose_spec Ht_ex n).2 k
theorem h_term (n k : ℕ) :
    5 * ((n + 1).choose k : ℚ) * (n.choose k : ℚ) * ((n + k).choose k : ℚ)
      - ((n + 1).choose k:ℚ)^2 * ((n + 1 + k).choose k:ℚ)
      - 2 * (n.choose k:ℚ)^2 * ((n + k).choose k:ℚ)
      = (Classical.choose Ht_ex) n (k + 1) - (Classical.choose Ht_ex) n k:=by
  rcases k with _ | j
  · simp [Ht_zero,Ht_succ]; ring
  · simp only [Ht_zero, Ht_succ]
    rcases (by omega:j + 1 ≤ n ∨ j = n ∨ n + 1 ≤ j) with h | h | h
    · obtain ⟨t, ht⟩ : ∃ t, n = j + 1 + t := ⟨n - (j + 1), by omega⟩
      rw [cq (n + 1) (j + 1) (t + 1) (by omega),cq n (j + 1) t (by omega),
        cq (n + (j + 1)) (j + 1) n (by omega),cq (n + 1 + (j + 1)) (j + 1) (n + 1) (by omega),
        cq (n + (j + 1) + 1) (j + 1) (n + 1) (by omega),cq n j (t + 1) (by omega),
        cq (n + j + 1) j (n + 1) (by omega)]
      rw [f1 (n + 1) n rfl,f1 (j + 1) j rfl,f1 (t + 1) t rfl,
        f2 (n + 1 + (j + 1)) (n + j) (by omega),f2 (n + (j + 1) + 1) (n + j) (by omega),
        f1 (n + (j + 1)) (n + j) (by omega),f1 (n + j + 1) (n + j) (by omega)]
      have hq:(n:ℚ) = (j:ℚ) + 1 + (t:ℚ):=by rw [ht]; push_cast; ring
      have h1:(n !:ℚ) ≠ 0:=by positivity
      have h2:(t !:ℚ) ≠ 0:=by positivity
      have h3:(j !:ℚ) ≠ 0:=by positivity
      have h4:((n + j) !:ℚ) ≠ 0:=by positivity
      push_cast
      rw [hq]
      field_simp
      ring
    · subst h
      rw [Nat.choose_eq_zero_of_lt (by omega:j < j + 1)]
      simp only [Nat.choose_self]
      rw [cq (j + 1 + (j + 1)) (j + 1) (j + 1) (by omega),cq (j + j + 1) j (j + 1) (by omega)]
      rw [f2 (j + 1 + (j + 1)) (j + j) (by omega),f1 (j + j + 1) (j + j) (by omega),
        f1 (j + 1) j rfl]
      have h1:(j !:ℚ) ≠ 0:=by positivity
      have h4:((j + j) !:ℚ) ≠ 0:=by positivity
      push_cast
      field_simp
      ring
    · rw [Nat.choose_eq_zero_of_lt (by omega:n + 1 < j + 1),
        Nat.choose_eq_zero_of_lt (by omega:n < j + 1),
        Nat.choose_eq_zero_of_lt (by omega:n < j)]
      simp
theorem bb_ex:∃ f:∀ (n:ℕ),ℤ,∀ (n:ℕ),f n = ∑ k ∈ range (n + 1),((n.choose k:ℕ):ℤ)^2 * (((n + k).choose k:ℕ):ℤ) :=
  ⟨fun (n:ℕ) => ∑ k ∈ range (n + 1),((n.choose k:ℕ):ℤ)^2 * (((n + k).choose k:ℕ):ℤ),fun _ => rfl⟩
theorem bb_def:∀ (n:ℕ),Classical.choose bb_ex n = ∑ k ∈ range (n + 1),((n.choose k:ℕ):ℤ)^2 * (((n + k).choose k:ℕ):ℤ) :=
  Classical.choose_spec bb_ex
theorem cc_ex:∃ f:∀ (n:ℕ),ℤ,∀ (n:ℕ),f n = ((∑ j ∈ range (n + 1),n.choose j * (n - 1).choose j * (n + j - 1).choose j:ℕ):ℤ) :=
  ⟨fun (n:ℕ) => ((∑ j ∈ range (n + 1),n.choose j * (n - 1).choose j * (n + j - 1).choose j:ℕ):ℤ),fun _ => rfl⟩
theorem cc_def:∀ (n:ℕ),Classical.choose cc_ex n = ((∑ j ∈ range (n + 1),n.choose j * (n - 1).choose j * (n + j - 1).choose j:ℕ):ℤ) :=
  Classical.choose_spec cc_ex
theorem sum_ext (n N : ℕ) (hN : n + 1 ≤ N) (f : ℕ → ℚ) (hf : ∀ k, n < k → f k = 0) :
    ∑ k ∈ range N,f k = ∑ k ∈ range (n + 1),f k:=by
  symm
  apply Finset.sum_subset
  · intro x hx; simp only [mem_range] at hx ⊢; omega
  · intro k hk hk'
    simp only [mem_range,not_lt] at hk hk'
    exact hf k (by omega)
theorem bb_q (n N : ℕ) (hN : n + 1 ≤ N) :
    (((Classical.choose bb_ex) n:ℤ):ℚ) = ∑ k ∈ range N,(n.choose k:ℚ)^2 * ((n + k).choose k:ℚ):=by
  rw [sum_ext n N hN]
  · simp only [bb_def]; push_cast; rfl
  · intro k hk; rw [Nat.choose_eq_zero_of_lt hk]; simp
theorem apery_rec (n : ℕ) :
    ((n:ℤ) + 2)^2 * (Classical.choose bb_ex) (n + 2) =
      (11 * ((n:ℤ) + 1)^2 + 11 * ((n:ℤ) + 1) + 3) * (Classical.choose bb_ex) (n + 1) + ((n:ℤ) + 1)^2 * (Classical.choose bb_ex) n:=by
  have hq : ((n : ℚ) + 2) ^ 2 * (((Classical.choose bb_ex) (n + 2) : ℤ) : ℚ)
      - (11 * ((n:ℚ) + 1)^2 + 11 * ((n:ℚ) + 1) + 3) * (((Classical.choose bb_ex) (n + 1):ℤ):ℚ)
      - ((n:ℚ) + 1)^2 * (((Classical.choose bb_ex) n:ℤ):ℚ) = 0:=by
    have hs:∑ k ∈ range (n + 3),
        (((n:ℚ) + 2)^2 * ((n + 2).choose k:ℚ)^2 * ((n + 2 + k).choose k:ℚ)
        - (11 * ((n : ℚ) + 1) ^ 2 + 11 * ((n : ℚ) + 1) + 3) * ((n + 1).choose k : ℚ) ^ 2 *
            ((n + 1 + k).choose k:ℚ)
        - ((n:ℚ) + 1)^2 * (n.choose k:ℚ)^2 * ((n + k).choose k:ℚ)) = 0:=by
      rw [sum_congr rfl (fun k _ => wz_term n k),sum_range_sub]
      simp [Gt_zero,Gt_succ]
    rw [bb_q (n + 2) (n + 3) (by omega),bb_q (n + 1) (n + 3) (by omega),bb_q n (n + 3) (by omega),
      ← hs,mul_sum,mul_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    ring
  have : ((((n : ℤ) + 2) ^ 2 * (Classical.choose bb_ex) (n + 2) -
      (11 * ((n:ℤ) + 1)^2 + 11 * ((n:ℤ) + 1) + 3) * (Classical.choose bb_ex) (n + 1) - ((n:ℤ) + 1)^2 * (Classical.choose bb_ex) n:ℤ)
     :ℚ) = 0:=by push_cast; exact hq
  have:=(Int.cast_eq_zero).1 this
  linear_combination this
theorem cc_succ (n : ℕ) :
    (((Classical.choose cc_ex) (n + 1):ℤ):ℚ) = ∑ k ∈ range (n + 2),
      ((n + 1).choose k:ℚ) * (n.choose k:ℚ) * ((n + k).choose k:ℚ):=by
  simp only [cc_def]; push_cast
  apply sum_congr rfl
  intro k _
  rw [show n + 1 + k - 1 = n + k by omega]
theorem five_c (n:ℕ):5 * (Classical.choose cc_ex) (n + 1) = (Classical.choose bb_ex) (n + 1) + 2 * (Classical.choose bb_ex) n:=by
  have hq:5 * (((Classical.choose cc_ex) (n + 1):ℤ):ℚ) - (((Classical.choose bb_ex) (n + 1):ℤ):ℚ) - 2 * (((Classical.choose bb_ex) n:ℤ):ℚ) = 0:=by
    have hs:∑ k ∈ range (n + 2),
        (5 * ((n + 1).choose k:ℚ) * (n.choose k:ℚ) * ((n + k).choose k:ℚ)
        - ((n + 1).choose k:ℚ)^2 * ((n + 1 + k).choose k:ℚ)
        - 2 * (n.choose k:ℚ)^2 * ((n + k).choose k:ℚ)) = 0:=by
      rw [sum_congr rfl (fun k _ => h_term n k),sum_range_sub]
      simp [Ht_zero,Ht_succ]
    rw [cc_succ,bb_q (n + 1) (n + 2) (by omega),bb_q n (n + 2) (by omega),← hs,mul_sum,mul_sum,
      ← sum_sub_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    ring
  have:((5 * (Classical.choose cc_ex) (n + 1) - (Classical.choose bb_ex) (n + 1) - 2 * (Classical.choose bb_ex) n:ℤ):ℚ) = 0:=by push_cast; exact hq
  have:=(Int.cast_eq_zero).1 this
  linear_combination this
end OMA.SisterRank1
namespace OMA.SisterKappa
open Finset OMA.SisterSeed
theorem cinv (n d k : ℕ) (h : d ∣ n) (hk : Nat.Coprime k n) :
    ZMod.castHom h (ZMod d) (((k:ℕ):ZMod n)⁻¹) = ((k:ℕ):ZMod d)⁻¹:=by
  have hu:((k:ℕ):ZMod n) * ((k:ℕ):ZMod n)⁻¹ = 1 :=
    ZMod.mul_inv_of_unit _ ⟨ZMod.unitOfCoprime k hk,ZMod.coe_unitOfCoprime k hk⟩
  have:=congrArg (ZMod.castHom h (ZMod d)) hu
  rw [map_mul,map_natCast,map_one] at this
  exact (ZMod.inv_eq_of_mul_eq_one d _ _ this).symm
theorem unit_nat (p E k : ℕ) (hp : p.Prime) (hk : ¬ p ∣ k) :
    ((k:ℕ):ZMod (p^E)) * ((k:ℕ):ZMod (p^E))⁻¹ = 1 :=
  ZMod.mul_inv_of_unit _ ⟨ZMod.unitOfCoprime k (coprime_of_not_dvd hp hk E),
    ZMod.coe_unitOfCoprime k _⟩
theorem kill (p E w : ℕ) (hp : p.Prime) (hwE : w ≤ E) (x : ZMod (p ^ E))
    (hx:ZMod.castHom (pow_dvd_pow p hwE) (ZMod (p^w)) x = 0) :
    (p:ZMod (p^E))^(E - w) * x = 0:=by
  obtain ⟨y,rfl⟩:=ker_mul p E w hp hwE x hx
  rw [← mul_assoc,← pow_add,Nat.sub_add_cancel hwE,pow_self_zero,zero_mul]
theorem lift (p E w : ℕ) (hp : p.Prime) (hwE : w ≤ E) (x y : ZMod (p ^ E))
    (h:ZMod.castHom (pow_dvd_pow p hwE) (ZMod (p^w)) x =
      ZMod.castHom (pow_dvd_pow p hwE) (ZMod (p^w)) y) :
    (p:ZMod (p^E))^(E - w) * x = (p:ZMod (p^E))^(E - w) * y:=by
  have:=kill p E w hp hwE (x - y) (by rw [map_sub,h,sub_self])
  rwa [mul_sub,sub_eq_zero] at this
theorem kill1 (p E : ℕ) (hp : p.Prime) (hE : 1 ≤ E) (h : p ∣ p ^ E) (x : ZMod (p ^ E))
    (hx:ZMod.castHom h (ZMod p) x = 0) :
    (p:ZMod (p^E))^(E - 1) * x = 0:=by
  have:NeZero (p^E):=⟨pow_ne_zero _ hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val x] at hx ⊢
  rw [map_natCast,ZMod.natCast_eq_zero_iff] at hx
  obtain ⟨z,hz⟩:=hx
  rw [hz,Nat.cast_mul,← mul_assoc,← pow_succ,Nat.sub_add_cancel hE,pow_self_zero,zero_mul]
theorem lift1 (p E : ℕ) (hp : p.Prime) (hE : 1 ≤ E) (h : p ∣ p ^ E) (x y : ZMod (p ^ E))
    (hxy:ZMod.castHom h (ZMod p) x = ZMod.castHom h (ZMod p) y) :
    (p:ZMod (p^E))^(E - 1) * x = (p:ZMod (p^E))^(E - 1) * y:=by
  have:=kill1 p E hp hE h (x - y) (by rw [map_sub,hxy,sub_self])
  rwa [mul_sub,sub_eq_zero] at this
theorem sum_range_zmod {R : Type*} [AddCommMonoid R] (p : ℕ) [NeZero p] (g : ZMod p → R) :
    ∑ l ∈ range p,g (l:ZMod p) = ∑ x:ZMod p,g x:=by
  apply Finset.sum_nbij' (fun l:ℕ => (l:ZMod p)) (fun x => x.val)
  · intro a _; exact Finset.mem_univ _
  · intro a _; exact Finset.mem_range.mpr (ZMod.val_lt a)
  · intro a ha; rw [ZMod.val_natCast,Nat.mod_eq_of_lt (Finset.mem_range.mp ha)]
  · intro a _; exact ZMod.natCast_zmod_val a
  · intro a _; rfl
theorem inv_pow_sum (p : ℕ) [Fact p.Prime] (i : ℕ) (hi : i < p - 1) :
    ∑ l ∈ range p,((l:ZMod p)⁻¹)^i = 0:=by
  rw [sum_range_zmod p (fun x => (x⁻¹)^i)]
  rw [show ∑ x:ZMod p,(x⁻¹)^i = ∑ x:ZMod p,x^i from
    Fintype.sum_equiv (Equiv.inv (ZMod p)) _ _ (fun x => rfl)]
  exact FiniteField.sum_pow_lt_card_sub_one (ZMod p) i (by rw [ZMod.card]; exact hi)
theorem blocks_p {R : Type*} [AddCommMonoid R] (p : ℕ) (g : ZMod p → R) (k : ℕ) :
    ∑ i ∈ range (p * k),g (i:ZMod p) = k • ∑ l ∈ range p,g (l:ZMod p):=by
  rw [sum_mul_blocks (fun i => g (i:ZMod p)) p k]
  simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,zero_add]
  rw [sum_const,card_range]
theorem img_filter (p E k i : ℕ) (hp : p.Prime) (h : p ∣ p ^ E) (hi : 1 ≤ i) :
    ZMod.castHom h (ZMod p)
        (∑ l ∈ (range (p * k)).filter (fun l => ¬ p ∣ l),(((l:ℕ):ZMod (p^E))⁻¹)^i) =
      ∑ l ∈ range (p * k),((l:ZMod p)⁻¹)^i:=by
  rw [map_sum]
  rw [Finset.sum_congr rfl (fun l hl => by
    rw [map_pow,cinv (p^E) p l h (coprime_of_not_dvd hp (Finset.mem_filter.mp hl).2 E)])]
  apply Finset.sum_filter_of_ne
  intro l _ hne hdvd
  apply hne
  rw [(ZMod.natCast_eq_zero_iff l p).mpr hdvd,ZMod.inv_zero,zero_pow (by omega)]
theorem p_kills (p E k i : ℕ) (hp : p.Prime) (hE : 1 ≤ E) (hi : 1 ≤ i) (hip : i < p - 1) :
    (p : ZMod (p ^ E)) ^ (E - 1) *
      ∑ l ∈ (range (p * k)).filter (fun l => ¬ p ∣ l),(((l:ℕ):ZMod (p^E))⁻¹)^i = 0:=by
  have:=Fact.mk hp
  have h:p ∣ p^E:=dvd_pow_self p (by omega)
  apply kill1 p E hp hE h
  rw [img_filter p E k i hp h hi,blocks_p p (fun x => (x⁻¹)^i) k,inv_pow_sum p i hip,
    smul_zero]
theorem inv_add_nil {n : ℕ} (u e : ZMod n) (hu : u * u⁻¹ = 1) (he : e ^ 2 = 0) :
    (u + e)⁻¹ = u⁻¹ - e * u⁻¹^2:=by
  apply ZMod.inv_eq_of_mul_eq_one
  linear_combination (1 - e * u⁻¹) * hu - u⁻¹^2 * he
theorem inv_neg' {n:ℕ} (u:ZMod n) (hu:u * u⁻¹ = 1):(-u)⁻¹ = -u⁻¹:=by
  apply ZMod.inv_eq_of_mul_eq_one
  linear_combination hu
theorem filter_succ (p k : ℕ) :
    (range (p * k + 1)).filter (fun i => ¬ p ∣ i) = (range (p * k)).filter (fun i => ¬ p ∣ i):=by
  rw [Finset.range_add_one,filter_insert,if_neg (by simp)]
end OMA.SisterKappa
namespace OMA.SisterKappa
open Finset OMA.SisterSeed
theorem tt_ex:∃ f:∀ (N j:ℕ),ℕ,∀ (N j:ℕ),f N j = N.choose j * (N - 1).choose j * (N + j - 1).choose j :=
  ⟨fun (N j:ℕ) => N.choose j * (N - 1).choose j * (N + j - 1).choose j,fun _ _ => rfl⟩
theorem tt_def:∀ (N j:ℕ),Classical.choose tt_ex N j = N.choose j * (N - 1).choose j * (N + j - 1).choose j :=
  Classical.choose_spec tt_ex
theorem kap_ex:∃ f:∀ (N q:ℕ),ℕ,∀ (N q:ℕ),f N q = (N - 1).choose q^2 * (N + q).choose q :=
  ⟨fun (N q:ℕ) => (N - 1).choose q^2 * (N + q).choose q,fun _ _ => rfl⟩
theorem kap_def:∀ (N q:ℕ),Classical.choose kap_ex N q = (N - 1).choose q^2 * (N + q).choose q :=
  Classical.choose_spec kap_ex
end OMA.SisterKappa
namespace OMA.SisterKappa
open Finset OMA.SisterSeed
theorem hinvsq_ex:∃ f:∀ (n p:ℕ),ZMod n,∀ (n p:ℕ),f n p = ∑ l ∈ (range p).filter (fun l => ¬ p ∣ l),(((l:ℕ):ZMod n)⁻¹)^2 :=
  ⟨fun (n p:ℕ) => ∑ l ∈ (range p).filter (fun l => ¬ p ∣ l),(((l:ℕ):ZMod n)⁻¹)^2,fun _ _ => rfl⟩
theorem hinvsq_def:∀ (n p:ℕ),Classical.choose hinvsq_ex n p = ∑ l ∈ (range p).filter (fun l => ¬ p ∣ l),(((l:ℕ):ZMod n)⁻¹)^2 :=
  Classical.choose_spec hinvsq_ex
theorem h2_map (p : ℕ) (hp : p.Prime) (E w : ℕ) (hwE : w ≤ E) :
    ZMod.castHom (pow_dvd_pow p hwE) (ZMod (p^w)) ((Classical.choose hinvsq_ex) (p^E) p) = (Classical.choose hinvsq_ex) (p^w) p:=by
  simp only [hinvsq_def]
  rw [map_sum]
  apply sum_congr rfl
  intro l hl
  rw [map_pow,cast_inv p E w l hp hwE (mem_filter.mp hl).2]
theorem p_inv3 (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (k : ℕ) :
    (p : ZMod (p ^ 2)) *
      ∑ l ∈ (range (p * k)).filter (fun l => ¬ p ∣ l),(((l:ℕ):ZMod (p^2))⁻¹)^3 = 0:=by
  have:=p_kills p 2 k 3 hp (by norm_num) (by norm_num) (by omega)
  rwa [show (2:ℕ) - 1 = 1 from rfl,pow_one] at this
theorem blk_shift (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (a : ℕ) :
    ∑ l ∈ (range p).filter (fun l => ¬ p ∣ l),((((p * a + l:ℕ)):ZMod (p^2))⁻¹)^2 =
      (Classical.choose hinvsq_ex) (p^2) p:=by
  have hz:(p:ZMod (p^2))^2 = 0:=pow_self_zero p 2
  have h3:=p_inv3 p hp h5 1
  rw [mul_one] at h3
  have key:∀ l ∈ (range p).filter (fun l => ¬ p ∣ l),
      ((((p * a + l:ℕ)):ZMod (p^2))⁻¹)^2 =
        (((l : ℕ) : ZMod (p ^ 2))⁻¹) ^ 2 -
          2 * (a:ZMod (p^2)) * ((p:ZMod (p^2)) * (((l:ℕ):ZMod (p^2))⁻¹)^3):=by
    intro l hl
    have hu:=unit_nat p 2 l hp (mem_filter.mp hl).2
    rw [show (((p * a + l:ℕ)):ZMod (p^2)) = (l:ZMod (p^2)) + (p:ZMod (p^2)) * a by
        push_cast; ring,
      inv_add_nil _ _ hu (by rw [mul_pow,hz,zero_mul])]
    linear_combination ((a:ZMod (p^2))^2 * (((l:ℕ):ZMod (p^2))⁻¹)^4) * hz
  rw [sum_congr rfl key,sum_sub_distrib,← mul_sum,← mul_sum,h3,mul_zero,sub_zero]
  exact (hinvsq_def (p^2) p).symm
theorem blk2 (p:ℕ) (hp:p.Prime) (h5:5 ≤ p):∀ k:ℕ,
    ∑ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i),(((i:ℕ):ZMod (p^2))⁻¹)^2 =
      (k:ZMod (p^2)) * (Classical.choose hinvsq_ex) (p^2) p
  | 0 => by simp
  | k + 1 => by
    have IH:=blk2 p hp h5 k
    have hb:∑ l ∈ range p,(if ¬ p ∣ p * k + l then
        ((((p * k + l:ℕ)):ZMod (p^2))⁻¹)^2 else 0) = (Classical.choose hinvsq_ex) (p^2) p:=by
      rw [← blk_shift p hp h5 k,sum_filter]
      apply sum_congr rfl; intro l _
      simp only [Nat.dvd_add_right (dvd_mul_right p k)]
    rw [sum_filter] at IH ⊢
    rw [mul_add,mul_one,sum_range_add,IH,hb]
    push_cast; ring
theorem sq_prod (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (ν : ZMod (p ^ 4))
    (hν:(Classical.choose hinvsq_ex) (p^4) p = (p:ZMod (p^4)) * ν) (k:ℕ) (x:ZMod (p^4)) :
    (∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i),((p:ZMod (p^4)) * x + (i:ZMod (p^4))))^2 =
      (∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i), (i : ZMod (p ^ 4))) ^ 2 *
        (1 - (p:ZMod (p^4))^3 * ν * (k:ZMod (p^4)) * x * (x + (k:ZMod (p^4)))):=by
  set S:=(range (p * k)).filter (fun i => ¬ p ∣ i) with hS
  have hY:p ∣ p * k:=dvd_mul_right p k
  have hmem:∀ i ∈ S,i < p * k ∧ ¬ p ∣ i:=fun i hi =>
    ⟨mem_range.mp (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩
  have hcomp:∀ i ∈ S,¬ p ∣ (p * k - i):=by
    intro i hi h
    obtain ⟨h1,h2'⟩:=hmem i hi
    apply h2'
    have:=Nat.dvd_sub hY h
    rwa [Nat.sub_sub_self h1.le] at this
  have hcast:∀ (n:ℕ),∀ i ∈ S,((p * k - i:ℕ):ZMod n) = (p:ZMod n) * k - i:=by
    intro n i hi
    rw [Nat.cast_sub (hmem i hi).1.le]; push_cast; ring
  have hz4:(p:ZMod (p^4))^4 = 0:=pow_self_zero p 4
  have hz2:(p:ZMod (p^2))^2 = 0:=pow_self_zero p 2
  have hrefl:=reflect_gen p (p * k) hY (fun i => (p:ZMod (p^4)) * x + (i:ZMod (p^4)))
  have hreflF:=reflect_gen p (p * k) hY (fun i => (i:ZMod (p^4)))
  rw [← hS] at hrefl hreflF
  set b : ℕ → ZMod (p ^ 4) := fun i => ((i : ℕ) : ZMod (p ^ 4))⁻¹ * (((p * k - i : ℕ) : ZMod (p ^ 4)))⁻¹
    with hbdef
  have hb2:(p:ZMod (p^4))^2 * ∑ i ∈ S,b i =
      (p:ZMod (p^4))^2 * (-(k:ZMod (p^4)) * (Classical.choose hinvsq_ex) (p^4) p):=by
    have:=lift p 4 2 hp (by norm_num) (∑ i ∈ S,b i) (-(k:ZMod (p^4)) * (Classical.choose hinvsq_ex) (p^4) p) (by
      rw [map_sum,map_mul,map_neg,map_natCast,h2_map p hp 4 2 (by norm_num)]
      have e1:∀ i ∈ S,ZMod.castHom (pow_dvd_pow p (by norm_num:2 ≤ 4)) (ZMod (p^2)) (b i) =
          -(((i : ℕ) : ZMod (p ^ 2))⁻¹) ^ 2 -
            (k:ZMod (p^2)) * ((p:ZMod (p^2)) * (((i:ℕ):ZMod (p^2))⁻¹)^3):=by
        intro i hi
        rw [hbdef]
        simp only
        rw [map_mul,cast_inv p 4 2 i hp (by norm_num) (hmem i hi).2,
          cast_inv p 4 2 (p * k - i) hp (by norm_num) (hcomp i hi),hcast _ i hi]
        have hu0:=unit_nat p 2 i hp (hmem i hi).2
        have hu:(-(i:ZMod (p^2))) * (-(i:ZMod (p^2)))⁻¹ = 1:=by
          rw [inv_neg' _ hu0,neg_mul_neg,hu0]
        rw [show (p:ZMod (p^2)) * k - i = -(i:ZMod (p^2)) + p * k by ring,
          inv_add_nil _ _ hu (by rw [mul_pow,hz2,zero_mul]),inv_neg' _ hu0]
        ring
      rw [sum_congr rfl e1,sum_sub_distrib,sum_neg_distrib,← mul_sum,← mul_sum,hS,
        blk2 p hp h5 k,p_inv3 p hp h5 k]
      ring)
    rwa [show (4:ℕ) - 2 = 2 from rfl] at this
  have hab:∀ i ∈ S,((i:ZMod (p^4)) * ((p:ZMod (p^4)) * k - i)) * b i = 1:=by
    intro i hi
    rw [hbdef]; simp only
    rw [← hcast _ i hi]
    have h1:=unit_nat p 4 i hp (hmem i hi).2
    have h2':=unit_nat p 4 (p * k - i) hp (hcomp i hi)
    linear_combination (((p * k - i:ℕ):ZMod (p^4)) * (((p * k - i:ℕ):ZMod (p^4)))⁻¹) * h1 + h2'
  have ht:((p:ZMod (p^4))^2 * (x * (x + (k:ZMod (p^4)))))^2 = 0:=by
    rw [mul_pow,← pow_mul,show 2 * 2 = 4 from rfl,hz4,zero_mul]
  have hpa := prod_add_sq (fun i : ℕ => ((i : ℕ) : ZMod (p ^ 4)) * ((p : ZMod (p ^ 4)) * k - i)) b
    ((p:ZMod (p^4))^2 * (x * (x + (k:ZMod (p^4))))) ht S hab
  have hA:∏ i ∈ S,(i:ZMod (p^4)) * ((p:ZMod (p^4)) * k - i) =
      (∏ i ∈ S,(i:ZMod (p^4)))^2:=by
    rw [prod_mul_distrib,sq]
    congr 1
    rw [← hreflF]
    apply prod_congr rfl
    intro i hi
    rw [hcast _ i hi]
  calc (∏ i ∈ S, ((p : ZMod (p ^ 4)) * x + (i : ZMod (p ^ 4)))) ^ 2
      = (∏ i ∈ S, ((p : ZMod (p ^ 4)) * x + (i : ZMod (p ^ 4)))) *
          ∏ i ∈ S,((p:ZMod (p^4)) * x + ((p * k - i:ℕ):ZMod (p^4))):=by
        rw [hrefl,sq]
    _ = ∏ i ∈ S, ((i : ZMod (p ^ 4)) * ((p : ZMod (p ^ 4)) * k - i) +
          (p:ZMod (p^4))^2 * (x * (x + (k:ZMod (p^4))))):=by
        rw [← prod_mul_distrib]
        apply prod_congr rfl
        intro i hi
        rw [hcast _ i hi]; ring
    _ = _:=by
        rw [hpa,hA]
        linear_combination ((∏ i ∈ S, (i : ZMod (p ^ 4))) ^ 2 * x * (x + (k : ZMod (p ^ 4)))) * hb2 -
          ((∏ i ∈ S, (i : ZMod (p ^ 4))) ^ 2 * x * (x + (k : ZMod (p ^ 4))) * (p : ZMod (p ^ 4)) ^ 2 *
            (k:ZMod (p^4))) * hν
theorem a_term (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (ν : ZMod (p ^ 4))
    (hν:(Classical.choose hinvsq_ex) (p^4) p = (p:ZMod (p^4)) * ν) (M k:ℕ) (hM:0 < M) (hk:k < M) :
    2 * ((((p * M).choose (p * k) * (p * M - 1).choose (p * k) *
        (p * M + p * k - 1).choose (p * k):ℕ)):ZMod (p^4)) =
      (((M.choose k * (M - 1).choose k * (M + k - 1).choose k : ℕ)) : ZMod (p ^ 4)) *
        (2 - (p : ZMod (p ^ 4)) ^ 3 * ν * (k : ZMod (p ^ 4)) * (M : ZMod (p ^ 4)) *
          (3 * (M:ZMod (p^4)) - (k:ZMod (p^4)))):=by
  have tid:=term_id p M k hp.pos hM hk
  rw [filter_succ] at tid
  have tid4:=congrArg (fun z:ℤ => (z:ZMod (p^4))) tid
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_prod,Int.cast_natCast,Int.cast_sub,
    Int.cast_add] at tid4
  have hz4:(p:ZMod (p^4))^4 = 0:=pow_self_zero p 4
  set S:=(range (p * k)).filter (fun i => ¬ p ∣ i) with hS
  set t1 : ZMod (p ^ 4) := ((((p * M).choose (p * k) * (p * M - 1).choose (p * k) *
        (p * M + p * k - 1).choose (p * k):ℕ)):ZMod (p^4)) with ht1
  set t0 : ZMod (p ^ 4) := (((M.choose k * (M - 1).choose k * (M + k - 1).choose k : ℕ)) :
    ZMod (p^4)) with ht0
  set F:=∏ i ∈ S,(i:ZMod (p^4)) with hF
  set Q:=∏ i ∈ S,((p:ZMod (p^4)) * (M:ZMod (p^4)) - (i:ZMod (p^4))) with hQd
  set R:=∏ i ∈ S,((p:ZMod (p^4)) * (M:ZMod (p^4)) + (i:ZMod (p^4))) with hRd
  have hFu:IsUnit F:=isUnit_F p 4 (p * k) hp
  have hQ : Q ^ 2 = F ^ 2 * (1 - (p : ZMod (p ^ 4)) ^ 3 * ν * (k : ZMod (p ^ 4)) *
      (-(M:ZMod (p^4))) * (-(M:ZMod (p^4)) + (k:ZMod (p^4)))):=by
    rw [← sq_prod p hp h5 ν hν k (-(M:ZMod (p^4))),hQd,← prod_pow,← prod_pow]
    apply prod_congr rfl; intro i _; ring
  have hR2:=sq_prod p hp h5 ν hν k (M:ZMod (p^4))
  have hcg := core_gen p 3 2 1 k hp h5 ((p : ℤ) * M) (dvd_mul_right _ _) le_rfl (by norm_num)
    (by norm_num) (by norm_num) ⟨(M:ℤ) * (M + k),by push_cast; ring⟩
  rw [pow_one] at hcg
  obtain ⟨c,hc⟩:=hcg
  have hRc:=congrArg (fun z:ℤ => (z:ZMod (p^4))) hc
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_prod,Int.cast_natCast,Int.cast_sub,
    Int.cast_add] at hRc
  rw [← hS,← hRd,← hF] at hRc
  have h2R : 2 * R = F * (2 - (p : ZMod (p ^ 4)) ^ 3 * ν * (k : ZMod (p ^ 4)) *
      (M:ZMod (p^4)) * ((M:ZMod (p^4)) + (k:ZMod (p^4)))):=by
    apply hFu.mul_left_cancel
    linear_combination hR2 - (R - F + (p : ZMod (p ^ 4)) ^ 3 * (c : ZMod (p ^ 4))) * hRc -
      (p:ZMod (p^4))^2 * (c:ZMod (p^4))^2 * hz4
  apply (hFu.pow 3).mul_left_cancel
  linear_combination 2 * tid4 + t0 * Q ^ 2 * h2R +
    t0 * F * (2 - (p : ZMod (p ^ 4)) ^ 3 * ν * (k : ZMod (p ^ 4)) *
      (M:ZMod (p^4)) * ((M:ZMod (p^4)) + (k:ZMod (p^4)))) * hQ +
    t0 * F ^ 3 * (p : ZMod (p ^ 4)) ^ 2 * ν ^ 2 * (k : ZMod (p ^ 4)) ^ 2 * (-(M : ZMod (p ^ 4))) *
      (-(M:ZMod (p^4)) + (k:ZMod (p^4))) * (M:ZMod (p^4)) *
      ((M:ZMod (p^4)) + (k:ZMod (p^4))) * hz4
theorem a_sum (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (ν : ZMod (p ^ 4))
    (hν:(Classical.choose hinvsq_ex) (p^4) p = (p:ZMod (p^4)) * ν) (N:ℕ) (hN:0 < N) :
    2 * ∑ k ∈ range (N + 1),(((Classical.choose tt_ex) (p * N) (p * k):ℕ):ZMod (p^4)) =
      ∑ k ∈ range (N + 1), (((Classical.choose tt_ex) N k : ℕ) : ZMod (p ^ 4)) *
        (2 - (p : ZMod (p ^ 4)) ^ 3 * ν * (k : ZMod (p ^ 4)) * (N : ZMod (p ^ 4)) *
          (3 * (N:ZMod (p^4)) - (k:ZMod (p^4)))):=by
  rw [mul_sum]
  apply sum_congr rfl
  intro k hk
  rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp (mem_range.mp hk)) with h | h
  · simpa only [tt_def] using a_term p hp h5 ν hν N k hN h
  · subst h
    have h0:0 < p * k:=Nat.mul_pos hp.pos hN
    simp [tt_def,Nat.choose_eq_zero_of_lt (by omega:p * k - 1 < p * k),
      Nat.choose_eq_zero_of_lt (by omega:k - 1 < k)]
end OMA.SisterKappa
namespace OMA.SisterKappa
open Finset OMA.SisterSeed
theorem hh_ex:∃ f:∀ (n p L:ℕ),ZMod n,∀ (n p L:ℕ),f n p L = ∑ i ∈ (range L).filter (fun i => ¬ p ∣ i),((i:ℕ):ZMod n)⁻¹ :=
  ⟨fun (n p L:ℕ) => ∑ i ∈ (range L).filter (fun i => ¬ p ∣ i),((i:ℕ):ZMod n)⁻¹,fun _ _ _ => rfl⟩
theorem hh_def:∀ (n p L:ℕ),Classical.choose hh_ex n p L = ∑ i ∈ (range L).filter (fun i => ¬ p ∣ i),((i:ℕ):ZMod n)⁻¹ :=
  Classical.choose_spec hh_ex
theorem CC_ex:∃ f:∀ (n p:ℕ),ZMod n,∀ (n p:ℕ),f n p = ∑ l ∈ (range p).filter (fun l => ¬ p ∣ l),((((l:ℕ):ZMod n)⁻¹)^3 + (((l:ℕ):ZMod n)⁻¹)^2 * (Classical.choose hh_ex) n p l) :=
  ⟨fun (n p:ℕ) => ∑ l ∈ (range p).filter (fun l => ¬ p ∣ l),((((l:ℕ):ZMod n)⁻¹)^3 + (((l:ℕ):ZMod n)⁻¹)^2 * (Classical.choose hh_ex) n p l),fun _ _ => rfl⟩
theorem CC_def:∀ (n p:ℕ),Classical.choose CC_ex n p = ∑ l ∈ (range p).filter (fun l => ¬ p ∣ l),((((l:ℕ):ZMod n)⁻¹)^3 + (((l:ℕ):ZMod n)⁻¹)^2 * (Classical.choose hh_ex) n p l) :=
  Classical.choose_spec CC_ex
theorem hh_map (p : ℕ) (hp : p.Prime) (E w : ℕ) (hwE : w ≤ E) (L : ℕ) :
    ZMod.castHom (pow_dvd_pow p hwE) (ZMod (p^w)) ((Classical.choose hh_ex) (p^E) p L) = (Classical.choose hh_ex) (p^w) p L:=by
  simp only [hh_def]
  rw [map_sum]
  apply sum_congr rfl
  intro l hl
  rw [cast_inv p E w l hp hwE (mem_filter.mp hl).2]
theorem CC_map (p : ℕ) (hp : p.Prime) (E w : ℕ) (hwE : w ≤ E) :
    ZMod.castHom (pow_dvd_pow p hwE) (ZMod (p^w)) ((Classical.choose CC_ex) (p^E) p) = (Classical.choose CC_ex) (p^w) p:=by
  simp only [CC_def]
  rw [map_sum]
  apply sum_congr rfl
  intro l hl
  rw [map_add,map_mul,map_pow,map_pow,cast_inv p E w l hp hwE (mem_filter.mp hl).2,
    hh_map p hp E w hwE]
theorem hh_img (p E L : ℕ) (hp : p.Prime) (h : p ∣ p ^ E) :
    ZMod.castHom h (ZMod p) ((Classical.choose hh_ex) (p^E) p L) = ∑ l ∈ range L,(l:ZMod p)⁻¹:=by
  simp only [hh_def]
  rw [map_sum]
  rw [Finset.sum_congr rfl (fun l hl => by
    rw [cinv (p^E) p l h (coprime_of_not_dvd hp (Finset.mem_filter.mp hl).2 E)])]
  apply Finset.sum_filter_of_ne
  intro l _ hne hdvd
  apply hne
  rw [(ZMod.natCast_eq_zero_iff l p).mpr hdvd,ZMod.inv_zero]
theorem hh_shift (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (q l : ℕ) :
    (p:ZMod (p^2)) * (Classical.choose hh_ex) (p^2) p (p * q + l) = (p:ZMod (p^2)) * (Classical.choose hh_ex) (p^2) p l:=by
  have:=Fact.mk hp
  have h:p ∣ p^2:=dvd_pow_self p (by norm_num)
  have:=lift1 p 2 hp (by norm_num) h ((Classical.choose hh_ex) (p^2) p (p * q + l)) ((Classical.choose hh_ex) (p^2) p l) (by
    rw [hh_img p 2 _ hp h,hh_img p 2 _ hp h,sum_range_add]
    have h1:=blocks_p p (fun x => (x⁻¹)^1) q
    rw [inv_pow_sum p 1 (by omega),smul_zero] at h1
    simp only [pow_one] at h1
    rw [h1,zero_add]
    apply sum_congr rfl
    intro j _
    push_cast
    rw [ZMod.natCast_self,zero_mul,zero_add])
  rwa [show (2:ℕ) - 1 = 1 from rfl,pow_one] at this
theorem k_cong (p : ℕ) (hp : p.Prime) (N : ℕ) (hN : 0 < N) (x : ℕ) :
    ((((p * N - 1).choose x)^2 * (p * N + x).choose x:ℕ):ZMod (p^2)) =
      (((Classical.choose kap_ex) N (x / p) : ℕ) : ZMod (p ^ 2)) *
        (1 - (p:ZMod (p^2)) * (N:ZMod (p^2)) * (Classical.choose hh_ex) (p^2) p (x + 1)):=by
  have hz:(p:ZMod (p^2))^2 = 0:=pow_self_zero p 2
  have A1:=congrArg (fun z:ℤ => (z:ZMod (p^2))) (choose_sub_id p N hN hp.pos x)
  have A2:=congrArg (fun z:ℤ => (z:ZMod (p^2))) (choose_add_id p N x)
  simp only [Int.cast_mul,Int.cast_prod,Int.cast_natCast,Int.cast_sub,Int.cast_add] at A1 A2
  set S:=(range (x + 1)).filter (fun i => ¬ p ∣ i) with hS
  have hHdef:(Classical.choose hh_ex) (p^2) p (x + 1) = ∑ i ∈ S,((i:ℕ):ZMod (p^2))⁻¹:=by rw [hS,hh_def]
  rw [hHdef]
  set H:=∑ i ∈ S,((i:ℕ):ZMod (p^2))⁻¹ with hH
  set F:=∏ i ∈ S,((i:ℕ):ZMod (p^2)) with hF
  set PN:=∏ i ∈ S,((p:ZMod (p^2)) * (N:ZMod (p^2)) - (i:ZMod (p^2))) with hPNd
  set PP:=∏ i ∈ S,((p:ZMod (p^2)) * (N:ZMod (p^2)) + (i:ZMod (p^2))) with hPPd
  set Pm:=∏ i ∈ S,(-((i:ℕ):ZMod (p^2))) with hPm
  have hFu:IsUnit F:=isUnit_F p 2 (x + 1) hp
  have ht:((p:ZMod (p^2)) * N)^2 = 0:=by rw [mul_pow,hz,zero_mul]
  have hPN:PN = Pm * (1 - (p:ZMod (p^2)) * N * H):=by
    have := prod_add_sq (fun i : ℕ => -((i : ℕ) : ZMod (p ^ 2)))
      (fun i:ℕ => -((i:ℕ):ZMod (p^2))⁻¹) ((p:ZMod (p^2)) * N) ht S (by
        intro i hi
        rw [neg_mul_neg]; exact unit_nat p 2 i hp (mem_filter.mp hi).2)
    rw [sum_neg_distrib] at this
    rw [hPNd,show ∏ i ∈ S,((p:ZMod (p^2)) * (N:ZMod (p^2)) - (i:ZMod (p^2))) =
      ∏ i ∈ S,(-((i:ℕ):ZMod (p^2)) + (p:ZMod (p^2)) * N) from
        prod_congr rfl (fun i _ => by ring),this]
    ring
  have hPP:PP = F * (1 + (p:ZMod (p^2)) * N * H):=by
    have := prod_add_sq (fun i : ℕ => ((i : ℕ) : ZMod (p ^ 2)))
      (fun i:ℕ => ((i:ℕ):ZMod (p^2))⁻¹) ((p:ZMod (p^2)) * N) ht S (by
        intro i hi
        exact unit_nat p 2 i hp (mem_filter.mp hi).2)
    rw [hPPd,show ∏ i ∈ S,((p:ZMod (p^2)) * (N:ZMod (p^2)) + (i:ZMod (p^2))) =
      ∏ i ∈ S,(((i:ℕ):ZMod (p^2)) + (p:ZMod (p^2)) * N) from
        prod_congr rfl (fun i _ => by ring),this]
  have hPm2:Pm^2 = F^2:=by
    rw [hPm,hF,← prod_pow,← prod_pow]
    apply prod_congr rfl; intro i _; ring
  simp only [kap_def]
  push_cast
  apply (hFu.pow 3).mul_left_cancel
  set C1:=(((N - 1).choose (x / p):ℕ):ZMod (p^2))
  set C2:=(((N + x / p).choose (x / p):ℕ):ZMod (p^2))
  set Cs:=(((p * N - 1).choose x:ℕ):ZMod (p^2))
  set Ca:=(((p * N + x).choose x:ℕ):ZMod (p^2))
  set e:=(p:ZMod (p^2)) * N * H
  linear_combination (Cs * F + C1 * PN) * Ca * F * A1 + C1 ^ 2 * PN ^ 2 * A2 +
    (PN + Pm * (1 - e)) * C1^2 * C2 * PP * hPN + C1^2 * C2 * Pm^2 * (1 - e)^2 * hPP +
    C1^2 * C2 * (1 - e)^2 * F * (1 + e) * hPm2 -
    C1^2 * C2 * F^3 * (1 - e) * (N:ZMod (p^2))^2 * H^2 * hz
theorem b_z2 (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (N : ℕ) (hN : 0 < N) :
    ∑ j ∈ (range (p * N + 1)).filter (fun j => ¬ p ∣ j),
      (((p * N : ℕ) : ZMod (p ^ 2)) - ((j : ℕ) : ZMod (p ^ 2))) *
        ((((p * N - 1).choose (j - 1))^2 * (p * N + (j - 1)).choose (j - 1):ℕ):ZMod (p^2)) *
        ((((j:ℕ):ZMod (p^2)))⁻¹)^3 =
      (∑ q ∈ range N, (((Classical.choose kap_ex) N q : ℕ) : ZMod (p ^ 2))) *
        (-((Classical.choose hinvsq_ex) (p^2) p) + (p:ZMod (p^2)) * (N:ZMod (p^2)) * (Classical.choose CC_ex) (p^2) p):=by
  have hz:(p:ZMod (p^2))^2 = 0:=pow_self_zero p 2
  have h3:=p_inv3 p hp h5 1
  rw [mul_one] at h3
  rw [filter_succ,sum_filter,sum_mul_blocks _ p N,sum_mul,Nat.cast_mul p N]
  apply sum_congr rfl
  intro q _
  simp only [Nat.dvd_add_right (dvd_mul_right p q)]
  rw [← sum_filter]
  have key:∀ l ∈ (range p).filter (fun l => ¬ p ∣ l),
      ((p : ZMod (p ^ 2)) * (N : ZMod (p ^ 2)) - ((p * q + l : ℕ) : ZMod (p ^ 2))) *
        ((((p * N - 1).choose (p * q + l - 1)) ^ 2 * (p * N + (p * q + l - 1)).choose (p * q + l - 1) : ℕ) :
          ZMod (p^2)) *
        ((((p * q + l:ℕ):ZMod (p^2)))⁻¹)^3 =
      (((Classical.choose kap_ex) N q : ℕ) : ZMod (p ^ 2)) *
        (-((((l : ℕ) : ZMod (p ^ 2))⁻¹) ^ 2) + (p : ZMod (p ^ 2)) * (N : ZMod (p ^ 2)) *
          ((((l:ℕ):ZMod (p^2))⁻¹)^3 + (((l:ℕ):ZMod (p^2))⁻¹)^2 * (Classical.choose hh_ex) (p^2) p l) +
          2 * (q:ZMod (p^2)) * ((p:ZMod (p^2)) * (((l:ℕ):ZMod (p^2))⁻¹)^3)):=by
    intro l hl
    have hnd:=(mem_filter.mp hl).2
    have hl0:1 ≤ l:=Nat.pos_of_ne_zero (fun h => hnd (h ▸ dvd_zero p))
    have hlp:l < p:=mem_range.mp (mem_filter.mp hl).1
    have hu:=unit_nat p 2 l hp hnd
    have hd:(p * q + l - 1) / p = q:=by
      rw [show p * q + l - 1 = p * q + (l - 1) by omega,Nat.mul_add_div hp.pos,
        Nat.div_eq_of_lt (by omega),add_zero]
    have hx:p * q + l - 1 + 1 = p * q + l:=by omega
    have hc:((p * q + l:ℕ):ZMod (p^2)) = ((l:ℕ):ZMod (p^2)) + (p:ZMod (p^2)) * q:=by
      push_cast; ring
    have hs:=hh_shift p hp h5 q l
    rw [k_cong p hp N hN (p * q + l - 1),hd,hx,hc,
      inv_add_nil _ _ hu (by rw [mul_pow,hz,zero_mul])]
    set H:=(Classical.choose hh_ex) (p^2) p (p * q + l)
    set H0:=(Classical.choose hh_ex) (p^2) p l
    set K:=(((Classical.choose kap_ex) N q:ℕ):ZMod (p^2))
    set v:=(((l:ℕ):ZMod (p^2)))⁻¹
    set L:=((l:ℕ):ZMod (p^2))
    set P:=(p:ZMod (p^2))
    set n:=(N:ZMod (p^2))
    set Q:=(q:ZMod (p^2))
    linear_combination
      (-(P * n - (L + P * Q)) * K * (v^3 - 3 * P * Q * v^4) * n) * hs +
      (K * (1 - P * n * H0) * (-v^2 + 3 * P * Q * v^3)) * hu +
      ((P * n - (L + P * Q)) * K * (1 - P * n * H) * (3 * Q ^ 2 * v ^ 5 - P * Q ^ 3 * v ^ 6) +
        K * ((1 - P * n * H0) * (3 * Q ^ 2 - 3 * n * Q) * v ^ 4 - n ^ 2 * H0 * v ^ 3 -
          2 * n * Q * H0 * v^3)) * hz
  rw [sum_congr rfl key,← mul_sum]
  congr 1
  simp only [hinvsq_def,CC_def]
  simp only [sum_add_distrib,sum_neg_distrib,← mul_sum]
  linear_combination (2 * (q:ZMod (p^2))) * h3
theorem b_sum (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (ν : ZMod (p ^ 4))
    (hν:(Classical.choose hinvsq_ex) (p^4) p = (p:ZMod (p^4)) * ν) (N:ℕ) (hN:0 < N) :
    ∑ j ∈ (range (p * N + 1)).filter (fun j => ¬ p ∣ j),(((Classical.choose tt_ex) (p * N) j:ℕ):ZMod (p^4)) =
      (p : ZMod (p ^ 4)) ^ 3 * (N : ZMod (p ^ 4)) ^ 2 *
        (∑ q ∈ range N,(((Classical.choose kap_ex) N q:ℕ):ZMod (p^4))) *
        (-ν + (N:ZMod (p^4)) * (Classical.choose CC_ex) (p^4) p):=by
  have term:∀ j ∈ (range (p * N + 1)).filter (fun j => ¬ p ∣ j),
      (((Classical.choose tt_ex) (p * N) j : ℕ) : ZMod (p ^ 4)) = ((p * N : ℕ) : ZMod (p ^ 4)) ^ 2 *
        ((((p * N : ℕ) : ZMod (p ^ 4)) - ((j : ℕ) : ZMod (p ^ 4))) *
          ((((p * N - 1).choose (j - 1))^2 * (p * N + (j - 1)).choose (j - 1):ℕ):ZMod (p^4)) *
          ((((j:ℕ):ZMod (p^4)))⁻¹)^3):=by
    intro j hj
    have hnd:=(mem_filter.mp hj).2
    have hj0:0 < j:=Nat.pos_of_ne_zero (fun h => hnd (h ▸ dvd_zero p))
    have hu:=unit_nat p 4 j hp hnd
    have h:=congrArg (fun z:ℤ => (z:ZMod (p^4))) (t_id (p * N) j (Nat.mul_pos hp.pos hN) hj0)
    simp only [Int.cast_mul,Int.cast_pow,Int.cast_sub,Int.cast_natCast] at h
    simp only [tt_def]
    set T:=((((p * N).choose j * (p * N - 1).choose j * (p * N + j - 1).choose j:ℕ)):ZMod (p^4))
    set J:=((j:ℕ):ZMod (p^4))
    linear_combination (J⁻¹)^3 * h - T * (J^2 * (J⁻¹)^2 + J * J⁻¹ + 1) * hu
  rw [sum_congr rfl term,← mul_sum]
  set X:=∑ j ∈ (range (p * N + 1)).filter (fun j => ¬ p ∣ j),
      ((((p * N : ℕ) : ZMod (p ^ 4)) - ((j : ℕ) : ZMod (p ^ 4))) *
          ((((p * N - 1).choose (j - 1))^2 * (p * N + (j - 1)).choose (j - 1):ℕ):ZMod (p^4)) *
          ((((j:ℕ):ZMod (p^4)))⁻¹)^3) with hX
  set e:=∑ q ∈ range N,(((Classical.choose kap_ex) N q:ℕ):ZMod (p^4)) with he
  have hmap:ZMod.castHom (pow_dvd_pow p (by norm_num:2 ≤ 4)) (ZMod (p^2)) X =
      ZMod.castHom (pow_dvd_pow p (by norm_num : 2 ≤ 4)) (ZMod (p ^ 2))
        (e * (-((Classical.choose hinvsq_ex) (p^4) p) + (p:ZMod (p^4)) * (N:ZMod (p^4)) * (Classical.choose CC_ex) (p^4) p)):=by
    rw [hX,he,map_mul,map_add,map_neg,map_mul,map_mul,map_natCast,map_natCast,
      h2_map p hp 4 2 (by norm_num),CC_map p hp 4 2 (by norm_num),map_sum,map_sum]
    simp only [map_natCast]
    rw [← b_z2 p hp h5 N hN]
    apply sum_congr rfl
    intro j hj
    rw [map_mul,map_mul,map_sub,map_natCast,map_natCast,map_natCast,map_pow,
      cast_inv p 4 2 j hp (by norm_num) (mem_filter.mp hj).2]
  have hl:=lift p 4 2 hp (by norm_num) X _ hmap
  rw [show (4:ℕ) - 2 = 2 from rfl] at hl
  have hpn:((p * N:ℕ):ZMod (p^4)) = (p:ZMod (p^4)) * (N:ZMod (p^4)):=by push_cast; ring
  linear_combination (((p * N : ℕ) : ZMod (p ^ 4)) + (p : ZMod (p ^ 4)) * (N : ZMod (p ^ 4))) * X * hpn +
    (N:ZMod (p^4))^2 * hl - (N:ZMod (p^4))^2 * (p:ZMod (p^4))^2 * e * hν
end OMA.SisterKappa
namespace OMA.SisterKappa
open Finset OMA.SisterSeed OMA.SisterRank1
theorem XA_ex:∃ f:∀ (q n:ℕ),ZMod q,∀ (q n:ℕ),f q n = ∑ k ∈ range (n + 1),(((Classical.choose tt_ex) n k:ℕ):ZMod q) * ((k:ZMod q) * (n:ZMod q) * (3 * (n:ZMod q) - k)) :=
  ⟨fun (q n:ℕ) => ∑ k ∈ range (n + 1),(((Classical.choose tt_ex) n k:ℕ):ZMod q) * ((k:ZMod q) * (n:ZMod q) * (3 * (n:ZMod q) - k)),fun _ _ => rfl⟩
theorem XA_def:∀ (q n:ℕ),Classical.choose XA_ex q n = ∑ k ∈ range (n + 1),(((Classical.choose tt_ex) n k:ℕ):ZMod q) * ((k:ZMod q) * (n:ZMod q) * (3 * (n:ZMod q) - k)) :=
  Classical.choose_spec XA_ex
theorem ee_ex:∃ f:∀ (q n:ℕ),ZMod q,∀ (q n:ℕ),f q n = ∑ j ∈ range n,(((Classical.choose kap_ex) n j:ℕ):ZMod q) :=
  ⟨fun (q n:ℕ) => ∑ j ∈ range n,(((Classical.choose kap_ex) n j:ℕ):ZMod q),fun _ _ => rfl⟩
theorem ee_def:∀ (q n:ℕ),Classical.choose ee_ex q n = ∑ j ∈ range n,(((Classical.choose kap_ex) n j:ℕ):ZMod q) :=
  Classical.choose_spec ee_ex
theorem Phi_ex:∃ f:∀ (q p n:ℕ) (ν:ZMod q),ZMod q,∀ (q p n:ℕ) (ν:ZMod q),f q p n ν = -ν * (Classical.choose XA_ex) q n - 2 * ν * (n:ZMod q)^2 * (Classical.choose ee_ex) q n + 2 * (Classical.choose CC_ex) q p * (n:ZMod q)^3 * (Classical.choose ee_ex) q n :=
  ⟨fun (q p n:ℕ) (ν:ZMod q) => -ν * (Classical.choose XA_ex) q n - 2 * ν * (n:ZMod q)^2 * (Classical.choose ee_ex) q n + 2 * (Classical.choose CC_ex) q p * (n:ZMod q)^3 * (Classical.choose ee_ex) q n,fun _ _ _ _ => rfl⟩
theorem Phi_def:∀ (q p n:ℕ) (ν:ZMod q),Classical.choose Phi_ex q p n ν = -ν * (Classical.choose XA_ex) q n - 2 * ν * (n:ZMod q)^2 * (Classical.choose ee_ex) q n + 2 * (Classical.choose CC_ex) q p * (n:ZMod q)^3 * (Classical.choose ee_ex) q n :=
  Classical.choose_spec Phi_ex
theorem cc_cast (q n:ℕ):(((Classical.choose cc_ex) n:ℤ):ZMod q) = ∑ j ∈ range (n + 1),(((Classical.choose tt_ex) n j:ℕ):ZMod q):=by
  simp only [cc_def,tt_def]
  rw [Int.cast_natCast,Nat.cast_sum]
theorem h2_zero (p:ℕ) (hp:p.Prime) (h5:5 ≤ p):(Classical.choose hinvsq_ex) p p = 0:=by
  have:=Fact.mk hp
  simp only [hinvsq_def]
  rw [sum_filter_of_ne]
  · exact inv_pow_sum p 2 (by omega)
  · intro l _ hne hd
    apply hne
    rw [(ZMod.natCast_eq_zero_iff l p).mpr hd,ZMod.inv_zero]
    ring
theorem h2_zero_gen (p:ℕ) (hp:p.Prime) (h5:5 ≤ p) (n:ℕ) (hn:n = p):(Classical.choose hinvsq_ex) n p = 0:=by
  subst hn
  exact h2_zero _ hp h5
theorem exists_nu (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    ∃ ν:ZMod (p^4),(Classical.choose hinvsq_ex) (p^4) p = (p:ZMod (p^4)) * ν:=by
  have h0:ZMod.castHom (pow_dvd_pow p (by norm_num:1 ≤ 4)) (ZMod (p^1)) ((Classical.choose hinvsq_ex) (p^4) p) = 0:=by
    rw [h2_map p hp 4 1 (by norm_num)]
    exact h2_zero_gen p hp h5 (p^1) (pow_one p)
  obtain ⟨ν,hν⟩:=ker_mul p 4 1 hp (by norm_num) _ h0
  exact ⟨ν,by rw [hν,pow_one]⟩
theorem phi_eq (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (ν : ZMod (p ^ 4))
    (hν:(Classical.choose hinvsq_ex) (p^4) p = (p:ZMod (p^4)) * ν) (n:ℕ) (hn:0 < n) :
    2 * ((((Classical.choose cc_ex) (p * n):ℤ):ZMod (p^4)) - (((Classical.choose cc_ex) n:ℤ):ZMod (p^4))) =
      (p:ZMod (p^4))^3 * (Classical.choose Phi_ex) (p^4) p n ν:=by
  have hc := congrArg (fun z : ℤ => (z : ZMod (p ^ 4)))
    (split_sum p n hp.pos (fun j => (((Classical.choose tt_ex) (p * n) j:ℕ):ℤ)))
  simp only [Int.cast_add,Int.cast_sum,Int.cast_natCast] at hc
  rw [cc_cast,cc_cast,hc,b_sum p hp h5 ν hν n hn]
  have hA:=a_sum p hp h5 ν hν n hn
  have hA' : ∑ k ∈ range (n + 1), (((Classical.choose tt_ex) n k : ℕ) : ZMod (p ^ 4)) *
        (2 - (p : ZMod (p ^ 4)) ^ 3 * ν * (k : ZMod (p ^ 4)) * (n : ZMod (p ^ 4)) *
          (3 * (n:ZMod (p^4)) - (k:ZMod (p^4)))) =
      2 * ∑ k ∈ range (n + 1), (((Classical.choose tt_ex) n k : ℕ) : ZMod (p ^ 4)) -
        (p:ZMod (p^4))^3 * ν * (Classical.choose XA_ex) (p^4) n:=by
    simp only [XA_def]
    rw [mul_sum,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    ring
  simp only [Phi_def,ee_def]
  linear_combination hA.trans hA'
end OMA.SisterKappa
namespace OMA.SisterRank1
open Finset
theorem not_dvd_coprime {p j:ℕ} (hp:p.Prime) (h:¬ p ∣ j) (e:ℕ):Nat.Coprime j (p^e) :=
  Nat.Coprime.pow_right e ((Nat.coprime_comm).1 ((Nat.Prime.coprime_iff_not_dvd hp).2 h))
theorem unit_small (p e j : ℕ) (hp : p.Prime) (hj : 0 < j) (hjp : j < p) :
    IsUnit ((j:ℕ):ZMod (p^e)) :=
  (ZMod.isUnit_iff_coprime j (p ^ e)).2
    (not_dvd_coprime hp (fun h => by have:=Nat.le_of_dvd hj h; omega) e)
theorem dvd_choose_of_not_dvd (p N j : ℕ) (hp : p.Prime) (hj : ¬ p ∣ j) (hN : p ∣ N) :
    p ∣ N.choose j:=by
  rcases Nat.eq_zero_or_pos j with h0 | hj0
  · exact absurd (h0 ▸ dvd_zero p) hj
  rcases Nat.eq_zero_or_pos N with hN0 | hN0
  · rw [hN0,Nat.choose_eq_zero_of_lt hj0]; exact dvd_zero _
  have e:=Nat.add_one_mul_choose_eq (N - 1) (j - 1)
  rw [show N - 1 + 1 = N by omega,show j - 1 + 1 = j by omega] at e
  have:p ∣ N.choose j * j:=e ▸ dvd_mul_of_dvd_left hN _
  have hc:Nat.Coprime j p:=by simpa using not_dvd_coprime hp hj 1
  exact (Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.symm hc) this)
theorem sq_zero (p:ℕ):((p:ℕ):ZMod (p^2))^2 = 0:=by
  rw [← Nat.cast_pow]; exact ZMod.natCast_self _
theorem choose_mul_mod_sq (p : ℕ) (hp : p.Prime) :
    ∀ a b:ℕ,(((p * a).choose (p * b):ℕ):ZMod (p^2)) = ((a.choose b:ℕ):ZMod (p^2)):=by
  have hp0:=hp.pos
  have hp1:=hp.one_lt
  intro a
  induction a with
  | zero =>
    intro b
    rcases b with _ | b
    · simp
    · rw [Nat.mul_zero,Nat.choose_eq_zero_of_lt (by positivity),Nat.choose_eq_zero_of_lt (by omega)]
  | succ a ih =>
    intro b
    rcases b with _ | b
    · simp
    have hv:(p * (a + 1)).choose (p * (b + 1)) =
        ∑ i ∈ range (p * (b + 1) + 1),p.choose i * (p * a).choose (p * (b + 1) - i):=by
      rw [show p * (a + 1) = p + p * a by ring,Nat.add_choose_eq,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hterm:∀ i ∈ range (p * (b + 1) + 1),
        (((p.choose i * (p * a).choose (p * (b + 1) - i):ℕ)):ZMod (p^2)) =
          (if i = 0 then (((p * a).choose (p * (b + 1)):ℕ):ZMod (p^2)) else 0)
          + (if i = p then (((p * a).choose (p * b):ℕ):ZMod (p^2)) else 0):=by
      intro i hi
      rw [mem_range] at hi
      rcases Nat.eq_zero_or_pos i with h0 | hi0
      · subst h0; simp [show (0:ℕ) ≠ p by omega]
      rcases lt_trichotomy i p with hlt | heq | hgt
      · rw [if_neg (by omega), if_neg (by omega), zero_add, ZMod.natCast_eq_zero_iff, pow_two]
        apply mul_dvd_mul (hp.dvd_choose_self (by omega) hlt)
        apply dvd_choose_of_not_dvd p _ _ hp _ (dvd_mul_right p a)
        intro hd
        have:p ∣ i:=by
          have h2:p ∣ (p * (b + 1) - i) + i:=by
            rw [show p * (b + 1) - i + i = p * (b + 1) by omega]; exact dvd_mul_right _ _
          exact (Nat.dvd_add_right hd).1 h2
        exact absurd (Nat.le_of_dvd hi0 this) (by omega)
      · rw [if_neg (by omega),if_pos heq,zero_add,heq,Nat.choose_self,one_mul,
          show p * (b + 1) - p = p * b by rw [Nat.mul_succ]; omega]
      · rw [if_neg (by omega),if_neg (by omega),Nat.choose_eq_zero_of_lt hgt]; simp
    rw [hv,Nat.cast_sum,sum_congr rfl hterm,sum_add_distrib]
    simp only [Finset.sum_ite_eq',mem_range]
    rw [if_pos (by omega),if_pos (by nlinarith),ih (b + 1),ih b,Nat.choose_succ_succ']
    push_cast; ring
theorem split_sum {R : Type*} [AddCommMonoid R] (p M : ℕ) (hp : 0 < p) (f : ℕ → R) :
    ∑ j ∈ range (p * M + 1),f j =
      ∑ k ∈ range (M + 1),f (p * k) + ∑ j ∈ (range (p * M + 1)).filter (fun j => ¬ p ∣ j),f j:=by
  rw [← sum_filter_add_sum_filter_not (range (p * M + 1)) (fun j => p ∣ j)]
  congr 1
  have himg:(range (p * M + 1)).filter (fun j => p ∣ j) = (range (M + 1)).image (fun k => p * k):=by
    ext j
    simp only [mem_filter,mem_range,mem_image]
    constructor
    · rintro ⟨hj, ⟨k, rfl⟩⟩
      refine ⟨k,?_,rfl⟩
      by_contra h
      have:p * (M + 1) ≤ p * k:=Nat.mul_le_mul_left p (by omega)
      rw [mul_add] at this
      omega
    · rintro ⟨k, hk, rfl⟩
      refine ⟨?_,dvd_mul_right p k⟩
      have:p * k ≤ p * M:=Nat.mul_le_mul_left p (by omega)
      omega
  rw [himg,sum_image]
  intro a _ b _ h
  exact Nat.eq_of_mul_eq_mul_left hp h
theorem bb_pm (p m : ℕ) (hp : p.Prime) :
    (((Classical.choose bb_ex) (p * m):ℤ):ZMod (p^2)) = (((Classical.choose bb_ex) m:ℤ):ZMod (p^2)):=by
  simp only [bb_def]
  push_cast
  rw [split_sum p m hp.pos]
  have h2:∑ j ∈ (range (p * m + 1)).filter (fun j => ¬ p ∣ j),
      (((p * m).choose j:ℕ):ZMod (p^2))^2 * (((p * m + j).choose j:ℕ):ZMod (p^2)) = 0:=by
    apply sum_eq_zero
    intro j hj
    rw [mem_filter] at hj
    have hd:=dvd_choose_of_not_dvd p (p * m) j hp hj.2 (dvd_mul_right p m)
    rw [← Nat.cast_pow,(ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow_of_dvd hd 2),zero_mul]
  rw [h2,add_zero]
  apply sum_congr rfl
  intro k _
  rw [← mul_add,choose_mul_mod_sq p hp,choose_mul_mod_sq p hp]
theorem bb_zero:(Classical.choose bb_ex) 0 = 1:=by simp [bb_def]
theorem bb_one:(Classical.choose bb_ex) 1 = 3:=by simp [bb_def,sum_range_succ]
theorem homog {R : Type*} [CommRing R] (p : ℕ) (hu : ∀ j, 0 < j → j < p → IsUnit ((j : ℕ) : R))
    (w:ℕ → R) (h0:w 0 = 0) (h1:1 < p → w 1 = 0)
    (hstep:∀ s,s + 2 < p → ((s:R) + 2)^2 * w (s + 2) =
      (11 * ((s:R) + 1)^2 + 11 * ((s:R) + 1) + 3) * w (s + 1) + ((s:R) + 1)^2 * w s) :
    ∀ s,s < p → w s = 0:=by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro hs
    rcases s with _ | _ | s
    · exact h0
    · exact h1 hs
    · have e := hstep s hs
      rw [ih (s + 1) (by omega) (by omega),ih s (by omega) (by omega)] at e
      have hu2:IsUnit (((s:R) + 2)^2):=by
        have:=(hu (s + 2) (by omega) hs).pow 2
        push_cast at this; exact this
      have:((s:R) + 2)^2 * w (s + 2) = 0:=by rw [e]; ring
      exact (hu2.mul_right_eq_zero).1 this
theorem int_mod_p_of_sq (p : ℕ) (x y : ℤ) (h : (x : ZMod (p ^ 2)) = (y : ZMod (p ^ 2))) :
    (x:ZMod p) = (y:ZMod p):=by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h ⊢
  push_cast at h
  exact dvd_trans (Dvd.intro_left _ (pow_two (p:ℤ)).symm) h
theorem lucas_b (p m : ℕ) (hp : p.Prime) :
    ∀ s,s < p → (((Classical.choose bb_ex) (p * m + s):ℤ):ZMod p) = (((Classical.choose bb_ex) m:ℤ):ZMod p) * (((Classical.choose bb_ex) s:ℤ):ZMod p):=by
  have hp1:=hp.one_lt
  have hX:((p:ℕ):ZMod p) = 0:=ZMod.natCast_self p
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; intro s _; simp [bb_zero]
  have hw := homog (R := ZMod p) p
    (fun j hj hjp => (ZMod.isUnit_iff_coprime j p).2 (by
      simpa using not_dvd_coprime hp (fun h => by have:=Nat.le_of_dvd hj h; omega) 1))
    (fun s => (((Classical.choose bb_ex) (p * m + s):ℤ):ZMod p) - (((Classical.choose bb_ex) m:ℤ):ZMod p) * (((Classical.choose bb_ex) s:ℤ):ZMod p))
  refine fun s hs => sub_eq_zero.1 (hw ?_ ?_ ?_ s hs)
  · simp only [add_zero, bb_zero, Int.cast_one, mul_one, sub_eq_zero]
    exact int_mod_p_of_sq p _ _ (bb_pm p m hp)
  · intro _
    have e:=apery_rec (p * m - 1)
    rw [show p * m - 1 + 2 = p * m + 1 by have:=Nat.mul_pos hp.pos hm; omega,
      show p * m - 1 + 1 = p * m + 0 by have:=Nat.mul_pos hp.pos hm; omega] at e
    have e':=congrArg (Int.cast:ℤ → ZMod p) e
    have hc:(((p * m - 1:ℕ):ℤ):ZMod p) + 1 = 0:=by
      have:((p * m - 1:ℕ):ℤ) + 1 = ((p * m:ℕ):ℤ):=by
        have:=Nat.mul_pos hp.pos hm; omega
      rw [← Int.cast_one,← Int.cast_add,this]; push_cast; rw [hX,zero_mul]
    have h0:=int_mod_p_of_sq p _ _ (bb_pm p m hp)
    push_cast at e' hc
    rw [bb_one]; push_cast
    have hc2:((p * m - 1:ℕ):ZMod p) = -1:=by linear_combination hc
    rw [hc2] at e'
    try simp only [add_zero] at e'
    rw [h0] at e'
    linear_combination e'
  · intro s hs
    have e:=apery_rec (p * m + s)
    have eb:=apery_rec s
    have e':=congrArg (Int.cast:ℤ → ZMod p) e
    have eb':=congrArg (Int.cast:ℤ → ZMod p) eb
    push_cast at e' eb'
    rw [hX,zero_mul,zero_add] at e'
    rw [show p * m + s + 2 = p * m + (s + 2) by ring,show p * m + s + 1 = p * m + (s + 1) by ring] at e'
    linear_combination e' - (((Classical.choose bb_ex) m:ℤ):ZMod p) * eb'
theorem lift (p m : ℕ) (hp : p.Prime) (s : ℕ) (hs : s < p) :
    ((p:ℕ):ZMod (p^2)) * (((Classical.choose bb_ex) (p * m + s):ℤ):ZMod (p^2)) =
      ((p:ℕ):ZMod (p^2)) * ((((Classical.choose bb_ex) m:ℤ):ZMod (p^2)) * (((Classical.choose bb_ex) s:ℤ):ZMod (p^2))):=by
  have h:=lucas_b p m hp s hs
  have h':(((Classical.choose bb_ex) (p * m + s):ℤ):ZMod p) = (((Classical.choose bb_ex) m * (Classical.choose bb_ex) s:ℤ):ZMod p):=by push_cast; exact h
  obtain ⟨t,ht⟩:=(ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h'
  have e:(Classical.choose bb_ex) (p * m + s) = (Classical.choose bb_ex) m * (Classical.choose bb_ex) s - (p:ℤ) * t:=by linear_combination -ht
  rw [e]; push_cast
  linear_combination (-(t:ZMod (p^2))) * sq_zero p
theorem ustep (p m : ℕ) (hp : p.Prime) (s : ℕ) (hs : s + 2 < p) :
    ((s:ZMod (p^2)) + 2)^2 * (((Classical.choose bb_ex) (p * m + (s + 2)):ℤ):ZMod (p^2)) =
      (11 * ((s : ZMod (p ^ 2)) + 1) ^ 2 + 11 * ((s : ZMod (p ^ 2)) + 1) + 3) *
          (((Classical.choose bb_ex) (p * m + (s + 1)):ℤ):ZMod (p^2))
        + ((s:ZMod (p^2)) + 1)^2 * (((Classical.choose bb_ex) (p * m + s):ℤ):ZMod (p^2))
        + ((p : ℕ) : ZMod (p ^ 2)) * ((m : ℕ) : ZMod (p ^ 2)) * (((Classical.choose bb_ex) m : ℤ) : ZMod (p ^ 2)) *
          ((22 * ((s : ZMod (p ^ 2)) + 1) + 11) * (((Classical.choose bb_ex) (s + 1) : ℤ) : ZMod (p ^ 2))
            + 2 * ((s:ZMod (p^2)) + 1) * (((Classical.choose bb_ex) s:ℤ):ZMod (p^2))
            - 2 * ((s:ZMod (p^2)) + 2) * (((Classical.choose bb_ex) (s + 2):ℤ):ZMod (p^2))):=by
  have e:=apery_rec (p * m + s)
  rw [show p * m + s + 2 = p * m + (s + 2) by ring,show p * m + s + 1 = p * m + (s + 1) by ring] at e
  have e':=congrArg (Int.cast:ℤ → ZMod (p^2)) e
  push_cast at e'
  have l2:=lift p m hp (s + 2) hs
  have l1:=lift p m hp (s + 1) (by omega)
  have l0:=lift p m hp s (by omega)
  set X:=((p:ℕ):ZMod (p^2))
  set M:=((m:ℕ):ZMod (p^2))
  set u2:=(((Classical.choose bb_ex) (p * m + (s + 2)):ℤ):ZMod (p^2))
  set u1:=(((Classical.choose bb_ex) (p * m + (s + 1)):ℤ):ZMod (p^2))
  set u0:=(((Classical.choose bb_ex) (p * m + s):ℤ):ZMod (p^2))
  linear_combination e' + (-2 * ((s : ZMod (p ^ 2)) + 2) * M) * l2
    + ((22 * ((s:ZMod (p^2)) + 1) + 11) * M) * l1 + (2 * ((s:ZMod (p^2)) + 1) * M) * l0
    + (M^2 * (-u2 + 11 * u1 + u0)) * sq_zero p
theorem ubase (p m : ℕ) (hp : p.Prime) (hm : 0 < m) :
    (((Classical.choose bb_ex) (p * m + 1):ℤ):ZMod (p^2)) =
      3 * (((Classical.choose bb_ex) (p * m) : ℤ) : ZMod (p ^ 2))
        + 5 * ((p:ℕ):ZMod (p^2)) * ((m:ℕ):ZMod (p^2)) * (((Classical.choose bb_ex) m:ℤ):ZMod (p^2)):=by
  have hpm:1 ≤ p * m:=Nat.mul_pos hp.pos hm
  have e:=apery_rec (p * m - 1)
  rw [show p * m - 1 + 2 = p * m + 1 by omega,show p * m - 1 + 1 = p * m by omega] at e
  have e':=congrArg (Int.cast:ℤ → ZMod (p^2)) e
  push_cast at e'
  have hn:((p * m - 1:ℕ):ZMod (p^2)) = ((p:ℕ):ZMod (p^2)) * ((m:ℕ):ZMod (p^2)) - 1:=by
    rw [Nat.cast_sub hpm,Nat.cast_mul,Nat.cast_one]
  rw [hn] at e'
  have l1:=lift p m hp 1 hp.one_lt
  have l0:=lift p m hp 0 hp.pos
  rw [bb_one] at l1
  rw [bb_zero,add_zero] at l0
  push_cast at l1 l0
  set X:=((p:ℕ):ZMod (p^2))
  set M:=((m:ℕ):ZMod (p^2))
  set u1:=(((Classical.choose bb_ex) (p * m + 1):ℤ):ZMod (p^2))
  set u0:=(((Classical.choose bb_ex) (p * m):ℤ):ZMod (p^2))
  linear_combination e' + (-2 * M) * l1 + (11 * M) * l0
    + (M^2 * (-u1 + 11 * u0 + (((Classical.choose bb_ex) (p * m - 1):ℤ):ZMod (p^2)))) * sq_zero p
theorem rank_one_b (p m : ℕ) (hp : p.Prime) (s : ℕ) (hs : s < p) :
    (p:ℤ)^2 ∣ 3 * (Classical.choose bb_ex) (p * m + s) - 3 * (Classical.choose bb_ex) m * (Classical.choose bb_ex) s - (m:ℤ) * (Classical.choose bb_ex) m * ((Classical.choose bb_ex) (p + s) - 3 * (Classical.choose bb_ex) s):=by
  have hp1:=hp.one_lt
  rw [show (p:ℤ)^2 = ((p^2:ℕ):ℤ) by push_cast; ring,← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; simp [bb_zero]
  set Bm:=(((Classical.choose bb_ex) m:ℤ):ZMod (p^2))
  set M:=((m:ℕ):ZMod (p^2))
  have hw := homog (R := ZMod (p ^ 2)) p (fun j hj hjp => unit_small p 2 j hp hj hjp)
    (fun s => 3 * (((Classical.choose bb_ex) (p * m + s) : ℤ) : ZMod (p ^ 2)) - 3 * Bm * (((Classical.choose bb_ex) s : ℤ) : ZMod (p ^ 2))
      - M * Bm * ((((Classical.choose bb_ex) (p + s):ℤ):ZMod (p^2)) - 3 * (((Classical.choose bb_ex) s:ℤ):ZMod (p^2))))
  have hu0:(((Classical.choose bb_ex) (p * m):ℤ):ZMod (p^2)) = Bm:=bb_pm p m hp
  have hv0:(((Classical.choose bb_ex) p:ℤ):ZMod (p^2)) = 3:=by
    have:=bb_pm p 1 hp; rw [mul_one,bb_one] at this; rw [this]; push_cast; ring
  refine hw ?_ ?_ ?_ s hs
  · simp only [add_zero, bb_zero, Int.cast_one, mul_one]
    rw [hu0,hv0]; ring
  · intro _
    have ubm:=ubase p m hp hm
    have ub1:=ubase p 1 hp one_pos
    simp only [mul_one,Nat.cast_one] at ub1
    rw [bb_one] at ub1 ⊢
    push_cast at ub1 ⊢
    linear_combination 3 * ubm - M * Bm * ub1 + 9 * hu0 - 3 * M * Bm * hv0
  · intro s hs2
    have Um:=ustep p m hp s hs2
    have U1:=ustep p 1 hp s hs2
    simp only [mul_one,Nat.cast_one] at U1
    rw [bb_one] at U1
    push_cast at U1
    have rb:=congrArg (Int.cast:ℤ → ZMod (p^2)) (apery_rec s)
    push_cast at rb
    rw [show p + (s + 2) = p + s + 2 by ring,show p + (s + 1) = p + s + 1 by ring] at U1
    rw [show p + (s + 2) = p + s + 2 by ring,show p + (s + 1) = p + s + 1 by ring]
    linear_combination 3 * Um - M * Bm * U1 + (-3 * Bm + 3 * M * Bm) * rb
theorem rank_one_c (p m s : ℕ) (hp : p.Prime) (h5 : p ≠ 5) (hs : 1 ≤ s) (hsp : s < p) :
    (p:ℤ)^2 ∣ 3 * (Classical.choose cc_ex) (p * m + s) - 3 * (Classical.choose bb_ex) m * (Classical.choose cc_ex) s - (m:ℤ) * (Classical.choose bb_ex) m * ((Classical.choose cc_ex) (p + s) - 3 * (Classical.choose cc_ex) s):=by
  obtain ⟨t,rfl⟩:∃ t,s = t + 1:=⟨s - 1,by omega⟩
  have d1:=rank_one_b p m hp (t + 1) hsp
  have d0:=rank_one_b p m hp t (by omega)
  have f1:=five_c (p * m + t)
  have f2:=five_c t
  have f3:=five_c (p + t)
  rw [show p * m + t + 1 = p * m + (t + 1) by ring] at f1
  rw [show p + t + 1 = p + (t + 1) by ring] at f3
  have key : (3 * (Classical.choose cc_ex) (p * m + (t + 1)) - 3 * (Classical.choose bb_ex) m * (Classical.choose cc_ex) (t + 1)
      - (m:ℤ) * (Classical.choose bb_ex) m * ((Classical.choose cc_ex) (p + (t + 1)) - 3 * (Classical.choose cc_ex) (t + 1))) * 5 =
      (3 * (Classical.choose bb_ex) (p * m + (t + 1)) - 3 * (Classical.choose bb_ex) m * (Classical.choose bb_ex) (t + 1) - (m:ℤ) * (Classical.choose bb_ex) m * ((Classical.choose bb_ex) (p + (t + 1)) - 3 * (Classical.choose bb_ex) (t + 1)))
      + 2 * (3 * (Classical.choose bb_ex) (p * m + t) - 3 * (Classical.choose bb_ex) m * (Classical.choose bb_ex) t - (m:ℤ) * (Classical.choose bb_ex) m * ((Classical.choose bb_ex) (p + t) - 3 * (Classical.choose bb_ex) t)):=by
    linear_combination 3 * f1 - 3 * (Classical.choose bb_ex) m * f2 - (m:ℤ) * (Classical.choose bb_ex) m * f3 + 3 * (m:ℤ) * (Classical.choose bb_ex) m * f2
  have hd:(p:ℤ)^2 ∣ _ * 5:=key ▸ dvd_add d1 (dvd_mul_of_dvd_right d0 2)
  have hcop:IsCoprime ((p:ℤ)^2) 5:=by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have hc:Nat.Coprime (p^2) 5 :=
      Nat.Coprime.pow_left 2 ((Nat.coprime_primes hp (by norm_num)).2 h5)
    have h:=Int.gcd_natCast_natCast (p^2) 5
    push_cast at h
    rw [h]; exact hc
  exact hcop.dvd_of_dvd_mul_right hd
end OMA.SisterRank1
namespace OMA.SisterPsi
open Finset OMA.SisterRank1
theorem refl_A (n : ℕ) :
    2 * ∑ s ∈ range (n + 1), (s : ℤ) * (Classical.choose bb_ex) s * (Classical.choose bb_ex) (n - s)
      = (n:ℤ) * ∑ k ∈ range (n + 1),(Classical.choose bb_ex) k * (Classical.choose bb_ex) (n - k):=by
  have h:=Finset.sum_range_reflect (fun s => (s:ℤ) * (Classical.choose bb_ex) s * (Classical.choose bb_ex) (n - s)) (n + 1)
  have h2 : ∑ j ∈ range (n + 1), ((n - j : ℕ) : ℤ) * (Classical.choose bb_ex) (n - j) * (Classical.choose bb_ex) j
      = ∑ s ∈ range (n + 1),(s:ℤ) * (Classical.choose bb_ex) s * (Classical.choose bb_ex) (n - s):=by
    rw [← h]
    apply sum_congr rfl
    intro j hj
    simp only [mem_range] at hj
    simp only [Nat.add_sub_cancel]
    rw [show n - (n - j) = j by omega]
  rw [two_mul]
  nth_rewrite 2 [← h2]
  rw [← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro j hj
  simp only [mem_range] at hj
  have hc:((n - j:ℕ):ℤ) = (n:ℤ) - j:=by omega
  rw [hc]
  ring
theorem refl_B (n : ℕ) :
    2 * ∑ u ∈ range n, ((u : ℤ) + 1) * (Classical.choose bb_ex) u * (Classical.choose bb_ex) (n - 1 - u)
      = ((n:ℤ) + 1) * ∑ u ∈ range n,(Classical.choose bb_ex) u * (Classical.choose bb_ex) (n - 1 - u):=by
  have h:=Finset.sum_range_reflect (fun u => ((u:ℤ) + 1) * (Classical.choose bb_ex) u * (Classical.choose bb_ex) (n - 1 - u)) n
  have h2 : ∑ j ∈ range n, (((n - 1 - j : ℕ) : ℤ) + 1) * (Classical.choose bb_ex) (n - 1 - j) * (Classical.choose bb_ex) j
      = ∑ u ∈ range n,((u:ℤ) + 1) * (Classical.choose bb_ex) u * (Classical.choose bb_ex) (n - 1 - u):=by
    rw [← h]
    apply sum_congr rfl
    intro j hj
    simp only [mem_range] at hj
    rw [show n - 1 - (n - 1 - j) = j by omega]
  rw [two_mul]
  nth_rewrite 2 [← h2]
  rw [← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro j hj
  simp only [mem_range] at hj
  have hc:((n - 1 - j:ℕ):ℤ) = (n:ℤ) - 1 - j:=by omega
  rw [hc]
  ring
theorem ten_sum (n : ℕ) :
    10 * ∑ s ∈ range (n + 1), (s : ℤ) * (Classical.choose cc_ex) s * (Classical.choose bb_ex) (n - s)
      = (n : ℤ) * ∑ k ∈ range (n + 1), (Classical.choose bb_ex) k * (Classical.choose bb_ex) (n - k)
        + 2 * ((n:ℤ) + 1) * ∑ u ∈ range n,(Classical.choose bb_ex) u * (Classical.choose bb_ex) (n - 1 - u):=by
  have hA:=refl_A n
  have hB:=refl_B n
  rw [sum_range_succ'] at hA ⊢
  have e1 : ∀ i ∈ range n, 10 * ((((i + 1 : ℕ) : ℤ)) * (Classical.choose cc_ex) (i + 1) * (Classical.choose bb_ex) (n - (i + 1)))
      = 2 * ((((i + 1 : ℕ) : ℤ)) * (Classical.choose bb_ex) (i + 1) * (Classical.choose bb_ex) (n - (i + 1)))
        + 4 * (((i:ℤ) + 1) * (Classical.choose bb_ex) i * (Classical.choose bb_ex) (n - 1 - i)):=by
    intro i _
    have h5:=five_c i
    rw [show n - 1 - i = n - (i + 1) by omega]
    push_cast
    linear_combination (2 * ((i:ℤ) + 1) * (Classical.choose bb_ex) (n - (i + 1))) * h5
  rw [mul_add,mul_sum,sum_congr rfl e1,sum_add_distrib,← mul_sum,← mul_sum]
  simp only [Nat.cast_zero,zero_mul,mul_zero,add_zero] at hA ⊢
  linear_combination hA + 2 * hB
theorem ten_sum_mod (p : ℕ) [Fact p.Prime] :
    (10 : ZMod p) * ∑ s ∈ range p, (s : ZMod p) * ((Classical.choose cc_ex) s : ZMod p) * ((Classical.choose bb_ex) (p - 1 - s) : ZMod p)
      = - ∑ k ∈ range p,((Classical.choose bb_ex) k:ZMod p) * ((Classical.choose bb_ex) (p - 1 - k):ZMod p):=by
  have hp:1 ≤ p:=(Fact.out:p.Prime).one_lt.le
  have h:=congrArg (fun z:ℤ => (z:ZMod p)) (ten_sum (p - 1))
  simp only [Int.cast_mul,Int.cast_add,Int.cast_sum,Int.cast_natCast,Int.cast_ofNat,
    Int.cast_one] at h
  rw [show p - 1 + 1 = p by omega] at h
  have hc:((p - 1:ℕ):ZMod p) = -1:=by
    rw [Nat.cast_sub hp,ZMod.natCast_self]; simp
  have hc2:((p - 1:ℕ):ZMod p) + 1 = 0:=by rw [hc]; ring
  rw [hc2,hc] at h
  linear_combination h
end OMA.SisterPsi
namespace OMA.SisterH3d
open Finset OMA.SisterRank1 OMA.SisterKappa
open scoped Nat
theorem wz3_term (n k : ℕ) :
    3 * ((n : ℚ) + 1) ^ 3 * (n.choose k : ℚ) ^ 2 * ((n + 1 + k).choose k : ℚ)
      - 2 * ((n:ℚ) + 1)^2 * (n.choose k:ℚ)^2 * ((n + 1 + k).choose k:ℚ)
      - ((n + 1).choose k : ℚ) * (n.choose k : ℚ) * ((n + k).choose k : ℚ) *
          ((k:ℚ) * ((n:ℚ) + 1) * (3 * ((n:ℚ) + 1) - k))
      - ((n:ℚ) + 1)^3 * (n.choose k:ℚ)^2 * ((n + k).choose k:ℚ)
      = ((n:ℚ) + 1) * (
        (if k + 1 = 0 then 0 else 2 * ((n : ℚ) + 1) * ((n : ℚ) - ((k + 1 - 1 : ℕ) : ℚ)) *
          (n.choose (k + 1 - 1):ℚ)^2 * ((n + 1 + (k + 1 - 1)).choose (k + 1 - 1):ℚ))
        - (if k = 0 then 0 else 2 * ((n : ℚ) + 1) * ((n : ℚ) - ((k - 1 : ℕ) : ℚ)) *
          (n.choose (k - 1):ℚ)^2 * ((n + 1 + (k - 1)).choose (k - 1):ℚ))):=by
  rcases k with _ | j
  · simp; ring
  · simp only [Nat.add_sub_cancel, add_eq_zero, one_ne_zero, and_false, if_false]
    rcases (by omega:j + 1 ≤ n ∨ j = n ∨ n + 1 ≤ j) with h | h | h
    · obtain ⟨t, ht⟩ : ∃ t, n = j + 1 + t := ⟨n - (j + 1), by omega⟩
      rw [cq n (j + 1) t (by omega),cq (n + 1 + (j + 1)) (j + 1) (n + 1) (by omega),
        cq (n + 1) (j + 1) (t + 1) (by omega),cq (n + (j + 1)) (j + 1) n (by omega),
        cq n j (t + 1) (by omega),cq (n + 1 + j) j (n + 1) (by omega)]
      rw [f1 (n + 1) n rfl,f1 (j + 1) j rfl,f1 (t + 1) t rfl,
        f2 (n + 1 + (j + 1)) (n + j) (by omega),f1 (n + (j + 1)) (n + j) (by omega),
        f1 (n + 1 + j) (n + j) (by omega)]
      have hq:(n:ℚ) = (j:ℚ) + 1 + (t:ℚ):=by rw [ht]; push_cast; ring
      have h1:(n !:ℚ) ≠ 0:=by positivity
      have h2:(t !:ℚ) ≠ 0:=by positivity
      have h3:(j !:ℚ) ≠ 0:=by positivity
      have h4:((n + j) !:ℚ) ≠ 0:=by positivity
      push_cast
      rw [hq]
      field_simp
      ring
    · subst h
      rw [Nat.choose_eq_zero_of_lt (by omega:j < j + 1)]
      simp only [Nat.choose_self]
      rw [cq (j + 1 + (j + 1)) (j + 1) (j + 1) (by omega),cq (j + 1 + j) j (j + 1) (by omega),
        cq (j + (j + 1)) (j + 1) j (by omega)]
      rw [f2 (j + 1 + (j + 1)) (j + j) (by omega),f1 (j + 1 + j) (j + j) (by omega),
        f1 (j + (j + 1)) (j + j) (by omega),f1 (j + 1) j rfl]
      have h1:(j !:ℚ) ≠ 0:=by positivity
      have h4:((j + j) !:ℚ) ≠ 0:=by positivity
      push_cast
      field_simp
      ring
    · rw [Nat.choose_eq_zero_of_lt (by omega:n < j + 1),
        Nat.choose_eq_zero_of_lt (by omega:n + 1 < j + 1),
        Nat.choose_eq_zero_of_lt (by omega:n < j)]
      simp
theorem wz3_int (n : ℕ) :
    3 * ((n : ℤ) + 1) ^ 3 * ∑ k ∈ range (n + 2), ((n.choose k : ℕ) : ℤ) ^ 2 * (((n + 1 + k).choose k : ℕ) : ℤ)
      - 2 * ((n:ℤ) + 1)^2 * ∑ k ∈ range (n + 2),((n.choose k:ℕ):ℤ)^2 * (((n + 1 + k).choose k:ℕ):ℤ)
      - ∑ k ∈ range (n + 2), (((n + 1).choose k : ℕ) : ℤ) * ((n.choose k : ℕ) : ℤ) * (((n + k).choose k : ℕ) : ℤ) *
          ((k:ℤ) * ((n:ℤ) + 1) * (3 * ((n:ℤ) + 1) - k))
      = ((n:ℤ) + 1)^3 * ∑ k ∈ range (n + 2),((n.choose k:ℕ):ℤ)^2 * (((n + k).choose k:ℕ):ℤ):=by
  have hs:∑ k ∈ range (n + 2),
      (3 * ((n:ℚ) + 1)^3 * (n.choose k:ℚ)^2 * ((n + 1 + k).choose k:ℚ)
      - 2 * ((n:ℚ) + 1)^2 * (n.choose k:ℚ)^2 * ((n + 1 + k).choose k:ℚ)
      - ((n + 1).choose k : ℚ) * (n.choose k : ℚ) * ((n + k).choose k : ℚ) *
          ((k:ℚ) * ((n:ℚ) + 1) * (3 * ((n:ℚ) + 1) - k))
      - ((n:ℚ) + 1)^3 * (n.choose k:ℚ)^2 * ((n + k).choose k:ℚ)) = 0:=by
    rw [sum_congr rfl (fun k _ => wz3_term n k),← mul_sum]
    rw [sum_range_sub (fun k : ℕ => if k = 0 then (0 : ℚ) else 2 * ((n : ℚ) + 1) * ((n : ℚ) - ((k - 1 : ℕ) : ℚ)) *
          (n.choose (k - 1):ℚ)^2 * ((n + 1 + (k - 1)).choose (k - 1):ℚ))]
    simp [Nat.choose_eq_zero_of_lt (by omega:n < n + 1)]
  have hq : ((3 * ((n : ℤ) + 1) ^ 3 * ∑ k ∈ range (n + 2), ((n.choose k : ℕ) : ℤ) ^ 2 * (((n + 1 + k).choose k : ℕ) : ℤ)
      - 2 * ((n:ℤ) + 1)^2 * ∑ k ∈ range (n + 2),((n.choose k:ℕ):ℤ)^2 * (((n + 1 + k).choose k:ℕ):ℤ)
      - ∑ k ∈ range (n + 2), (((n + 1).choose k : ℕ) : ℤ) * ((n.choose k : ℕ) : ℤ) * (((n + k).choose k : ℕ) : ℤ) *
          ((k:ℤ) * ((n:ℤ) + 1) * (3 * ((n:ℤ) + 1) - k))
      - ((n:ℤ) + 1)^3 * ∑ k ∈ range (n + 2),((n.choose k:ℕ):ℤ)^2 * (((n + k).choose k:ℕ):ℤ):ℤ):ℚ) = 0:=by
    push_cast
    rw [← hs,mul_sum,mul_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    ring
  have:=(Int.cast_eq_zero).1 hq
  linear_combination this
theorem wz3 (q n : ℕ) :
    3 * ((n + 1 : ℕ) : ZMod q) ^ 3 * (Classical.choose ee_ex) q (n + 1) - 2 * ((n + 1 : ℕ) : ZMod q) ^ 2 * (Classical.choose ee_ex) q (n + 1)
      - (Classical.choose XA_ex) q (n + 1) = ((n + 1:ℕ):ZMod q)^3 * (((Classical.choose bb_ex) n:ℤ):ZMod q):=by
  have h:=congrArg (fun z:ℤ => (z:ZMod q)) (wz3_int n)
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_add,Int.cast_natCast,
    Int.cast_one,Int.cast_sum] at h
  have hee:(Classical.choose ee_ex) q (n + 1) = ∑ k ∈ range (n + 2),((n.choose k:ℕ):ZMod q)^2 * (((n + 1 + k).choose k:ℕ):ZMod q):=by
    simp only [ee_def,kap_def]
    rw [Nat.add_sub_cancel]
    conv_rhs => rw [sum_range_succ,Nat.choose_eq_zero_of_lt (by omega:n < n + 1)]
    push_cast
    simp
  have hXA : (Classical.choose XA_ex) q (n + 1) = ∑ k ∈ range (n + 2), (((n + 1).choose k : ℕ) : ZMod q) * ((n.choose k : ℕ) : ZMod q) *
      (((n + k).choose k:ℕ):ZMod q) * ((k:ZMod q) * ((n:ZMod q) + 1) * (3 * ((n:ZMod q) + 1) - k)):=by
    simp only [XA_def,tt_def]
    apply sum_congr rfl
    intro k _
    rw [show n + 1 - 1 = n by omega,show n + 1 + k - 1 = n + k by omega]
    push_cast; ring
  have hbb:(((Classical.choose bb_ex) n:ℤ):ZMod q) = ∑ k ∈ range (n + 2),((n.choose k:ℕ):ZMod q)^2 * (((n + k).choose k:ℕ):ZMod q):=by
    simp only [bb_def]
    conv_rhs => rw [sum_range_succ,Nat.choose_eq_zero_of_lt (by omega:n < n + 1)]
    push_cast; simp
  rw [hee,hXA,hbb]
  push_cast
  linear_combination h
end OMA.SisterH3d
namespace OMA.SisterH3d
open Finset OMA.SisterSeed OMA.SisterKappa
theorem alt_one {R : Type*} [CommRing R] (m : ℕ) (hm : 1 ≤ m) :
    ∑ k ∈ range m,(-1:R)^k * ((m.choose (k + 1):ℕ):R) = 1:=by
  have h:=Int.alternating_sum_range_choose (n:=m)
  rw [if_neg (by omega),sum_range_succ'] at h
  have h2:=congrArg (Int.cast:ℤ → R) h
  push_cast at h2
  simp only [Nat.choose_zero_right,Nat.cast_one,mul_one] at h2
  have:∑ k ∈ range m,(-1:R)^k * ((m.choose (k + 1):ℕ):R) =
      -∑ k ∈ range m,(-1:R)^(k + 1) * ((m.choose (k + 1):ℕ):R):=by
    rw [← sum_neg_distrib]; apply sum_congr rfl; intro k _; ring
  rw [this]; linear_combination -h2
theorem shift_c {R : Type*} [CommRing R] (u : ℕ → R) (n k : ℕ)
    (hn:((n + 1:ℕ):R) * u (n + 1) = 1) (hk:((k + 1:ℕ):R) * u (k + 1) = 1) :
    ((n.choose k:ℕ):R) * u (k + 1) = u (n + 1) * (((n + 1).choose (k + 1):ℕ):R):=by
  have e:=congrArg (Nat.cast:ℕ → R) (Nat.add_one_mul_choose_eq n k)
  push_cast at e hn hk
  linear_combination (-(((n.choose k : ℕ) : R)) * u (k + 1)) * hn +
    (u (n + 1) * u (k + 1)) * e + (u (n + 1) * (((n + 1).choose (k + 1):ℕ):R)) * hk
theorem G1 {R : Type*} [CommRing R] (u : ℕ → R) (N : ℕ)
    (hu:∀ k,1 ≤ k → k ≤ N → ((k:ℕ):R) * u k = 1) (n:ℕ) (hn:n ≤ N) :
    ∑ k ∈ range n,(-1:R)^k * ((n.choose (k + 1):ℕ):R) * u (k + 1) =
      ∑ k ∈ range n,u (k + 1):=by
  induction n with
  | zero => simp
  | succ n ih =>
    have e1:∑ k ∈ range (n + 1),(-1:R)^k * (((n + 1).choose (k + 1):ℕ):R) * u (k + 1) =
        ∑ k ∈ range (n + 1),(-1:R)^k * ((n.choose k:ℕ):R) * u (k + 1) +
        ∑ k ∈ range (n + 1),(-1:R)^k * ((n.choose (k + 1):ℕ):R) * u (k + 1):=by
      rw [← sum_add_distrib]; apply sum_congr rfl; intro k _
      rw [Nat.choose_succ_succ]; push_cast; ring
    have e2:∑ k ∈ range (n + 1),(-1:R)^k * ((n.choose k:ℕ):R) * u (k + 1) =
        u (n + 1):=by
      rw [show u (n + 1) = u (n + 1) *
          ∑ k ∈ range (n + 1),(-1:R)^k * (((n + 1).choose (k + 1):ℕ):R) by
        rw [alt_one (n + 1) (by omega),mul_one],mul_sum]
      apply sum_congr rfl; intro k hk
      have hk':=mem_range.mp hk
      rw [mul_assoc,shift_c u n k (hu _ (by omega) hn) (hu _ (by omega) (by omega))]; ring
    rw [e1,e2,sum_range_succ,Nat.choose_succ_self,Nat.cast_zero,mul_zero,zero_mul,
      add_zero,ih (by omega),sum_range_succ,add_comm]
theorem G2 {R : Type*} [CommRing R] (u : ℕ → R) (N : ℕ)
    (hu:∀ k,1 ≤ k → k ≤ N → ((k:ℕ):R) * u k = 1) (n:ℕ) (hn:n ≤ N) :
    ∑ k ∈ range n,(-1:R)^k * ((n.choose (k + 1):ℕ):R) * u (k + 1)^2 =
      ∑ i ∈ range n,(∑ k ∈ range (i + 1),u (k + 1)) * u (i + 1):=by
  induction n with
  | zero => simp
  | succ n ih =>
    have e1:∑ k ∈ range (n + 1),(-1:R)^k * (((n + 1).choose (k + 1):ℕ):R) * u (k + 1)^2 =
        ∑ k ∈ range (n + 1),(-1:R)^k * ((n.choose k:ℕ):R) * u (k + 1)^2 +
        ∑ k ∈ range (n + 1),(-1:R)^k * ((n.choose (k + 1):ℕ):R) * u (k + 1)^2:=by
      rw [← sum_add_distrib]; apply sum_congr rfl; intro k _
      rw [Nat.choose_succ_succ]; push_cast; ring
    have e2:∑ k ∈ range (n + 1),(-1:R)^k * ((n.choose k:ℕ):R) * u (k + 1)^2 =
        u (n + 1) * ∑ k ∈ range (n + 1), (-1 : R) ^ k * (((n + 1).choose (k + 1) : ℕ) : R) *
          u (k + 1):=by
      rw [mul_sum]
      apply sum_congr rfl; intro k hk
      have hk':=mem_range.mp hk
      have:=shift_c u n k (hu _ (by omega) hn) (hu _ (by omega) (by omega))
      linear_combination ((-1:R)^k * u (k + 1)) * this
    rw [e1,e2,G1 u N hu (n + 1) hn,
      sum_range_succ (fun k => (-1:R)^k * ((n.choose (k + 1):ℕ):R) * u (k + 1)^2),
      Nat.choose_succ_self,Nat.cast_zero,mul_zero,zero_mul,add_zero,ih (by omega),
      sum_range_succ (fun i => (∑ k ∈ range (i + 1),u (k + 1)) * u (i + 1))]
    ring
theorem G3 {R : Type*} [CommRing R] (u : ℕ → R) (n : ℕ) :
    2 * ∑ i ∈ range n,(∑ k ∈ range (i + 1),u (k + 1)) * u (i + 1) =
      (∑ k ∈ range n,u (k + 1))^2 + ∑ k ∈ range n,u (k + 1)^2:=by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih,sum_range_succ,sum_range_succ]
    ring
theorem bin_pm1 {R : Type*} [CommRing R] (p : ℕ) (u : ℕ → R)
    (hu:∀ k,1 ≤ k → k ≤ p - 1 → ((k:ℕ):R) * u k = 1) (hp2:(p:R)^2 = 0)
    (k:ℕ) (hk:k ≤ p - 1) :
    (((p - 1).choose k:ℕ):R) = (-1)^k * (1 - p * ∑ i ∈ range k,u (i + 1)):=by
  induction k with
  | zero => simp
  | succ k ih =>
    have e:=congrArg (Nat.cast:ℕ → R) (Nat.choose_succ_right_eq (p - 1) k)
    have hs:((p - 1 - k:ℕ):R) = (p:R) - ((k + 1:ℕ):R):=by
      rw [show p - 1 - k = p - (k + 1) by omega,Nat.cast_sub (by omega)]
    push_cast at e
    rw [hs,ih (by omega)] at e
    have hk1:=hu (k + 1) (by omega) hk
    push_cast at hk1 e ⊢
    rw [sum_range_succ]
    linear_combination (u (k + 1)) * e -
      ((((p - 1).choose (k + 1):ℕ):R) + (-1)^k * (1 - p * ∑ i ∈ range k,u (i + 1))) * hk1 -
      ((-1)^k * (∑ i ∈ range k,u (i + 1)) * u (k + 1)) * hp2
theorem filt_re {M : Type*} [AddCommMonoid M] (p n : ℕ) (hn : n < p) (f : ℕ → M) :
    ∑ l ∈ (range (n + 1)).filter (fun l => ¬ p ∣ l),f l = ∑ k ∈ range n,f (k + 1):=by
  rw [sum_filter,sum_range_succ',if_neg (by simp),add_zero]
  apply sum_congr rfl; intro k hk
  rw [if_pos (Nat.not_dvd_of_pos_of_lt (by omega) (by have:=mem_range.mp hk; omega))]
theorem p_dvd_zero (p : ℕ) (hp : p.Prime) (x : ZMod (p ^ 2)) (h : (p : ZMod (p ^ 2)) * x = 0) :
    ZMod.castHom (pow_dvd_pow p (by norm_num:1 ≤ 2)) (ZMod (p^1)) x = 0:=by
  have:NeZero (p^2):=⟨pow_ne_zero _ hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val x] at h ⊢
  rw [map_natCast,ZMod.natCast_eq_zero_iff]
  rw [← Nat.cast_mul,ZMod.natCast_eq_zero_iff] at h
  rw [pow_one]; exact Nat.dvd_of_mul_dvd_mul_left hp.pos (by rw [← pow_two]; exact h)
theorem glaisher (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (ν : ZMod (p ^ 4))
    (hν:(Classical.choose hinvsq_ex) (p^4) p = (p:ZMod (p^4)) * ν) :
    (p:ZMod (p^4))^3 * (2 * (Classical.choose CC_ex) (p^4) p - 3 * ν) = 0:=by
  have:=Fact.mk hp
  set R:=ZMod (p^2)
  set u:ℕ → R:=fun k => ((k:ℕ):R)⁻¹ with hu_def
  have hu:∀ k,1 ≤ k → k ≤ p - 1 → ((k:ℕ):R) * u k = 1:=by
    intro k h1 h2'
    exact unit_nat p 2 k hp (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have hp2:(p:R)^2 = 0:=by rw [← Nat.cast_pow]; exact ZMod.natCast_self _
  have hpp:p - 1 + 1 = p:=by omega
  have hS:∀ i,∑ l ∈ (range p).filter (fun l => ¬ p ∣ l),(((l:ℕ):R)⁻¹)^i =
      ∑ k ∈ range (p - 1),u (k + 1)^i:=by
    intro i
    rw [show range p = range (p - 1 + 1) by rw [hpp]]
    exact filt_re p (p - 1) (by omega) _
  have hS3:(p:R) * ∑ k ∈ range (p - 1),u (k + 1)^3 = 0:=by
    have:=p_kills p 2 1 3 hp (by norm_num) (by norm_num) (by omega)
    rw [mul_one,hS 3] at this
    simpa using this
  have hH1:(∑ k ∈ range (p - 1),u (k + 1))^2 = 0:=by
    have h0:(p:R) * ∑ k ∈ range (p - 1),u (k + 1) = 0:=by
      have:=p_kills p 2 1 1 hp (by norm_num) (by norm_num) (by omega)
      rw [mul_one,hS 1] at this
      simpa using this
    obtain ⟨y,hy⟩:=ker_mul p 2 1 hp (by norm_num) _ (p_dvd_zero p hp _ h0)
    rw [hy,mul_pow,pow_one,hp2,zero_mul]
  have hG2:=G2 u (p - 1) hu (p - 1) le_rfl
  have hG3:=G3 u (p - 1)
  have hL:∑ k ∈ range (p - 1),(-1:R)^k * (((p - 1).choose (k + 1):ℕ):R) * u (k + 1)^2 =
      ∑ k ∈ range (p - 1), (-(u (k + 1) ^ 2) + (p : R) * ((∑ i ∈ range k, u (i + 1)) * u (k + 1) ^ 2) +
        (p:R) * u (k + 1)^3):=by
    apply sum_congr rfl; intro k hk
    have hk':=mem_range.mp hk
    rw [bin_pm1 p u hu hp2 (k + 1) (by omega),sum_range_succ,pow_succ (-1:R) k]
    have hsq:(-1:R)^k * (-1)^k = 1:=by rw [← mul_pow]; norm_num
    linear_combination (-(1 - (p:R) * (∑ i ∈ range k,u (i + 1) + u (k + 1))) * u (k + 1)^2) * hsq
  rw [hL,sum_add_distrib,sum_add_distrib,sum_neg_distrib,← mul_sum,← mul_sum] at hG2
  have hT:2 * (p:R) * ∑ k ∈ range (p - 1),(∑ i ∈ range k,u (i + 1)) * u (k + 1)^2 =
      3 * ∑ k ∈ range (p - 1),u (k + 1)^2:=by
    linear_combination 2 * hG2 + hG3 + hH1 - 2 * hS3
  have hS2:(Classical.choose hinvsq_ex) (p^2) p = ∑ k ∈ range (p - 1),u (k + 1)^2:=by
    simp only [hinvsq_def]; exact hS 2
  have hC2 : (Classical.choose CC_ex) (p ^ 2) p = ∑ k ∈ range (p - 1), u (k + 1) ^ 3 +
      ∑ k ∈ range (p - 1),(∑ i ∈ range k,u (i + 1)) * u (k + 1)^2:=by
    simp only [CC_def]
    rw [show range p = range (p - 1 + 1) by rw [hpp],filt_re p (p - 1) (by omega),← sum_add_distrib]
    apply sum_congr rfl; intro k hk
    have hk':=mem_range.mp hk
    simp only [hh_def]
    rw [filt_re p k (by omega)]
    ring
  have hmap:=congrArg (ZMod.castHom (pow_dvd_pow p (by norm_num:2 ≤ 4)) (ZMod (p^2))) hν
  rw [h2_map p hp 4 2 (by norm_num),map_mul,map_natCast,hS2] at hmap
  have hz:=kill p 4 2 hp (by norm_num) ((p:ZMod (p^4)) * (2 * (Classical.choose CC_ex) (p^4) p - 3 * ν)) (by
    rw [map_mul,map_sub,map_mul,map_mul,map_natCast,map_ofNat,map_ofNat,
      CC_map p hp 4 2 (by norm_num),hC2]
    linear_combination 2 * hS3 + hT + 3 * hmap)
  norm_num at hz
  linear_combination hz
end OMA.SisterH3d
namespace OMA.SisterH3d
open Finset OMA.SisterSeed OMA.SisterRank1 OMA.SisterKappa
theorem kappa_closed (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (ν : ZMod (p ^ 4))
    (hν:(Classical.choose hinvsq_ex) (p^4) p = (p:ZMod (p^4)) * ν) (n:ℕ) :
    2 * ((((Classical.choose cc_ex) (p * (n + 1)):ℤ):ZMod (p^4)) - (((Classical.choose cc_ex) (n + 1):ℤ):ZMod (p^4))) =
      (p:ZMod (p^4))^3 * (ν * ((n + 1:ℕ):ZMod (p^4))^3 * (((Classical.choose bb_ex) n:ℤ):ZMod (p^4))):=by
  rw [phi_eq p hp h5 ν hν (n + 1) (by omega)]
  have hw:=wz3 (p^4) n
  have hg:=glaisher p hp h5 ν hν
  simp only [Phi_def]
  linear_combination ((p : ZMod (p ^ 4)) ^ 3 * ν) * hw +
    (((n + 1:ℕ):ZMod (p^4))^3 * (Classical.choose ee_ex) (p^4) (n + 1)) * hg
theorem nz (p k:ℕ) (hp:p.Prime) (hk:0 < k) (hkp:k < p):((k:ℕ):ZMod p) ≠ 0:=by
  rw [Ne,ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt hk hkp
theorem w_dvd (p s : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (hs : 1 ≤ s) (hsp : s < p) :
    (p:ℤ) ∣ (Classical.choose cc_ex) (p + s) - 3 * (Classical.choose cc_ex) s:=by
  have:=Fact.mk hp
  obtain ⟨t,rfl⟩:∃ t,s = t + 1:=⟨s - 1,by omega⟩
  have f3:=five_c (p + t)
  have f2:=five_c t
  have l1:=lucas_b p 1 hp (t + 1) hsp
  have l0:=lucas_b p 1 hp t (by omega)
  rw [mul_one,bb_one] at l1 l0
  rw [Nat.add_assoc] at f3
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h5:(5:ZMod p) ≠ 0:=by exact_mod_cast nz p 5 hp (by norm_num) (by omega)
  have e3:=congrArg (Int.cast:ℤ → ZMod p) f3
  have e2:=congrArg (Int.cast:ℤ → ZMod p) f2
  push_cast at e3 e2 l1 l0 ⊢
  have:(5:ZMod p) * ((((Classical.choose cc_ex) (p + (t + 1)):ℤ):ZMod p) - 3 * (((Classical.choose cc_ex) (t + 1):ℤ):ZMod p)) = 0:=by
    linear_combination e3 - 3 * e2 + l1 + 2 * l0
  exact (mul_eq_zero.mp this).resolve_left h5
theorem c_lucas (p m s : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (hs : 1 ≤ s) (hsp : s < p) :
    (((Classical.choose cc_ex) (p * m + s):ℤ):ZMod p) = (((Classical.choose bb_ex) m:ℤ):ZMod p) * (((Classical.choose cc_ex) s:ℤ):ZMod p):=by
  have:=Fact.mk hp
  have h1:=rank_one_c p m s hp (by omega) hs hsp
  have h2:(p:ℤ) ∣ _:=dvd_trans (dvd_pow_self (p:ℤ) two_ne_zero) h1
  have hw:=w_dvd p s hp h7 hs hsp
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h2 hw
  push_cast at h2 hw
  have h3:(3:ZMod p) ≠ 0:=by exact_mod_cast nz p 3 hp (by norm_num) (by omega)
  apply mul_left_cancel₀ h3
  linear_combination h2 + ((m:ZMod p) * (((Classical.choose bb_ex) m:ℤ):ZMod p)) * hw
theorem RK (p m s : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (hs : 1 ≤ s) (hsp : s < p) (w : ℤ)
    (hw:(Classical.choose cc_ex) (p + s) - 3 * (Classical.choose cc_ex) s = p * w) :
    (((Classical.choose cc_ex) (p * m + s):ℤ):ZMod (p^2)) * ((p * m + s:ℕ):ZMod (p^2))⁻¹ =
      (((Classical.choose bb_ex) m : ℤ) : ZMod (p ^ 2)) * ((((Classical.choose cc_ex) s : ℤ) : ZMod (p ^ 2)) * ((s : ℕ) : ZMod (p ^ 2))⁻¹ +
        (p : ZMod (p ^ 2)) * (m : ZMod (p ^ 2)) * ((w : ZMod (p ^ 2)) * (3 : ZMod (p ^ 2))⁻¹ *
          ((s:ℕ):ZMod (p^2))⁻¹ - (((Classical.choose cc_ex) s:ℤ):ZMod (p^2)) * (((s:ℕ):ZMod (p^2))⁻¹)^2)):=by
  have:NeZero (p^2):=⟨pow_ne_zero _ hp.ne_zero⟩
  have h1:=rank_one_c p m s hp (by omega) hs hsp
  rw [hw] at h1
  have h3:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ (p^2)).mpr (by exact_mod_cast h1)
  push_cast at h3
  have hu:=unit_nat p 2 s hp (Nat.not_dvd_of_pos_of_lt hs hsp)
  have i3:(3:ZMod (p^2)) * (3:ZMod (p^2))⁻¹ = 1:=by
    have:=unit_nat p 2 3 hp (Nat.not_dvd_of_pos_of_lt (by norm_num) (by omega))
    exact_mod_cast this
  have hp2:(p:ZMod (p^2))^2 = 0:=by rw [← Nat.cast_pow]; exact ZMod.natCast_self _
  have hinv : ((p * m + s : ℕ) : ZMod (p ^ 2))⁻¹ = ((s : ℕ) : ZMod (p ^ 2))⁻¹ -
      (p:ZMod (p^2)) * (m:ZMod (p^2)) * (((s:ℕ):ZMod (p^2))⁻¹)^2:=by
    rw [show ((p * m + s:ℕ):ZMod (p^2)) = ((s:ℕ):ZMod (p^2)) + (p:ZMod (p^2)) * (m:ZMod (p^2)) by
      push_cast; ring]
    exact inv_add_nil _ _ hu (by rw [mul_pow,hp2,zero_mul])
  rw [hinv]
  set C:=(((Classical.choose cc_ex) (p * m + s):ℤ):ZMod (p^2))
  set b:=(((Classical.choose bb_ex) m:ℤ):ZMod (p^2))
  set c:=(((Classical.choose cc_ex) s:ℤ):ZMod (p^2))
  set u:=((s:ℕ):ZMod (p^2))⁻¹
  set t:=(3:ZMod (p^2))⁻¹
  set P:=(p:ZMod (p^2))
  set M:=(m:ZMod (p^2))
  linear_combination (t * (u - P * M * u ^ 2)) * h3 - ((C - b * c) * (u - P * M * u ^ 2)) * i3 -
    (t * M^2 * b * (w:ZMod (p^2)) * u^2) * hp2
theorem abstractX {R : Type*} [CommRing R] (P : R) (hP : P ^ 2 = 0) (n : ℕ) (α γ : ℕ → R)
    (B B' M M':R) (hMM:P * (M + M') = -P) :
    ∑ s ∈ range n,(B * (α (s + 1) + P * M * γ (s + 1))) * (B' * (α (n - s) + P * M' * γ (n - s))) =
      B * B' * ∑ s ∈ range n,(α (s + 1) - P * γ (s + 1)) * α (n - s):=by
  have hr:∑ s ∈ range n,α (s + 1) * γ (n - s) = ∑ s ∈ range n,γ (s + 1) * α (n - s):=by
    rw [← sum_range_reflect (fun s => γ (s + 1) * α (n - s)) n]
    apply sum_congr rfl; intro s hs
    have:=mem_range.mp hs
    rw [show n - 1 - s + 1 = n - s by omega,show n - (n - 1 - s) = s + 1 by omega,mul_comm]
  have e1:∑ s ∈ range n,(B * (α (s + 1) + P * M * γ (s + 1))) * (B' * (α (n - s) + P * M' * γ (n - s))) =
      B * B' * (∑ s ∈ range n, α (s + 1) * α (n - s) + P * M * ∑ s ∈ range n, γ (s + 1) * α (n - s) +
        P * M' * ∑ s ∈ range n,α (s + 1) * γ (n - s)):=by
    rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib,mul_sum]
    apply sum_congr rfl; intro s _
    linear_combination (B * B' * M * M' * γ (s + 1) * γ (n - s)) * hP
  rw [e1,hr]
  have e2:∑ s ∈ range n,(α (s + 1) - P * γ (s + 1)) * α (n - s) =
      ∑ s ∈ range n,α (s + 1) * α (n - s) - P * ∑ s ∈ range n,γ (s + 1) * α (n - s):=by
    rw [mul_sum,← sum_sub_distrib]; apply sum_congr rfl; intro s _; ring
  rw [e2]
  linear_combination (B * B' * ∑ s ∈ range n,γ (s + 1) * α (n - s)) * hMM
theorem filt_blocks {M : Type*} [AddCommMonoid M] (p L : ℕ) (hp : 0 < p) (f : ℕ → M) :
    ∑ a ∈ (range (p * L + 1)).filter (fun a => ¬ p ∣ a),f a =
      ∑ m ∈ range L,∑ s ∈ range (p - 1),f (p * m + (s + 1)):=by
  rw [filter_succ,sum_filter,sum_mul_blocks]
  apply sum_congr rfl; intro m _
  rw [show range p = range (p - 1 + 1) by rw [Nat.sub_add_cancel hp],sum_range_succ',
    if_neg (by simp),add_zero]
  apply sum_congr rfl; intro s hs
  have:=mem_range.mp hs
  rw [if_pos]
  intro hd
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) ((Nat.dvd_add_right (dvd_mul_right p m)).mp hd)
theorem X_eq (p j : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (hj : 0 < j) (w : ℕ → ℤ)
    (hw:∀ s,1 ≤ s → s < p → (Classical.choose cc_ex) (p + s) - 3 * (Classical.choose cc_ex) s = p * w s) :
    ∑ a ∈ (range (p * (p * j) + 1)).filter (fun a => ¬ p ∣ a),
      (((Classical.choose cc_ex) a : ℤ) : ZMod (p ^ 2)) * ((a : ℕ) : ZMod (p ^ 2))⁻¹ *
        ((((Classical.choose cc_ex) (p * (p * j) - a):ℤ):ZMod (p^2)) * ((p * (p * j) - a:ℕ):ZMod (p^2))⁻¹) =
    ∑ m ∈ range (p * j), (((Classical.choose bb_ex) m : ℤ) : ZMod (p ^ 2)) * (((Classical.choose bb_ex) (p * j - 1 - m) : ℤ) : ZMod (p ^ 2)) *
      ∑ s ∈ range (p - 1),
        ((((Classical.choose cc_ex) (s + 1) : ℤ) : ZMod (p ^ 2)) * ((s + 1 : ℕ) : ZMod (p ^ 2))⁻¹ -
          (p : ZMod (p ^ 2)) * ((w (s + 1) : ZMod (p ^ 2)) * (3 : ZMod (p ^ 2))⁻¹ * ((s + 1 : ℕ) : ZMod (p ^ 2))⁻¹ -
            (((Classical.choose cc_ex) (s + 1):ℤ):ZMod (p^2)) * (((s + 1:ℕ):ZMod (p^2))⁻¹)^2)) *
        ((((Classical.choose cc_ex) (p - 1 - s):ℤ):ZMod (p^2)) * ((p - 1 - s:ℕ):ZMod (p^2))⁻¹):=by
  have hp2:(p:ZMod (p^2))^2 = 0:=by rw [← Nat.cast_pow]; exact ZMod.natCast_self _
  rw [filt_blocks p (p * j) hp.pos]
  apply sum_congr rfl; intro m hm
  have hm':=mem_range.mp hm
  have hpj:p * (p * j) = p * m + p * (p * j - 1 - m) + p:=by
    rw [← mul_add,← Nat.mul_succ]; congr 1; omega
  rw [sum_congr rfl (fun s hs => by
    have hs':=mem_range.mp hs
    rw [show p * (p * j) - (p * m + (s + 1)) = p * (p * j - 1 - m) + (p - 1 - s) by omega,
      RK p m (s + 1) hp h7 (by omega) (by omega) (w (s + 1)) (hw _ (by omega) (by omega)),
      RK p (p * j - 1 - m) (p - 1 - s) hp h7 (by omega) (by omega) (w (p - 1 - s)) (hw _ (by omega) (by omega))])]
  apply abstractX (p : ZMod (p ^ 2)) hp2 (p - 1)
    (fun s => (((Classical.choose cc_ex) s:ℤ):ZMod (p^2)) * ((s:ℕ):ZMod (p^2))⁻¹)
    (fun s => (w s : ZMod (p ^ 2)) * (3 : ZMod (p ^ 2))⁻¹ * ((s : ℕ) : ZMod (p ^ 2))⁻¹ -
      (((Classical.choose cc_ex) s:ℤ):ZMod (p^2)) * (((s:ℕ):ZMod (p^2))⁻¹)^2)
  have hc:((p * j - 1 - m:ℕ):ZMod (p^2)) = (p:ZMod (p^2)) * j - 1 - m:=by
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by nlinarith)]; push_cast; ring
  rw [hc]
  linear_combination (j:ZMod (p^2)) * hp2
theorem E_mod (p j : ℕ) (hp : p.Prime) :
    ∑ m ∈ range (p * j),(((Classical.choose bb_ex) m:ℤ):ZMod p) * (((Classical.choose bb_ex) (p * j - 1 - m):ℤ):ZMod p) =
      (∑ k ∈ range p, (((Classical.choose bb_ex) k : ℤ) : ZMod p) * (((Classical.choose bb_ex) (p - 1 - k) : ℤ) : ZMod p)) *
        ∑ a ∈ range j,(((Classical.choose bb_ex) a:ℤ):ZMod p) * (((Classical.choose bb_ex) (j - 1 - a):ℤ):ZMod p):=by
  rw [sum_mul_blocks,mul_sum]
  apply sum_congr rfl; intro a ha
  have ha':=mem_range.mp ha
  rw [sum_mul]
  apply sum_congr rfl; intro s hs
  have hs':=mem_range.mp hs
  have hpj:p * j = p * a + p * (j - 1 - a) + p:=by
    rw [← mul_add,← Nat.mul_succ]; congr 1; omega
  rw [show p * j - 1 - (p * a + s) = p * (j - 1 - a) + (p - 1 - s) by omega,
    lucas_b p a hp s hs',lucas_b p (j - 1 - a) hp (p - 1 - s) (by omega)]
  ring
theorem Q10 (p : ℕ) (hp : p.Prime) :
    (10 : ZMod p) * ∑ s ∈ range (p - 1), (((Classical.choose cc_ex) (p - 1 - s) : ℤ) : ZMod p) * ((s + 1 : ℕ) : ZMod p) *
      (((Classical.choose bb_ex) s:ℤ):ZMod p) = ∑ k ∈ range p,(((Classical.choose bb_ex) k:ℤ):ZMod p) * (((Classical.choose bb_ex) (p - 1 - k):ℤ):ZMod p):=by
  have:=Fact.mk hp
  have h:=OMA.SisterPsi.ten_sum_mod p
  have hpp:p - 1 + 1 = p:=Nat.sub_add_cancel hp.one_lt.le
  have e:∑ s ∈ range p,(s:ZMod p) * (((Classical.choose cc_ex) s:ℤ):ZMod p) * (((Classical.choose bb_ex) (p - 1 - s):ℤ):ZMod p) =
      -∑ s ∈ range (p - 1),(((Classical.choose cc_ex) (p - 1 - s):ℤ):ZMod p) * ((s + 1:ℕ):ZMod p) * (((Classical.choose bb_ex) s:ℤ):ZMod p):=by
    rw [show range p = range (p - 1 + 1) by rw [hpp],sum_range_succ',Nat.cast_zero,zero_mul,zero_mul,add_zero,
      ← sum_range_reflect _ (p - 1),← sum_neg_distrib]
    apply sum_congr rfl; intro s hs
    have hs':=mem_range.mp hs
    rw [show p - 1 - 1 - s + 1 = p - 1 - s by omega,show p - 1 - (p - 1 - s) = s by omega,
      show ((p - 1 - s:ℕ):ZMod p) = -((s + 1:ℕ):ZMod p) by
        rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),ZMod.natCast_self]; push_cast; ring]
    ring
  rw [e] at h
  linear_combination -h
theorem pk_zero (p E : ℕ) (hp : p.Prime) (x : ZMod (p ^ (E + 1))) (h : (p : ZMod (p ^ (E + 1))) ^ E * x = 0) :
    ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero E)) (ZMod p) x = 0:=by
  have:NeZero (p^(E + 1)):=⟨pow_ne_zero _ hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val x] at h ⊢
  rw [map_natCast,ZMod.natCast_eq_zero_iff]
  rw [← Nat.cast_pow,← Nat.cast_mul,ZMod.natCast_eq_zero_iff] at h
  have h':p^E * p ∣ p^E * x.val:=by rw [← pow_succ]; exact h
  exact Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos E) h'
theorem kap2 (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (ν : ZMod (p ^ 4))
    (hν:(Classical.choose hinvsq_ex) (p^4) p = (p:ZMod (p^4)) * ν) (n:ℕ) (κ:ℤ)
    (hκ:(Classical.choose cc_ex) (p * (n + 1)) - (Classical.choose cc_ex) (n + 1) = (p:ℤ)^3 * κ) :
    2 * (κ : ZMod p) = ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero 3)) (ZMod p) ν *
      ((n + 1:ℕ):ZMod p)^3 * (((Classical.choose bb_ex) n:ℤ):ZMod p):=by
  have hk:=kappa_closed p hp (by omega) ν hν n
  have hc:=congrArg (Int.cast:ℤ → ZMod (p^4)) hκ
  push_cast at hc
  rw [hc] at hk
  have hz := pk_zero p 3 hp (2 * (κ : ZMod (p ^ 4)) - ν * ((n + 1 : ℕ) : ZMod (p ^ 4)) ^ 3 * (((Classical.choose bb_ex) n : ℤ) : ZMod (p ^ 4)))
    (by linear_combination hk)
  rw [map_sub,map_mul,map_mul,map_mul,map_pow,map_ofNat,map_intCast,map_intCast,map_natCast,sub_eq_zero] at hz
  exact hz
theorem Y_mod (p j : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (ν : ZMod (p ^ 4))
    (hν:(Classical.choose hinvsq_ex) (p^4) p = (p:ZMod (p^4)) * ν) (κ:ℕ → ℤ)
    (hκ:∀ k,¬ p ∣ k → (Classical.choose cc_ex) (p * k) - (Classical.choose cc_ex) k = (p:ℤ)^3 * κ k) :
    (10:ZMod p) * ∑ k ∈ (range (p * j + 1)).filter (fun k => ¬ p ∣ k),
      2 * ((((Classical.choose cc_ex) (p * j - k):ℤ):ZMod p) * ((p * j - k:ℕ):ZMod p)⁻¹) * ((κ k:ZMod p) * ((k:ℕ):ZMod p)⁻¹) =
    -(ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero 3)) (ZMod p) ν) *
      (∑ a ∈ range j,(((Classical.choose bb_ex) a:ℤ):ZMod p) * (((Classical.choose bb_ex) (j - 1 - a):ℤ):ZMod p)) *
      ∑ k ∈ range p,(((Classical.choose bb_ex) k:ℤ):ZMod p) * (((Classical.choose bb_ex) (p - 1 - k):ℤ):ZMod p):=by
  have:=Fact.mk hp
  set νp:=ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero 3)) (ZMod p) ν
  rw [← Q10 p hp,filt_blocks p j hp.pos]
  have key:∀ m ∈ range j,∀ s ∈ range (p - 1),
      2 * ((((Classical.choose cc_ex) (p * j - (p * m + (s + 1))) : ℤ) : ZMod p) * ((p * j - (p * m + (s + 1)) : ℕ) : ZMod p)⁻¹) *
        ((κ (p * m + (s + 1)):ZMod p) * ((p * m + (s + 1):ℕ):ZMod p)⁻¹) =
      -νp * ((((Classical.choose bb_ex) m : ℤ) : ZMod p) * (((Classical.choose bb_ex) (j - 1 - m) : ℤ) : ZMod p)) *
        ((((Classical.choose cc_ex) (p - 1 - s):ℤ):ZMod p) * ((s + 1:ℕ):ZMod p) * (((Classical.choose bb_ex) s:ℤ):ZMod p)):=by
    intro m hm s hs
    have hm':=mem_range.mp hm
    have hs':=mem_range.mp hs
    have hnd:¬ p ∣ p * m + (s + 1):=fun hd =>
      Nat.not_dvd_of_pos_of_lt (by omega) (by omega) ((Nat.dvd_add_right (dvd_mul_right p m)).mp hd)
    have hk2:=kap2 p hp h7 ν hν (p * m + s) (κ (p * m + (s + 1))) (hκ _ hnd)
    rw [lucas_b p m hp s (by omega)] at hk2
    rw [show p * j - (p * m + (s + 1)) = p * (j - 1 - m) + (p - 1 - s) by
        rcases Nat.eq_zero_or_pos j with h | h
        · omega
        · have:p * j = p * (j - 1 - m) + p * m + p:=by
            rw [← mul_add,← Nat.mul_succ]; congr 1; omega
          omega,
      c_lucas p (j - 1 - m) (p - 1 - s) hp h7 (by omega) (by omega)]
    have hx:((s + 1:ℕ):ZMod p) ≠ 0:=nz p (s + 1) hp (by omega) (by omega)
    have e1:((p * (j - 1 - m) + (p - 1 - s):ℕ):ZMod p) = -((s + 1:ℕ):ZMod p):=by
      rw [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,zero_add,
        Nat.cast_sub (by omega),Nat.cast_sub (by omega),ZMod.natCast_self]; push_cast; ring
    have e2:((p * m + (s + 1):ℕ):ZMod p) = ((s + 1:ℕ):ZMod p):=by
      rw [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,zero_add]
    have e3:((p * m + s + 1:ℕ):ZMod p) = ((s + 1:ℕ):ZMod p):=by
      rw [← e2]; ring_nf
    rw [e3] at hk2
    rw [e1,e2,inv_neg]
    have h2:(2:ZMod p) ≠ 0:=by exact_mod_cast nz p 2 hp (by norm_num) (by omega)
    have hκ':(κ (p * m + (s + 1)):ZMod p) =
        νp * ((s + 1:ℕ):ZMod p)^3 * ((((Classical.choose bb_ex) m:ℤ):ZMod p) * (((Classical.choose bb_ex) s:ℤ):ZMod p)) / 2:=by
      rw [← hk2]; field_simp
    rw [hκ']
    field_simp
  rw [sum_congr rfl (fun m hm => sum_congr rfl (key m hm))]
  simp only [← mul_sum,← sum_mul]
  ring
theorem three_unit (p:ℕ) (hp:p.Prime) (h7:7 ≤ p):(3:ZMod (p^2)) * 3⁻¹ = 1:=by
  have:=unit_nat p 2 3 hp (fun h => by have:=Nat.le_of_dvd (by norm_num) h; omega)
  exact_mod_cast this
theorem Z_core (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (w : ℕ → ℤ)
    (hw:∀ s,1 ≤ s → s < p → (Classical.choose cc_ex) (p + s) - 3 * (Classical.choose cc_ex) s = p * w s)
    (hcore : (10 : ZMod (p ^ 2)) * ∑ s ∈ Ico 1 p, (((Classical.choose cc_ex) (p - s) : ℤ) : ZMod (p ^ 2)) *
        (((6 * (Classical.choose cc_ex) s - (Classical.choose cc_ex) (p + s) : ℤ) : ZMod (p ^ 2)) +
          3 * (p:ZMod (p^2)) * (((Classical.choose cc_ex) s:ℤ):ZMod (p^2)) * ((s:ℕ):ZMod (p^2))⁻¹) *
        ((s * (p - s):ℕ):ZMod (p^2))⁻¹ =
      3 * ∑ k ∈ Ico 1 p,(((k:ℕ):ZMod (p^2))⁻¹)^2) :
    (10:ZMod (p^2)) * ∑ s ∈ range (p - 1),
        ((((Classical.choose cc_ex) (s + 1) : ℤ) : ZMod (p ^ 2)) * ((s + 1 : ℕ) : ZMod (p ^ 2))⁻¹ -
          (p : ZMod (p ^ 2)) * ((w (s + 1) : ZMod (p ^ 2)) * (3 : ZMod (p ^ 2))⁻¹ * ((s + 1 : ℕ) : ZMod (p ^ 2))⁻¹ -
            (((Classical.choose cc_ex) (s + 1):ℤ):ZMod (p^2)) * (((s + 1:ℕ):ZMod (p^2))⁻¹)^2)) *
        ((((Classical.choose cc_ex) (p - 1 - s):ℤ):ZMod (p^2)) * ((p - 1 - s:ℕ):ZMod (p^2))⁻¹) = (Classical.choose hinvsq_ex) (p^2) p:=by
  have h3:=three_unit p hp h7
  have hH:(Classical.choose hinvsq_ex) (p^2) p = ∑ k ∈ Ico 1 p,(((k:ℕ):ZMod (p^2))⁻¹)^2:=by
    simp only [hinvsq_def]
    rw [show range p = range (p - 1 + 1) by rw [Nat.sub_add_cancel hp.one_lt.le],filt_re p (p - 1) (by omega),
      sum_Ico_eq_sum_range]
    apply sum_congr rfl; intro k _; rw [add_comm 1 k]
  have hZ : ∑ s ∈ Ico 1 p, (((Classical.choose cc_ex) (p - s) : ℤ) : ZMod (p ^ 2)) *
        (((6 * (Classical.choose cc_ex) s - (Classical.choose cc_ex) (p + s) : ℤ) : ZMod (p ^ 2)) +
          3 * (p:ZMod (p^2)) * (((Classical.choose cc_ex) s:ℤ):ZMod (p^2)) * ((s:ℕ):ZMod (p^2))⁻¹) *
        ((s * (p - s):ℕ):ZMod (p^2))⁻¹ = 3 * ∑ s ∈ range (p - 1),
        ((((Classical.choose cc_ex) (s + 1) : ℤ) : ZMod (p ^ 2)) * ((s + 1 : ℕ) : ZMod (p ^ 2))⁻¹ -
          (p : ZMod (p ^ 2)) * ((w (s + 1) : ZMod (p ^ 2)) * (3 : ZMod (p ^ 2))⁻¹ * ((s + 1 : ℕ) : ZMod (p ^ 2))⁻¹ -
            (((Classical.choose cc_ex) (s + 1):ℤ):ZMod (p^2)) * (((s + 1:ℕ):ZMod (p^2))⁻¹)^2)) *
        ((((Classical.choose cc_ex) (p - 1 - s):ℤ):ZMod (p^2)) * ((p - 1 - s:ℕ):ZMod (p^2))⁻¹):=by
    rw [sum_Ico_eq_sum_range,mul_sum]
    apply sum_congr rfl; intro s hs
    have hs':=mem_range.mp hs
    have hw':=congrArg (Int.cast:ℤ → ZMod (p^2)) (hw (s + 1) (by omega) (by omega))
    push_cast at hw'
    rw [← add_assoc] at hw'
    have hu1:=unit_nat p 2 (s + 1) hp (fun h => by have:=Nat.le_of_dvd (by omega) h; omega)
    have hu2:=unit_nat p 2 (p - 1 - s) hp (fun h => by have:=Nat.le_of_dvd (by omega) h; omega)
    have hm:(((s + 1) * (p - 1 - s):ℕ):ZMod (p^2))⁻¹ =
        ((s + 1:ℕ):ZMod (p^2))⁻¹ * ((p - 1 - s:ℕ):ZMod (p^2))⁻¹:=by
      apply ZMod.inv_eq_of_mul_eq_one
      rw [Nat.cast_mul]
      linear_combination ((p - 1 - s:ℕ):ZMod (p^2)) * ((p - 1 - s:ℕ):ZMod (p^2))⁻¹ * hu1 + hu2
    rw [show p - (1 + s) = p - 1 - s by omega,show 1 + s = s + 1 by ring,hm]
    push_cast
    linear_combination -((((Classical.choose cc_ex) (p - 1 - s) : ℤ) : ZMod (p ^ 2)) * ((p - 1 - s : ℕ) : ZMod (p ^ 2))⁻¹ *
      ((s:ZMod (p^2)) + 1)⁻¹) * hw' +
      ((((Classical.choose cc_ex) (p - 1 - s):ℤ):ZMod (p^2)) * ((p - 1 - s:ℕ):ZMod (p^2))⁻¹ *
      ((s:ZMod (p^2)) + 1)⁻¹ * (p:ZMod (p^2)) * (w (s + 1):ZMod (p^2))) * h3
  rw [hZ,← hH] at hcore
  linear_combination (3 : ZMod (p ^ 2))⁻¹ * hcore - ((10 : ZMod (p ^ 2)) * ∑ s ∈ range (p - 1),
        ((((Classical.choose cc_ex) (s + 1) : ℤ) : ZMod (p ^ 2)) * ((s + 1 : ℕ) : ZMod (p ^ 2))⁻¹ -
          (p : ZMod (p ^ 2)) * ((w (s + 1) : ZMod (p ^ 2)) * (3 : ZMod (p ^ 2))⁻¹ * ((s + 1 : ℕ) : ZMod (p ^ 2))⁻¹ -
            (((Classical.choose cc_ex) (s + 1):ℤ):ZMod (p^2)) * (((s + 1:ℕ):ZMod (p^2))⁻¹)^2)) *
        ((((Classical.choose cc_ex) (p - 1 - s):ℤ):ZMod (p^2)) * ((p - 1 - s:ℕ):ZMod (p^2))⁻¹) - (Classical.choose hinvsq_ex) (p^2) p) * h3
theorem L2Z (p j : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (hj : 0 < j) (κ : ℕ → ℤ)
    (hκ:∀ k,¬ p ∣ k → (Classical.choose cc_ex) (p * k) - (Classical.choose cc_ex) k = (p:ℤ)^3 * κ k)
    (hcore : (10 : ZMod (p ^ 2)) * ∑ s ∈ Ico 1 p, (((Classical.choose cc_ex) (p - s) : ℤ) : ZMod (p ^ 2)) *
        (((6 * (Classical.choose cc_ex) s - (Classical.choose cc_ex) (p + s) : ℤ) : ZMod (p ^ 2)) +
          3 * (p:ZMod (p^2)) * (((Classical.choose cc_ex) s:ℤ):ZMod (p^2)) * ((s:ℕ):ZMod (p^2))⁻¹) *
        ((s * (p - s):ℕ):ZMod (p^2))⁻¹ =
      3 * ∑ k ∈ Ico 1 p,(((k:ℕ):ZMod (p^2))⁻¹)^2) :
    ∑ a ∈ (range (p * (p * j) + 1)).filter (fun a => ¬ p ∣ a),
      (((Classical.choose cc_ex) a : ℤ) : ZMod (p ^ 2)) * ((a : ℕ) : ZMod (p ^ 2))⁻¹ *
        ((((Classical.choose cc_ex) (p * (p * j) - a):ℤ):ZMod (p^2)) * ((p * (p * j) - a:ℕ):ZMod (p^2))⁻¹) + (p:ZMod (p^2)) * ∑ k ∈ (range (p * j + 1)).filter (fun k => ¬ p ∣ k),
      2 * ((((Classical.choose cc_ex) (p * j - k) : ℤ) : ZMod (p ^ 2)) * ((p * j - k : ℕ) : ZMod (p ^ 2))⁻¹) *
        ((κ k:ZMod (p^2)) * ((k:ℕ):ZMod (p^2))⁻¹) = 0:=by
  have:=Fact.mk hp
  have hex:∀ s,∃ w:ℤ,1 ≤ s → s < p → (Classical.choose cc_ex) (p + s) - 3 * (Classical.choose cc_ex) s = p * w:=by
    intro s
    by_cases h:1 ≤ s ∧ s < p
    · obtain ⟨w,hw⟩:=w_dvd p s hp h7 h.1 h.2; exact ⟨w,fun _ _ => hw⟩
    · exact ⟨0,fun h1 h2 => absurd ⟨h1,h2⟩ h⟩
  choose w hw using hex
  obtain ⟨ν,hν⟩:=exists_nu p hp (by omega)
  have hZ:=Z_core p hp h7 w hw hcore
  rw [X_eq p j hp h7 hj w hw,← sum_mul]
  generalize (∑ s ∈ range (p - 1),
        ((((Classical.choose cc_ex) (s + 1) : ℤ) : ZMod (p ^ 2)) * ((s + 1 : ℕ) : ZMod (p ^ 2))⁻¹ -
          (p : ZMod (p ^ 2)) * ((w (s + 1) : ZMod (p ^ 2)) * (3 : ZMod (p ^ 2))⁻¹ * ((s + 1 : ℕ) : ZMod (p ^ 2))⁻¹ -
            (((Classical.choose cc_ex) (s + 1):ℤ):ZMod (p^2)) * (((s + 1:ℕ):ZMod (p^2))⁻¹)^2)) *
        ((((Classical.choose cc_ex) (p - 1 - s):ℤ):ZMod (p^2)) * ((p - 1 - s:ℕ):ZMod (p^2))⁻¹)) = Z at hZ ⊢
  have hH2 : (Classical.choose hinvsq_ex) (p ^ 2) p = (p : ZMod (p ^ 2)) *
      ZMod.castHom (pow_dvd_pow p (by norm_num:2 ≤ 4)) (ZMod (p^2)) ν:=by
    rw [← h2_map p hp 4 2 (by norm_num),hν,map_mul,map_natCast]
  rw [hH2] at hZ
  have hd:p ∣ p^2:=dvd_pow_self p two_ne_zero
  have hcomp:(ZMod.castHom hd (ZMod p)).comp (ZMod.castHom (pow_dvd_pow p (by norm_num:2 ≤ 4)) (ZMod (p^2))) =
      ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero 3)) (ZMod p):=RingHom.ext_zmod _ _
  have hmapν:ZMod.castHom hd (ZMod p) (ZMod.castHom (pow_dvd_pow p (by norm_num:2 ≤ 4)) (ZMod (p^2)) ν) =
      ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero 3)) (ZMod p) ν:=by
    rw [← hcomp]; rfl
  generalize ZMod.castHom (pow_dvd_pow p (by norm_num:2 ≤ 4)) (ZMod (p^2)) ν = ν2 at hZ hmapν
  have hmapE : ZMod.castHom hd (ZMod p)
      (∑ m ∈ range (p * j),(((Classical.choose bb_ex) m:ℤ):ZMod (p^2)) * (((Classical.choose bb_ex) (p * j - 1 - m):ℤ):ZMod (p^2))) =
      ∑ m ∈ range (p * j),(((Classical.choose bb_ex) m:ℤ):ZMod p) * (((Classical.choose bb_ex) (p * j - 1 - m):ℤ):ZMod p):=by
    simp only [map_sum,map_mul,map_intCast]
  have hmapY:ZMod.castHom hd (ZMod p) (∑ k ∈ (range (p * j + 1)).filter (fun k => ¬ p ∣ k),
      2 * ((((Classical.choose cc_ex) (p * j - k) : ℤ) : ZMod (p ^ 2)) * ((p * j - k : ℕ) : ZMod (p ^ 2))⁻¹) *
        ((κ k:ZMod (p^2)) * ((k:ℕ):ZMod (p^2))⁻¹)) =
      ∑ k ∈ (range (p * j + 1)).filter (fun k => ¬ p ∣ k),
      2 * ((((Classical.choose cc_ex) (p * j - k):ℤ):ZMod p) * ((p * j - k:ℕ):ZMod p)⁻¹) * ((κ k:ZMod p) * ((k:ℕ):ZMod p)⁻¹):=by
    rw [map_sum]; apply sum_congr rfl; intro k hk
    have hk':=mem_filter.mp hk
    have hkr:=mem_range.mp hk'.1
    have hk2:¬ p ∣ p * j - k:=fun h => by
      have:=Nat.dvd_sub (dvd_mul_right p j) h
      rw [Nat.sub_sub_self (by omega)] at this
      exact hk'.2 this
    rw [map_mul,map_mul,map_mul,map_mul,map_ofNat,map_intCast,map_intCast,
      cinv _ _ _ hd (coprime_of_not_dvd hp hk2 2),cinv _ _ _ hd (coprime_of_not_dvd hp hk'.2 2)]
  generalize (∑ m ∈ range (p * j),(((Classical.choose bb_ex) m:ℤ):ZMod (p^2)) * (((Classical.choose bb_ex) (p * j - 1 - m):ℤ):ZMod (p^2))) = E at hmapE ⊢
  generalize (∑ k ∈ (range (p * j + 1)).filter (fun k => ¬ p ∣ k),
      2 * ((((Classical.choose cc_ex) (p * j - k) : ℤ) : ZMod (p ^ 2)) * ((p * j - k : ℕ) : ZMod (p ^ 2))⁻¹) *
        ((κ k:ZMod (p^2)) * ((k:ℕ):ZMod (p^2))⁻¹)) = Y at hmapY ⊢
  have hx:ZMod.castHom hd (ZMod p) (E * ν2 + 10 * Y) = 0:=by
    rw [map_add,map_mul,map_mul,map_ofNat,hmapE,hmapν,hmapY,Y_mod p j hp h7 ν hν κ hκ,E_mod p j hp]
    ring
  have hk:=kill1 p 2 hp (by norm_num) hd _ hx
  rw [show (2:ℕ) - 1 = 1 from rfl,pow_one] at hk
  have h10:(10:ZMod (p^2)) * 10⁻¹ = 1:=by
    have h10':¬ p ∣ 10:=fun h => by
      rw [show (10:ℕ) = 2 * 5 by norm_num] at h
      rcases (Nat.Prime.dvd_mul hp).mp h with h | h
      · have:=Nat.le_of_dvd (by norm_num) h; omega
      · have:=Nat.le_of_dvd (by norm_num) h; omega
    have:=unit_nat p 2 10 hp h10'
    exact_mod_cast this
  linear_combination ((10 : ZMod (p ^ 2))⁻¹ * E) * hZ + (10 : ZMod (p ^ 2))⁻¹ * hk -
    (E * Z + (p:ZMod (p^2)) * Y) * h10
end OMA.SisterH3d
namespace SisterSteps.AltA208675
open Finset
theorem alt_pascal (N : ℕ) (f : ℕ → ℤ) :
    ∑ i ∈ range (N + 2),(-1:ℤ)^i * ((N + 1).choose i:ℤ) * f i =
      ∑ i ∈ range (N + 1),(-1:ℤ)^i * (N.choose i:ℤ) * (f i - f (i + 1)):=by
  have hA:∑ i ∈ range (N + 2),(-1:ℤ)^i * (N.choose i:ℤ) * f i =
      ∑ i ∈ range (N + 1),(-1:ℤ)^i * (N.choose i:ℤ) * f i:=by
    rw [sum_range_succ (n:=N + 1),Nat.choose_succ_self,Nat.cast_zero,mul_zero,zero_mul,
      add_zero]
  have hB:=sum_range_succ' (fun i => (-1:ℤ)^i * (N.choose i:ℤ) * f i) (N + 1)
  have hC:=sum_range_succ' (fun i => (-1:ℤ)^i * ((N + 1).choose i:ℤ) * f i) (N + 1)
  simp only [Nat.choose_succ_succ',Nat.cast_add,Nat.choose_zero_right,pow_zero,
    Nat.cast_one,one_mul] at hB hC
  rw [hC]
  have hD:∑ i ∈ range (N + 1),(-1:ℤ)^i * (N.choose i:ℤ) * (f i - f (i + 1)) =
      ∑ i ∈ range (N + 1), (-1 : ℤ) ^ i * (N.choose i : ℤ) * f i +
        ∑ i ∈ range (N + 1),(-1:ℤ)^(i + 1) * (N.choose i:ℤ) * f (i + 1):=by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [hD,← hA,hB]
  have hE:∀ i ∈ range (N + 1),
      (-1:ℤ)^(i + 1) * ((N.choose i:ℤ) + (N.choose (i + 1):ℤ)) * f (i + 1) =
        (-1 : ℤ) ^ (i + 1) * (N.choose (i + 1) : ℤ) * f (i + 1) +
          (-1:ℤ)^(i + 1) * (N.choose i:ℤ) * f (i + 1):=by
    intro i _
    ring
  rw [sum_congr rfl hE,sum_add_distrib]
  ring
theorem fd (M n N : ℕ) :
    ∑ i ∈ range (N + 1),(-1:ℤ)^i * (N.choose i:ℤ) * ((M + (N - i)).choose (n + N):ℤ) =
      (M.choose n:ℤ):=by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [alt_pascal N (fun i => ((M + (N + 1 - i)).choose (n + (N + 1)):ℤ)),← ih]
    apply sum_congr rfl
    intro i hi
    have hi':i ≤ N:=Nat.lt_succ_iff.mp (mem_range.mp hi)
    have e1:M + (N + 1 - i) = (M + (N - i)) + 1:=by omega
    have e2:M + (N + 1 - (i + 1)) = M + (N - i):=by omega
    have e3:n + (N + 1) = (n + N) + 1:=by omega
    rw [e1,e2,e3,Nat.choose_succ_succ',Nat.cast_add]
    ring
theorem choose_swap (n i a : ℕ) :
    n.choose i * (n - i).choose a = n.choose a * (n - a).choose i:=by
  by_cases h:i + a ≤ n
  · have h1 := Nat.choose_mul (n := n) (k := i + a) (s := i) (by omega)
    have h2:=Nat.choose_mul (n:=n) (k:=i + a) (s:=a) (by omega)
    rw [show i + a - i = a by omega] at h1
    rw [show i + a - a = i by omega] at h2
    rw [← h1,← h2,Nat.choose_symm_add]
  · rw [not_le] at h
    have hl:n.choose i * (n - i).choose a = 0:=by
      rcases le_or_gt i n with hi | hi
      · rw [Nat.choose_eq_zero_of_lt (show n - i < a by omega),mul_zero]
      · rw [Nat.choose_eq_zero_of_lt hi,zero_mul]
    have hr:n.choose a * (n - a).choose i = 0:=by
      rcases le_or_gt a n with ha | ha
      · rw [Nat.choose_eq_zero_of_lt (show n - a < i by omega),mul_zero]
      · rw [Nat.choose_eq_zero_of_lt ha,zero_mul]
    rw [hl,hr]
theorem alt_eq_mid (n : ℕ) :
    ∑ i ∈ range (n + 1), (-1 : ℤ) ^ i * ((n + 1 - 1).choose i : ℤ) *
        ((2 * (n + 1) - i - 1).choose (n + 1 - i):ℤ)^2 =
      ∑ a ∈ range (n + 1), (n.choose a : ℤ) * ((n + 1).choose (a + 1) : ℤ) *
        ((n + a + 1).choose a:ℤ):=by
  have hsq : ∀ i ∈ range (n + 1), (-1 : ℤ) ^ i * ((n + 1 - 1).choose i : ℤ) *
      ((2 * (n + 1) - i - 1).choose (n + 1 - i):ℤ)^2 =
      ∑ a ∈ range (n + 1), (n.choose a : ℤ) * ((n + 1).choose (a + 1) : ℤ) *
        ((-1:ℤ)^i * ((n - a).choose i:ℤ) * ((2 * n + 1 - i).choose n:ℤ)):=by
    intro i hi
    have hi':i ≤ n:=Nat.lt_succ_iff.mp (mem_range.mp hi)
    have e1:(2 * (n + 1) - i - 1).choose (n + 1 - i) = (2 * n + 1 - i).choose n:=by
      rw [show 2 * (n + 1) - i - 1 = 2 * n + 1 - i by omega]
      exact Nat.choose_symm_of_eq_add (by omega)
    have e2:((2 * n + 1 - i).choose n:ℤ) =
        ∑ a ∈ range (n + 1),((n - i).choose a:ℤ) * ((n + 1).choose (n - a):ℤ):=by
      rw [show 2 * n + 1 - i = (n - i) + (n + 1) by omega,Nat.add_choose_eq,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun x y => (n - i).choose x * (n + 1).choose y)]
      push_cast
      rfl
    have hX:(-1:ℤ)^i * ((n.choose i:ℕ):ℤ) * (((2 * n + 1 - i).choose n:ℕ):ℤ)^2 =
        ∑ a ∈ range (n + 1), (-1 : ℤ) ^ i * (n.choose i : ℤ) * ((2 * n + 1 - i).choose n : ℤ) *
          (((n - i).choose a:ℤ) * ((n + 1).choose (n - a):ℤ)):=by
      rw [← mul_sum,← e2]; ring
    rw [Nat.add_sub_cancel,e1,hX]
    apply sum_congr rfl
    intro a ha
    have ha':a ≤ n:=Nat.lt_succ_iff.mp (mem_range.mp ha)
    have hs:(n + 1).choose (n - a) = (n + 1).choose (a + 1) :=
      Nat.choose_symm_of_eq_add (by omega)
    have hw:((n.choose i:ℕ):ℤ) * ((n - i).choose a:ℤ) =
        (n.choose a:ℤ) * ((n - a).choose i:ℤ):=by
      exact_mod_cast choose_swap n i a
    rw [hs]
    linear_combination ((-1 : ℤ) ^ i * ((2 * n + 1 - i).choose n : ℤ) *
      ((n + 1).choose (a + 1):ℤ)) * hw
  rw [sum_congr rfl hsq,sum_comm]
  apply sum_congr rfl
  intro a ha
  have ha':a ≤ n:=Nat.lt_succ_iff.mp (mem_range.mp ha)
  rw [← mul_sum]
  congr 1
  have hsub:range (n - a + 1) ⊆ range (n + 1):=by
    intro x hx
    simp only [mem_range] at hx ⊢
    omega
  rw [← sum_subset hsub (fun i _ hi => by
    have:n - a < i:=by simpa using hi
    rw [Nat.choose_eq_zero_of_lt this]; simp)]
  rw [← fd (n + a + 1) a (n - a)]
  apply sum_congr rfl
  intro i hi
  have hi':i ≤ n - a:=Nat.lt_succ_iff.mp (mem_range.mp hi)
  rw [show n + a + 1 + (n - a - i) = 2 * n + 1 - i by omega,show a + (n - a) = n by omega]
theorem key (n b : ℕ) :
    (n.choose (b + 1):ℤ) * ((n + b + 1).choose b:ℤ) =
      (n.choose b:ℤ) * (((n + b + 1).choose (b + 1):ℤ) - ((n + b + 1).choose b:ℤ)):=by
  have hb:(b:ℤ) + 1 ≠ 0:=by positivity
  apply mul_right_cancel₀ hb
  rcases le_or_gt b n with h | h
  · have h1:(n.choose (b + 1):ℤ) * ((b:ℤ) + 1) = (n.choose b:ℤ) * ((n:ℤ) - b):=by
      have:=Nat.choose_succ_right_eq n b
      have hc:((n - b:ℕ):ℤ) = (n:ℤ) - b:=by push_cast [Nat.cast_sub h]; ring
      rw [← hc]
      exact_mod_cast this
    have h2:((n + b + 1).choose (b + 1):ℤ) * ((b:ℤ) + 1) =
        ((n + b + 1).choose b:ℤ) * ((n:ℤ) + 1):=by
      have:=Nat.choose_succ_right_eq (n + b + 1) b
      rw [show n + b + 1 - b = n + 1 by omega] at this
      exact_mod_cast this
    linear_combination ((n + b + 1).choose b:ℤ) * h1 - (n.choose b:ℤ) * h2
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (show n < b + 1 by omega)]
    simp
theorem tele (n m : ℕ) :
    ∑ a ∈ range (m + 1), ((n.choose a : ℤ) * ((n + 1).choose (a + 1) : ℤ) *
        ((n + a + 1).choose a:ℤ) -
      ((n + 1).choose a:ℤ) * (n.choose a:ℤ) * ((n + a).choose a:ℤ)) =
      (n.choose (m + 1):ℤ) * (n.choose m:ℤ) * ((n + m + 1).choose m:ℤ):=by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,ih]
    have hk:=key n m
    have p1:((n + 1).choose (m + 1 + 1):ℤ) = (n.choose (m + 1):ℤ) + (n.choose (m + 2):ℤ):=by
      rw [Nat.choose_succ_succ',Nat.cast_add]
    have p2:((n + 1).choose (m + 1):ℤ) = (n.choose m:ℤ) + (n.choose (m + 1):ℤ):=by
      rw [Nat.choose_succ_succ',Nat.cast_add]
    have p3:((n + m + 1 + 1).choose (m + 1):ℤ) =
        ((n + m + 1).choose m:ℤ) + ((n + m + 1).choose (m + 1):ℤ):=by
      rw [Nat.choose_succ_succ',Nat.cast_add]
    have e4:n + (m + 1) + 1 = n + m + 1 + 1:=by ring
    have e5:n + (m + 1) = n + m + 1:=by ring
    rw [e4,e5,p1,p2,p3]
    linear_combination (n.choose (m + 1):ℤ) * hk
theorem alt_eq_succ (n : ℕ) :
    ∑ i ∈ range (n + 1), (-1 : ℤ) ^ i * ((n + 1 - 1).choose i : ℤ) *
        ((2 * (n + 1) - i - 1).choose (n + 1 - i):ℤ)^2 =
      ((∑ j ∈ range (n + 1 + 1), (n + 1).choose j * (n + 1 - 1).choose j *
        (n + 1 + j - 1).choose j:ℕ):ℤ):=by
  rw [alt_eq_mid]
  have ht:=tele n n
  rw [Nat.choose_succ_self,Nat.cast_zero,zero_mul,zero_mul,sum_sub_distrib,sub_eq_zero] at ht
  rw [ht,Nat.add_sub_cancel]
  push_cast
  conv_rhs => rw [sum_range_succ]
  simp only [Nat.choose_succ_self,Nat.cast_zero,mul_zero,zero_mul,add_zero]
  apply sum_congr rfl
  intro j _
  rw [show n + 1 + j - 1 = n + j by omega]
theorem alt_eq_A208675 (k : ℕ) (hk : 0 < k) :
    ∑ i ∈ range k,(-1:ℤ)^i * ((k - 1).choose i:ℤ) * ((2 * k - i - 1).choose (k - i):ℤ)^2 =
      ((∑ j ∈ range (k + 1),k.choose j * (k - 1).choose j * (k + j - 1).choose j:ℕ):ℤ):=by
  obtain ⟨n,rfl⟩:∃ n,k = n + 1:=⟨k - 1,by omega⟩
  exact alt_eq_succ n
end SisterSteps.AltA208675
namespace OMA.SisterH3d
open PowerSeries Finset OMA.SisterSeed OMA.SisterRank1 OMA.SisterKappa
section Rep
variable (p:ℕ) (hp:p.Prime)
include hp
theorem rep_div (z : ℤ) (n : ℕ) (hn : ¬ p ∣ n) (x : ℚ) (hx : x = (z : ℚ) / (n : ℚ)) (y : ZMod (p ^ 2))
    (hy:y = (z:ZMod (p^2)) * ((n:ℕ):ZMod (p^2))⁻¹):∃ u:ℤ,∃ v:ℕ,¬ p ∣ v ∧ x = (u:ℚ) / (v:ℚ) ∧ (u:ZMod (p^2)) = (v:ZMod (p^2)) * y :=
  ⟨z,n,hn,hx,by rw [hy]; linear_combination (-(z:ZMod (p^2))) * unit_nat p 2 n hp hn⟩
theorem rep_nat (n:ℕ):∃ u:ℤ,∃ v:ℕ,¬ p ∣ v ∧ (n:ℚ) = (u:ℚ) / (v:ℚ) ∧ (u:ZMod (p^2)) = (v:ZMod (p^2)) * (n:ZMod (p^2)) :=
  ⟨n,1,fun h => by have:=Nat.le_of_dvd one_pos h; have:=hp.two_le; omega,by simp,by simp⟩
theorem rep_zero:∃ u:ℤ,∃ v:ℕ,¬ p ∣ v ∧ (0:ℚ) = (u:ℚ) / (v:ℚ) ∧ (u:ZMod (p^2)) = (v:ZMod (p^2)) * (0:ZMod (p^2)) :=
  ⟨0,1,fun h => by have:=Nat.le_of_dvd one_pos h; have:=hp.two_le; omega,by simp,by simp⟩
theorem rep_mul {x x' : ℚ} {y y' : ZMod (p ^ 2)} (h : ∃ u : ℤ, ∃ v : ℕ, ¬ p ∣ v ∧ x = (u : ℚ) / (v : ℚ) ∧ (u : ZMod (p ^ 2)) = (v : ZMod (p ^ 2)) * y) (h' : ∃ u : ℤ, ∃ v : ℕ, ¬ p ∣ v ∧ x' = (u : ℚ) / (v : ℚ) ∧ (u : ZMod (p ^ 2)) = (v : ZMod (p ^ 2)) * y') :
    ∃ u:ℤ,∃ v:ℕ,¬ p ∣ v ∧ x * x' = (u:ℚ) / (v:ℚ) ∧ (u:ZMod (p^2)) = (v:ZMod (p^2)) * (y * y'):=by
  obtain ⟨u,v,hv,rfl,hu⟩:=h
  obtain ⟨u',v',hv',rfl,hu'⟩:=h'
  refine ⟨u * u',v * v',fun hd => (hp.dvd_mul.mp hd).elim hv hv',?_,?_⟩
  · push_cast; rw [div_mul_div_comm]
  · push_cast; rw [hu,hu']; ring
theorem rep_add {x x' : ℚ} {y y' : ZMod (p ^ 2)} (h : ∃ u : ℤ, ∃ v : ℕ, ¬ p ∣ v ∧ x = (u : ℚ) / (v : ℚ) ∧ (u : ZMod (p ^ 2)) = (v : ZMod (p ^ 2)) * y) (h' : ∃ u : ℤ, ∃ v : ℕ, ¬ p ∣ v ∧ x' = (u : ℚ) / (v : ℚ) ∧ (u : ZMod (p ^ 2)) = (v : ZMod (p ^ 2)) * y') :
    ∃ u:ℤ,∃ v:ℕ,¬ p ∣ v ∧ (x + x') = (u:ℚ) / (v:ℚ) ∧ (u:ZMod (p^2)) = (v:ZMod (p^2)) * (y + y'):=by
  obtain ⟨u,v,hv,rfl,hu⟩:=h
  obtain ⟨u',v',hv',rfl,hu'⟩:=h'
  refine ⟨u * v' + u' * v,v * v',fun hd => (hp.dvd_mul.mp hd).elim hv hv',?_,?_⟩
  · have h1 : (v : ℚ) ≠ 0 := by exact_mod_cast (fun h0 : v = 0 => hv (by rw [h0]; exact dvd_zero p))
    have h2:(v':ℚ) ≠ 0:=by exact_mod_cast (fun h0:v' = 0 => hv' (by rw [h0]; exact dvd_zero p))
    push_cast; field_simp
  · push_cast; rw [hu,hu']; ring
theorem rep_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ) (g : ι → ZMod (p ^ 2))
    (h:∀ i ∈ s,∃ u:ℤ,∃ v:ℕ,¬ p ∣ v ∧ f i = (u:ℚ) / (v:ℚ) ∧ (u:ZMod (p^2)) = (v:ZMod (p^2)) * g i):∃ u:ℤ,∃ v:ℕ,¬ p ∣ v ∧ (∑ i ∈ s,f i) = (u:ℚ) / (v:ℚ) ∧ (u:ZMod (p^2)) = (v:ZMod (p^2)) * (∑ i ∈ s,g i):=by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using rep_zero p hp
  | @insert a s ha ih =>
    rw [sum_insert ha,sum_insert ha]
    exact rep_add p hp (h a (mem_insert_self _ _)) (ih (fun i hi => h i (mem_insert_of_mem hi)))
theorem rep_final {x:ℚ} (h:∃ u:ℤ,∃ v:ℕ,¬ p ∣ v ∧ x = (u:ℚ) / (v:ℚ) ∧ (u:ZMod (p^2)) = (v:ZMod (p^2)) * (0:ZMod (p^2))):x = 0 ∨ (2:ℤ) ≤ padicValRat p x:=by
  have:=Fact.mk hp
  obtain ⟨u,v,hv,rfl,hu⟩:=h
  rw [mul_zero,ZMod.intCast_zmod_eq_zero_iff_dvd] at hu
  obtain ⟨u',rfl⟩:=hu
  apply A727H3B.valGE_of_pdiv (k:=2)
  refine ⟨u',v,fun hd => hv (Int.natCast_dvd_natCast.mp hd),?_⟩
  push_cast; ring
end Rep
section Sg7
theorem sg7_sq {R:Type*} [CommRing R] (a:ℕ):((-1:R)^a)^2 = 1:=by
  rw [← pow_mul,mul_comm,pow_mul,neg_one_sq,one_pow]
theorem sg7_sub {R : Type*} [CommRing R] (N a : ℕ) (h : a ≤ N) :
    (-1:R)^(N - a) = (-1)^N * (-1)^a:=by
  have h1:(-1:R)^(N - a) * (-1)^a = (-1)^N:=by
    rw [← pow_add,Nat.sub_add_cancel h]
  linear_combination (-1:R)^a * h1 - (-1:R)^(N - a) * sg7_sq (R:=R) a
theorem sg7_pm {R : Type*} [CommRing R] (p m : ℕ) (hp : p % 2 = 1) :
    (-1:R)^(p * m) = (-1)^m:=by
  rw [pow_mul,Odd.neg_one_pow (Nat.odd_iff.mpr hp)]
theorem alt7_zero {R : Type*} [CommRing R] (t : R) (ht : 2 * t = 1) (L : ℕ) (hL : L % 2 = 0)
    (F:ℕ → R) (hF:∀ m < L,F (L - 1 - m) = F m) :
    ∑ m ∈ range L,(-1:R)^m * F m = 0:=by
  rcases Nat.eq_zero_or_pos L with rfl | hL0
  · simp
  have hodd:(-1:R)^(L - 1) = -1:=Odd.neg_one_pow (by rw [Nat.odd_iff]; omega)
  have hS:∑ m ∈ range L,(-1:R)^(L - 1 - m) * F (L - 1 - m) =
      -∑ m ∈ range L,(-1:R)^m * F m:=by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro m hm
    have hm':=mem_range.mp hm
    rw [hF m hm',sg7_sub (R:=R) (L - 1) m (by omega),hodd]
    ring
  have hS':∑ m ∈ range L,(-1:R)^m * F m = -∑ m ∈ range L,(-1:R)^m * F m :=
    (sum_range_reflect (fun m => (-1:R)^m * F m) L).symm.trans hS
  linear_combination t * hS' - (∑ m ∈ range L,(-1:R)^m * F m) * ht
theorem abstractXs {R : Type*} [CommRing R] (P : R) (hP : P ^ 2 = 0) (n : ℕ) (hn : n % 2 = 0)
    (α γ:ℕ → R) (B B' M M':R) :
    ∑ s ∈ range n, (-1 : R) ^ (s + 1) * ((B * (α (s + 1) + P * M * γ (s + 1))) *
        (B' * (α (n - s) + P * M' * γ (n - s)))) =
      B * B' * (∑ s ∈ range n, (-1 : R) ^ (s + 1) * (α (s + 1) * α (n - s)) +
        P * (M - M') * ∑ s ∈ range n,(-1:R)^(s + 1) * (γ (s + 1) * α (n - s))):=by
  have hr:∑ s ∈ range n,(-1:R)^(s + 1) * (α (s + 1) * γ (n - s)) =
      -∑ s ∈ range n,(-1:R)^(s + 1) * (γ (s + 1) * α (n - s)):=by
    rw [← sum_range_reflect (fun s => (-1:R)^(s + 1) * (γ (s + 1) * α (n - s))) n,
      ← sum_neg_distrib]
    apply sum_congr rfl
    intro s hs
    have hs':=mem_range.mp hs
    rw [show n - 1 - s + 1 = n - s by omega,show n - (n - 1 - s) = s + 1 by omega,
      sg7_sub (R:=R) n s (by omega),Even.neg_one_pow (Nat.even_iff.mpr hn)]
    ring
  have e1 : ∀ s ∈ range n, (-1 : R) ^ (s + 1) * ((B * (α (s + 1) + P * M * γ (s + 1))) *
        (B' * (α (n - s) + P * M' * γ (n - s)))) =
      B * B' * ((-1 : R) ^ (s + 1) * (α (s + 1) * α (n - s)) +
        P * M * ((-1:R)^(s + 1) * (γ (s + 1) * α (n - s))) +
        P * M' * ((-1:R)^(s + 1) * (α (s + 1) * γ (n - s)))):=by
    intro s _
    linear_combination ((-1:R)^(s + 1) * B * B' * M * M' * γ (s + 1) * γ (n - s)) * hP
  rw [sum_congr rfl e1,← mul_sum,sum_add_distrib,sum_add_distrib,
    ← mul_sum (range n) (fun s => (-1:R)^(s + 1) * (γ (s + 1) * α (n - s))) (P * M),
    ← mul_sum (range n) (fun s => (-1:R)^(s + 1) * (α (s + 1) * γ (n - s))) (P * M'),hr]
  ring
end Sg7
section Even7
theorem E1p (p j : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (hje : j % 2 = 0) :
    ∑ m ∈ range (p * j), (-1 : ZMod p) ^ m * ((2 * (m : ZMod p) + 1) *
      ((((Classical.choose bb_ex) (m):ℤ):ZMod p) * (((Classical.choose bb_ex) (p * j - 1 - m):ℤ):ZMod p))) = 0:=by
  have:=Fact.mk hp
  have hpo:p % 2 = 1:=hp.eq_two_or_odd.resolve_left (by omega)
  have h2:(2:ZMod p) * 2⁻¹ = 1 :=
    mul_inv_cancel₀ (by exact_mod_cast nz p 2 hp (by norm_num) (by omega))
  have hF:∑ a ∈ range j,(-1:ZMod p)^a * ((((Classical.choose bb_ex) (a):ℤ):ZMod p) * (((Classical.choose bb_ex) (j - 1 - a):ℤ):ZMod p)) = 0:=by
    have hF':∀ m < j,(((Classical.choose bb_ex) (j - 1 - m):ℤ):ZMod p) * (((Classical.choose bb_ex) (j - 1 - (j - 1 - m)):ℤ):ZMod p) =
        (((Classical.choose bb_ex) (m):ℤ):ZMod p) * (((Classical.choose bb_ex) (j - 1 - m):ℤ):ZMod p):=by
      intro m hm
      rw [show j - 1 - (j - 1 - m) = m by omega,mul_comm]
    exact alt7_zero 2⁻¹ h2 j hje _ hF'
  have hterm:∀ a ∈ range j,∀ s ∈ range p,
      (-1 : ZMod p) ^ (p * a + s) * ((2 * ((p * a + s : ℕ) : ZMod p) + 1) *
        ((((Classical.choose bb_ex) (p * a + s):ℤ):ZMod p) * (((Classical.choose bb_ex) (p * j - 1 - (p * a + s)):ℤ):ZMod p))) =
      ((-1 : ZMod p) ^ a * ((((Classical.choose bb_ex) (a) : ℤ) : ZMod p) * (((Classical.choose bb_ex) (j - 1 - a) : ℤ) : ZMod p))) *
        ((-1:ZMod p)^s * ((2 * (s:ZMod p) + 1) * ((((Classical.choose bb_ex) (s):ℤ):ZMod p) * (((Classical.choose bb_ex) (p - 1 - s):ℤ):ZMod p)))):=by
    intro a ha s hs
    have ha':=mem_range.mp ha
    have hs':=mem_range.mp hs
    rw [show p * j - 1 - (p * a + s) = p * (j - 1 - a) + (p - 1 - s) by
          have:p * j = p * (j - 1 - a) + p * a + p:=by
            rw [← mul_add,← Nat.mul_succ]; congr 1; omega
          omega,
      lucas_b p a hp s hs',lucas_b p (j - 1 - a) hp (p - 1 - s) (by omega),pow_add,
      sg7_pm (R:=ZMod p) p a hpo]
    have hc:((p * a + s:ℕ):ZMod p) = (s:ZMod p):=by
      rw [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,zero_add]
    rw [hc]
    ring
  rw [sum_mul_blocks _ p j,sum_congr rfl (fun a ha => sum_congr rfl (hterm a ha))]
  simp only [← mul_sum,← sum_mul,hF,zero_mul]
theorem Xs_zero (p j : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (hj : 0 < j) (hje : j % 2 = 0) :
    ∑ a ∈ (range (p * (p * j) + 1)).filter (fun a => ¬ p ∣ a),
      (-1 : ZMod (p ^ 2)) ^ a * ((((Classical.choose cc_ex) a : ℤ) : ZMod (p ^ 2)) * ((a : ℕ) : ZMod (p ^ 2))⁻¹ *
        ((((Classical.choose cc_ex) (p * (p * j) - a):ℤ):ZMod (p^2)) * ((p * (p * j) - a:ℕ):ZMod (p^2))⁻¹)) = 0:=by
  have:=Fact.mk hp
  have hex:∀ s,∃ w:ℤ,1 ≤ s → s < p → (Classical.choose cc_ex) (p + s) - 3 * (Classical.choose cc_ex) s = p * w:=by
    intro s
    by_cases h:1 ≤ s ∧ s < p
    · obtain ⟨w,hw⟩:=w_dvd p s hp h7 h.1 h.2; exact ⟨w,fun _ _ => hw⟩
    · exact ⟨0,fun h1 h2 => absurd ⟨h1,h2⟩ h⟩
  choose w hw using hex
  have hp2:(p:ZMod (p^2))^2 = 0:=by rw [← Nat.cast_pow]; exact ZMod.natCast_self _
  have hpo:p % 2 = 1:=hp.eq_two_or_odd.resolve_left (by omega)
  have hn:(p - 1) % 2 = 0:=by omega
  have ht:(2:ZMod (p^2)) * 2⁻¹ = 1:=by
    have:=unit_nat p 2 2 hp (fun h => by have:=Nat.le_of_dvd (by norm_num) h; omega)
    exact_mod_cast this
  obtain ⟨α,hα⟩:∃ α:ℕ → ZMod (p^2),∀ t,α t = (((Classical.choose cc_ex) (t):ℤ):ZMod (p^2)) * ((t:ℕ):ZMod (p^2))⁻¹ :=
    ⟨_,fun _ => rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : ℕ → ZMod (p ^ 2), ∀ t, γ t = (w t : ZMod (p ^ 2)) * (3 : ZMod (p ^ 2))⁻¹ *
      ((t:ℕ):ZMod (p^2))⁻¹ - (((Classical.choose cc_ex) (t):ℤ):ZMod (p^2)) * (((t:ℕ):ZMod (p^2))⁻¹)^2:=⟨_,fun _ => rfl⟩
  have hRK:∀ m t,1 ≤ t → t < p → (((Classical.choose cc_ex) (p * m + t):ℤ):ZMod (p^2)) * ((p * m + t:ℕ):ZMod (p^2))⁻¹ =
      (((Classical.choose bb_ex) (m):ℤ):ZMod (p^2)) * (α t + (p:ZMod (p^2)) * (m:ZMod (p^2)) * γ t):=by
    intro m t h1 h2
    rw [hα,hγ]
    exact RK p m t hp h7 h1 h2 (w t) (hw t h1 h2)
  obtain ⟨Sg,hSg⟩:∃ S:ZMod (p^2),S = ∑ s ∈ range (p - 1),
      (-1:ZMod (p^2))^(s + 1) * (γ (s + 1) * α (p - 1 - s)):=⟨_,rfl⟩
  have hSa:∑ s ∈ range (p - 1),(-1:ZMod (p^2))^(s + 1) * (α (s + 1) * α (p - 1 - s)) = 0:=by
    have hF:∀ m < p - 1,α (p - 1 - 1 - m + 1) * α (p - 1 - (p - 1 - 1 - m)) =
        α (m + 1) * α (p - 1 - m):=by
      intro m hm
      rw [show p - 1 - 1 - m + 1 = p - 1 - m by omega,show p - 1 - (p - 1 - 1 - m) = m + 1 by omega,
        mul_comm]
    have hz:∑ s ∈ range (p - 1),(-1:ZMod (p^2))^s * (α (s + 1) * α (p - 1 - s)) = 0 :=
      alt7_zero 2⁻¹ ht (p - 1) hn _ hF
    have e:∑ s ∈ range (p - 1),(-1:ZMod (p^2))^(s + 1) * (α (s + 1) * α (p - 1 - s)) =
        -∑ s ∈ range (p - 1),(-1:ZMod (p^2))^s * (α (s + 1) * α (p - 1 - s)):=by
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro s _
      ring
    rw [e,hz,neg_zero]
  have hm_eq : ∀ m ∈ range (p * j), ∑ s ∈ range (p - 1), (-1 : ZMod (p ^ 2)) ^ (p * m + (s + 1)) *
      ((((Classical.choose cc_ex) (p * m + (s + 1)) : ℤ) : ZMod (p ^ 2)) * ((p * m + (s + 1) : ℕ) : ZMod (p ^ 2))⁻¹ *
        ((((Classical.choose cc_ex) (p * (p * j) - (p * m + (s + 1))):ℤ):ZMod (p^2)) * ((p * (p * j) - (p * m + (s + 1)):ℕ):ZMod (p^2))⁻¹)) =
      (p : ZMod (p ^ 2)) * ((-1 : ZMod (p ^ 2)) ^ m * ((2 * (m : ZMod (p ^ 2)) + 1) *
        ((((Classical.choose bb_ex) (m):ℤ):ZMod (p^2)) * (((Classical.choose bb_ex) (p * j - 1 - m):ℤ):ZMod (p^2))))) * Sg:=by
    intro m hm
    have hm':=mem_range.mp hm
    have key : ∀ s ∈ range (p - 1), (-1 : ZMod (p ^ 2)) ^ (p * m + (s + 1)) *
        ((((Classical.choose cc_ex) (p * m + (s + 1)) : ℤ) : ZMod (p ^ 2)) * ((p * m + (s + 1) : ℕ) : ZMod (p ^ 2))⁻¹ *
          ((((Classical.choose cc_ex) (p * (p * j) - (p * m + (s + 1))):ℤ):ZMod (p^2)) * ((p * (p * j) - (p * m + (s + 1)):ℕ):ZMod (p^2))⁻¹)) =
        (-1 : ZMod (p ^ 2)) ^ m * ((-1 : ZMod (p ^ 2)) ^ (s + 1) *
          (((((Classical.choose bb_ex) (m):ℤ):ZMod (p^2)) * (α (s + 1) + (p:ZMod (p^2)) * (m:ZMod (p^2)) * γ (s + 1))) *
          ((((Classical.choose bb_ex) (p * j - 1 - m) : ℤ) : ZMod (p ^ 2)) * (α (p - 1 - s) + (p : ZMod (p ^ 2)) * ((p * j - 1 - m : ℕ) : ZMod (p ^ 2)) *
            γ (p - 1 - s))))):=by
      intro s hs
      have hs':=mem_range.mp hs
      rw [show p * (p * j) - (p * m + (s + 1)) = p * (p * j - 1 - m) + (p - 1 - s) by
            have:p * (p * j) = p * (p * j - 1 - m) + p * m + p:=by
              rw [← mul_add,← Nat.mul_succ]; congr 1; omega
            omega,
        hRK m (s + 1) (by omega) (by omega),hRK (p * j - 1 - m) (p - 1 - s) (by omega) (by omega),
        pow_add,sg7_pm (R:=ZMod (p^2)) p m hpo]
      ring
    rw [sum_congr rfl key,← mul_sum,abstractXs (p:ZMod (p^2)) hp2 (p - 1) hn α γ,hSa,← hSg]
    have hc:((p * j - 1 - m:ℕ):ZMod (p^2)) =
        (p:ZMod (p^2)) * (j:ZMod (p^2)) - (m:ZMod (p^2)) - 1:=by
      rw [Nat.cast_sub (show m ≤ p * j - 1 by omega),Nat.cast_sub (show 1 ≤ p * j by omega)]
      push_cast
      ring
    rw [hc]
    linear_combination (-((-1 : ZMod (p ^ 2)) ^ m * (((Classical.choose bb_ex) (m) : ℤ) : ZMod (p ^ 2)) * (((Classical.choose bb_ex) (p * j - 1 - m) : ℤ) : ZMod (p ^ 2)) * Sg *
      (j:ZMod (p^2)))) * hp2
  rw [filt_blocks p (p * j) hp.pos,sum_congr rfl hm_eq,← sum_mul,← mul_sum]
  have hd:p ∣ p^2:=dvd_pow_self p two_ne_zero
  have hE : (p : ZMod (p ^ 2)) ^ (2 - 1) * ∑ m ∈ range (p * j), (-1 : ZMod (p ^ 2)) ^ m *
      ((2 * (m:ZMod (p^2)) + 1) * ((((Classical.choose bb_ex) (m):ℤ):ZMod (p^2)) * (((Classical.choose bb_ex) (p * j - 1 - m):ℤ):ZMod (p^2)))) = 0:=by
    apply kill1 p 2 hp (by norm_num) hd
    simp only [map_sum,map_mul,map_pow,map_neg,map_one,map_add,map_ofNat,map_natCast,
      map_intCast]
    exact E1p p j hp h7 hje
  rw [show (2:ℕ) - 1 = 1 from rfl,pow_one] at hE
  rw [hE,zero_mul]
theorem Y_key (p j : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (ν : ZMod (p ^ 4))
    (hν:(Classical.choose hinvsq_ex) (p^4) p = (p:ZMod (p^4)) * ν) (κ:ℕ → ℤ)
    (hκ:∀ k,¬ p ∣ k → (Classical.choose cc_ex) (p * k) - (Classical.choose cc_ex) k = (p:ℤ)^3 * κ k) :
    ∀ m ∈ range j,∀ s ∈ range (p - 1),
      2 * ((((Classical.choose cc_ex) (p * j - (p * m + (s + 1))) : ℤ) : ZMod p) * ((p * j - (p * m + (s + 1)) : ℕ) : ZMod p)⁻¹) *
        ((κ (p * m + (s + 1)):ZMod p) * ((p * m + (s + 1):ℕ):ZMod p)⁻¹) =
      -(ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero 3)) (ZMod p) ν) * ((((Classical.choose bb_ex) m : ℤ) : ZMod p) * (((Classical.choose bb_ex) (j - 1 - m) : ℤ) : ZMod p)) *
        ((((Classical.choose cc_ex) (p - 1 - s):ℤ):ZMod p) * ((s + 1:ℕ):ZMod p) * (((Classical.choose bb_ex) s:ℤ):ZMod p)):=by
  have:=Fact.mk hp
  set νp:=(ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero 3)) (ZMod p) ν)
  intro m hm s hs
  have hm':=mem_range.mp hm
  have hs':=mem_range.mp hs
  have hnd:¬ p ∣ p * m + (s + 1):=fun hd =>
    Nat.not_dvd_of_pos_of_lt (by omega) (by omega) ((Nat.dvd_add_right (dvd_mul_right p m)).mp hd)
  have hk2:=kap2 p hp h7 ν hν (p * m + s) (κ (p * m + (s + 1))) (hκ _ hnd)
  rw [lucas_b p m hp s (by omega)] at hk2
  rw [show p * j - (p * m + (s + 1)) = p * (j - 1 - m) + (p - 1 - s) by
      rcases Nat.eq_zero_or_pos j with h | h
      · omega
      · have:p * j = p * (j - 1 - m) + p * m + p:=by
          rw [← mul_add,← Nat.mul_succ]; congr 1; omega
        omega,
    c_lucas p (j - 1 - m) (p - 1 - s) hp h7 (by omega) (by omega)]
  have hx:((s + 1:ℕ):ZMod p) ≠ 0:=nz p (s + 1) hp (by omega) (by omega)
  have e1:((p * (j - 1 - m) + (p - 1 - s):ℕ):ZMod p) = -((s + 1:ℕ):ZMod p):=by
    rw [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,zero_add,
      Nat.cast_sub (by omega),Nat.cast_sub (by omega),ZMod.natCast_self]; push_cast; ring
  have e2:((p * m + (s + 1):ℕ):ZMod p) = ((s + 1:ℕ):ZMod p):=by
    rw [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,zero_add]
  have e3:((p * m + s + 1:ℕ):ZMod p) = ((s + 1:ℕ):ZMod p):=by
    rw [← e2]; ring_nf
  rw [e3] at hk2
  rw [e1,e2,inv_neg]
  have h2:(2:ZMod p) ≠ 0:=by exact_mod_cast nz p 2 hp (by norm_num) (by omega)
  have hκ':(κ (p * m + (s + 1)):ZMod p) =
      νp * ((s + 1:ℕ):ZMod p)^3 * ((((Classical.choose bb_ex) m:ℤ):ZMod p) * (((Classical.choose bb_ex) s:ℤ):ZMod p)) / 2:=by
    rw [← hk2]; field_simp
  rw [hκ']
  field_simp
theorem Ys_p (p j : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (hje : j % 2 = 0) (ν : ZMod (p ^ 4))
    (hν:(Classical.choose hinvsq_ex) (p^4) p = (p:ZMod (p^4)) * ν) (κ:ℕ → ℤ)
    (hκ:∀ k,¬ p ∣ k → (Classical.choose cc_ex) (p * k) - (Classical.choose cc_ex) k = (p:ℤ)^3 * κ k) :
    ∑ k ∈ (range (p * j + 1)).filter (fun k => ¬ p ∣ k), (-1 : ZMod p) ^ k *
      (2 * ((((Classical.choose cc_ex) (p * j - k):ℤ):ZMod p) * ((p * j - k:ℕ):ZMod p)⁻¹) * ((κ k:ZMod p) * ((k:ℕ):ZMod p)⁻¹)) = 0:=by
  have:=Fact.mk hp
  have hpo:p % 2 = 1:=hp.eq_two_or_odd.resolve_left (by omega)
  have h2:(2:ZMod p) * 2⁻¹ = 1 :=
    mul_inv_cancel₀ (by exact_mod_cast nz p 2 hp (by norm_num) (by omega))
  have hF:∑ m ∈ range j,(-1:ZMod p)^m * ((((Classical.choose bb_ex) (m):ℤ):ZMod p) * (((Classical.choose bb_ex) (j - 1 - m):ℤ):ZMod p)) = 0:=by
    have hF':∀ m < j,(((Classical.choose bb_ex) (j - 1 - m):ℤ):ZMod p) * (((Classical.choose bb_ex) (j - 1 - (j - 1 - m)):ℤ):ZMod p) =
        (((Classical.choose bb_ex) (m):ℤ):ZMod p) * (((Classical.choose bb_ex) (j - 1 - m):ℤ):ZMod p):=by
      intro m hm
      rw [show j - 1 - (j - 1 - m) = m by omega,mul_comm]
    exact alt7_zero 2⁻¹ h2 j hje _ hF'
  rw [filt_blocks p j hp.pos]
  have hterm : ∀ m ∈ range j, ∀ s ∈ range (p - 1), (-1 : ZMod p) ^ (p * m + (s + 1)) *
      (2 * ((((Classical.choose cc_ex) (p * j - (p * m + (s + 1))) : ℤ) : ZMod p) * ((p * j - (p * m + (s + 1)) : ℕ) : ZMod p)⁻¹) *
        ((κ (p * m + (s + 1)):ZMod p) * ((p * m + (s + 1):ℕ):ZMod p)⁻¹)) =
      ((-1 : ZMod p) ^ m * ((((Classical.choose bb_ex) (m) : ℤ) : ZMod p) * (((Classical.choose bb_ex) (j - 1 - m) : ℤ) : ZMod p))) *
        (-(ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero 3)) (ZMod p) ν) * ((-1:ZMod p)^(s + 1) * ((((Classical.choose cc_ex) (p - 1 - s):ℤ):ZMod p) * ((s + 1:ℕ):ZMod p) * (((Classical.choose bb_ex) (s):ℤ):ZMod p)))):=by
    intro m hm s hs
    rw [pow_add,sg7_pm (R:=ZMod p) p m hpo,Y_key p j hp h7 ν hν κ hκ m hm s hs]
    ring
  rw [sum_congr rfl (fun m hm => sum_congr rfl (hterm m hm))]
  simp only [← mul_sum,← sum_mul,hF,zero_mul]
theorem PYs_zero (p j : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (hje : j % 2 = 0) (κ : ℕ → ℤ)
    (hκ:∀ k,¬ p ∣ k → (Classical.choose cc_ex) (p * k) - (Classical.choose cc_ex) k = (p:ℤ)^3 * κ k) :
    (p:ZMod (p^2)) * ∑ k ∈ (range (p * j + 1)).filter (fun k => ¬ p ∣ k),
      (-1 : ZMod (p ^ 2)) ^ k * (2 * ((((Classical.choose cc_ex) (p * j - k) : ℤ) : ZMod (p ^ 2)) * ((p * j - k : ℕ) : ZMod (p ^ 2))⁻¹) *
        ((κ k:ZMod (p^2)) * ((k:ℕ):ZMod (p^2))⁻¹)) = 0:=by
  obtain ⟨ν,hν⟩:=exists_nu p hp (by omega)
  have hd:p ∣ p^2:=dvd_pow_self p two_ne_zero
  have hx:ZMod.castHom hd (ZMod p) (∑ k ∈ (range (p * j + 1)).filter (fun k => ¬ p ∣ k),
      (-1 : ZMod (p ^ 2)) ^ k * (2 * ((((Classical.choose cc_ex) (p * j - k) : ℤ) : ZMod (p ^ 2)) * ((p * j - k : ℕ) : ZMod (p ^ 2))⁻¹) *
        ((κ k:ZMod (p^2)) * ((k:ℕ):ZMod (p^2))⁻¹))) = 0:=by
    rw [map_sum]
    refine Eq.trans ?_ (Ys_p p j hp h7 hje ν hν κ hκ)
    apply sum_congr rfl
    intro k hk
    have hk':=mem_filter.mp hk
    have hkr:=mem_range.mp hk'.1
    have hk2:¬ p ∣ p * j - k:=fun h => by
      have:=Nat.dvd_sub (dvd_mul_right p j) h
      rw [Nat.sub_sub_self (by omega)] at this
      exact hk'.2 this
    simp only [map_mul,map_pow,map_neg,map_one,map_ofNat,map_intCast]
    rw [cinv _ _ _ hd (coprime_of_not_dvd hp hk2 2),cinv _ _ _ hd (coprime_of_not_dvd hp hk'.2 2)]
  have hk:=kill1 p 2 hp (by norm_num) hd _ hx
  rw [show (2:ℕ) - 1 = 1 from rfl,pow_one] at hk
  exact hk
theorem hL727 (p j : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (hj : 0 < j) (g : ℕ → ℤ)
    (hg:∀ i,g i = (1 - (-1:ℤ)^i) * (Classical.choose cc_ex) i)
    (hcore : (10 : ZMod (p ^ 2)) * ∑ s ∈ Ico 1 p, (((Classical.choose cc_ex) (p - s) : ℤ) : ZMod (p ^ 2)) *
        (((6 * (Classical.choose cc_ex) s - (Classical.choose cc_ex) (p + s) : ℤ) : ZMod (p ^ 2)) +
          3 * (p:ZMod (p^2)) * (((Classical.choose cc_ex) s:ℤ):ZMod (p^2)) * ((s:ℕ):ZMod (p^2))⁻¹) *
        ((s * (p - s):ℕ):ZMod (p^2))⁻¹ =
      3 * ∑ k ∈ Ico 1 p,(((k:ℕ):ZMod (p^2))⁻¹)^2)
    (κg:ℕ → ℤ) (hκg:∀ k,¬ p ∣ k → g (p * k) - g k = (p:ℤ)^3 * κg k) :
    ∑ a ∈ (range (p * (p * j) + 1)).filter (fun a => ¬ p ∣ a),
      ((g a : ℤ) : ZMod (p ^ 2)) * ((a : ℕ) : ZMod (p ^ 2))⁻¹ *
        (((g (p * (p * j) - a):ℤ):ZMod (p^2)) * ((p * (p * j) - a:ℕ):ZMod (p^2))⁻¹) + (p:ZMod (p^2)) * ∑ k ∈ (range (p * j + 1)).filter (fun k => ¬ p ∣ k),
      2 * (((g (p * j - k) : ℤ) : ZMod (p ^ 2)) * ((p * j - k : ℕ) : ZMod (p ^ 2))⁻¹) *
        ((κg k:ZMod (p^2)) * ((k:ℕ):ZMod (p^2))⁻¹) = 0:=by
  have:=Fact.mk hp
  have hpo:p % 2 = 1:=hp.eq_two_or_odd.resolve_left (by omega)
  have hexκ : ∀ k, ∃ κ : ℤ, ¬ p ∣ k →
      (Classical.choose cc_ex) (p * k) - (Classical.choose cc_ex) k = (p:ℤ)^3 * κ:=by
    intro k
    by_cases hk:p ∣ k
    · exact ⟨0,fun h => absurd hk h⟩
    · have hk0 : 0 < k := Nat.pos_of_ne_zero (fun h => hk (h ▸ dvd_zero p))
      have hd:=seed_full p hp k 1 hk0 one_pos
      rw [if_pos h7,← cc_def,← cc_def] at hd
      obtain ⟨κ,hκ⟩:=hd
      refine ⟨κ,fun _ => ?_⟩
      rw [mul_comm p k]
      simpa using hκ
  choose κ hκ using hexκ
  have hκgκ:∀ k,¬ p ∣ k → κg k = (1 - (-1:ℤ)^k) * κ k:=by
    intro k hk
    have h1:=hκg k hk
    have h2:=hκ k hk
    rw [hg,hg,sg7_pm (R:=ℤ) p k hpo] at h1
    have hp3:((p:ℤ)^3) ≠ 0:=pow_ne_zero 3 (by exact_mod_cast hp.ne_zero)
    apply mul_left_cancel₀ hp3
    linear_combination -h1 + (1 - (-1:ℤ)^k) * h2
  have hgz:∀ i,((g i:ℤ):ZMod (p^2)) = (1 - (-1:ZMod (p^2))^i) * (((Classical.choose cc_ex) (i):ℤ):ZMod (p^2)):=by
    intro i
    rw [hg i]
    push_cast
    ring
  have hκz:∀ k,¬ p ∣ k → ((κg k:ℤ):ZMod (p^2)) = (1 - (-1:ZMod (p^2))^k) * ((κ k:ℤ):ZMod (p^2)):=by
    intro k hk
    rw [hκgκ k hk]
    push_cast
    ring
  have hNj:(-1:ZMod (p^2))^(p * (p * j)) = (-1)^j:=by
    rw [sg7_pm (R:=ZMod (p^2)) p (p * j) hpo,sg7_pm (R:=ZMod (p^2)) p j hpo]
  have hMj:(-1:ZMod (p^2))^(p * j) = (-1)^j:=sg7_pm (R:=ZMod (p^2)) p j hpo
  have hXg:∑ a ∈ (range (p * (p * j) + 1)).filter (fun a => ¬ p ∣ a),
      ((g a : ℤ) : ZMod (p ^ 2)) * ((a : ℕ) : ZMod (p ^ 2))⁻¹ *
        (((g (p * (p * j) - a):ℤ):ZMod (p^2)) * ((p * (p * j) - a:ℕ):ZMod (p^2))⁻¹) = (1 + (-1:ZMod (p^2))^j) * ((∑ a ∈ (range (p * (p * j) + 1)).filter (fun a => ¬ p ∣ a),
      (((Classical.choose cc_ex) a : ℤ) : ZMod (p ^ 2)) * ((a : ℕ) : ZMod (p ^ 2))⁻¹ *
        ((((Classical.choose cc_ex) (p * (p * j) - a):ℤ):ZMod (p^2)) * ((p * (p * j) - a:ℕ):ZMod (p^2))⁻¹)) - ∑ a ∈ (range (p * (p * j) + 1)).filter (fun a => ¬ p ∣ a),
      (-1 : ZMod (p ^ 2)) ^ a * ((((Classical.choose cc_ex) a : ℤ) : ZMod (p ^ 2)) * ((a : ℕ) : ZMod (p ^ 2))⁻¹ *
        ((((Classical.choose cc_ex) (p * (p * j) - a):ℤ):ZMod (p^2)) * ((p * (p * j) - a:ℕ):ZMod (p^2))⁻¹))):=by
    rw [mul_sub,mul_sum,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro a ha
    have ha':=mem_range.mp (mem_filter.mp ha).1
    rw [hgz,hgz,sg7_sub (R:=ZMod (p^2)) (p * (p * j)) a (by omega),hNj]
    linear_combination ((-1 : ZMod (p ^ 2)) ^ j * ((((Classical.choose cc_ex) a : ℤ) : ZMod (p ^ 2)) * ((a : ℕ) : ZMod (p ^ 2))⁻¹ *
        ((((Classical.choose cc_ex) (p * (p * j) - a):ℤ):ZMod (p^2)) * ((p * (p * j) - a:ℕ):ZMod (p^2))⁻¹))) * sg7_sq (R:=ZMod (p^2)) a
  have hYg:∑ k ∈ (range (p * j + 1)).filter (fun k => ¬ p ∣ k),
      2 * (((g (p * j - k) : ℤ) : ZMod (p ^ 2)) * ((p * j - k : ℕ) : ZMod (p ^ 2))⁻¹) *
        ((κg k:ZMod (p^2)) * ((k:ℕ):ZMod (p^2))⁻¹) = (1 + (-1:ZMod (p^2))^j) * ((∑ k ∈ (range (p * j + 1)).filter (fun k => ¬ p ∣ k),
      2 * ((((Classical.choose cc_ex) (p * j - k) : ℤ) : ZMod (p ^ 2)) * ((p * j - k : ℕ) : ZMod (p ^ 2))⁻¹) *
        ((κ k:ZMod (p^2)) * ((k:ℕ):ZMod (p^2))⁻¹)) - ∑ k ∈ (range (p * j + 1)).filter (fun k => ¬ p ∣ k),
      (-1 : ZMod (p ^ 2)) ^ k * (2 * ((((Classical.choose cc_ex) (p * j - k) : ℤ) : ZMod (p ^ 2)) * ((p * j - k : ℕ) : ZMod (p ^ 2))⁻¹) *
        ((κ k:ZMod (p^2)) * ((k:ℕ):ZMod (p^2))⁻¹))):=by
    rw [mul_sub,mul_sum,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro k hk
    have hk':=mem_filter.mp hk
    have hkr:=mem_range.mp hk'.1
    rw [hgz,hκz k hk'.2,sg7_sub (R:=ZMod (p^2)) (p * j) k (by omega),hMj]
    linear_combination ((-1 : ZMod (p ^ 2)) ^ j * (2 * ((((Classical.choose cc_ex) (p * j - k) : ℤ) : ZMod (p ^ 2)) * ((p * j - k : ℕ) : ZMod (p ^ 2))⁻¹) *
        ((κ k:ZMod (p^2)) * ((k:ℕ):ZMod (p^2))⁻¹))) * sg7_sq (R:=ZMod (p^2)) k
  rw [hXg,hYg]
  have hL:=L2Z p j hp h7 hj κ hκ hcore
  rcases Nat.even_or_odd j with he | ho
  · have hje : j % 2 = 0 := Nat.even_iff.mp he
    have hXs:=Xs_zero p j hp h7 hj hje
    have hYs:=PYs_zero p j hp h7 hje κ hκ
    rw [Even.neg_one_pow he]
    linear_combination 2 * hL - 2 * hXs - 2 * hYs
  · rw [Odd.neg_one_pow ho]
    ring
end Even7
section Q
variable {p:ℕ} [Fact p.Prime]
theorem Tp_ppG (g : ℕ → ℤ) (T : ℕ → PowerSeries ℚ) (hT : ∀ q i, coeff i (T q) = (q : ℚ) * ((g i : ℚ) / (i : ℚ)) -
      if q ∣ i then (g (i / q):ℚ) / ((i / q:ℕ):ℚ) else 0) (hs:∀ m s:ℕ,0 < m → 0 < s →
      (p:ℤ)^(3 * s) ∣ (g (m * p^s):ℤ) - (g (m * p^(s - 1)):ℤ)) (k:ℕ) (hk:p ∣ k) :
    coeff (p * k) (T p) = 0 ∨ (5:ℤ) ≤ padicValRat p (coeff (p * k) (T p)):=by
  have hp:=Fact.out (p:=p.Prime)
  rcases eq_or_ne k 0 with rfl | hk0
  · left; rw [hT]; simp
  rw [hT,if_pos (dvd_mul_right p k),Nat.mul_div_cancel_left k hp.pos]
  have hk':(k:ℚ) ≠ 0:=by exact_mod_cast hk0
  have hp0:(p:ℚ) ≠ 0:=by exact_mod_cast hp.ne_zero
  have e:(p:ℚ) * ((g (p * k):ℚ) / ((p * k:ℕ):ℚ)) - (g k:ℚ) / (k:ℚ) =
      ((g (p * k):ℚ) - (g k:ℚ)) / (k:ℚ):=by
    push_cast; field_simp
  rw [e]
  have:=A727H3B.vdiv_nat (A727H3B.seed1 hs k hk0) k hk0
  have hv:1 ≤ padicValNat p k:=one_le_padicValNat_of_dvd hk0 hk
  exact A727A.valGE_mono (by omega) this
theorem level2G (g : ℕ → ℤ) (hp7 : 7 ≤ p) (T : ℕ → PowerSeries ℚ) (hT : ∀ q i, coeff i (T q) = (q : ℚ) * ((g i : ℚ) / (i : ℚ)) -
      if q ∣ i then (g (i / q):ℚ) / ((i / q:ℕ):ℚ) else 0)
    (D : PowerSeries ℚ) (hD : ∀ i, coeff i D = if p ∣ i then (g i : ℚ) / (i : ℚ) -
      (g (i / p):ℚ) / ((i / p:ℕ):ℚ) / (p:ℚ) else (g i:ℚ) / (i:ℚ)) (hs:∀ m s:ℕ,0 < m → 0 < s →
      (p:ℤ)^(3 * s) ∣ (g (m * p^s):ℤ) - (g (m * p^(s - 1)):ℤ))
    (j:ℕ) (hj:0 < j)
    (hLg:∀ κ:ℕ → ℤ,(∀ k,¬ p ∣ k → g (p * k) - g k = (p:ℤ)^3 * κ k) →
    ∑ a ∈ (range (p * (p * j) + 1)).filter (fun a => ¬ p ∣ a),
      ((g a : ℤ) : ZMod (p ^ 2)) * ((a : ℕ) : ZMod (p ^ 2))⁻¹ *
        (((g (p * (p * j) - a):ℤ):ZMod (p^2)) * ((p * (p * j) - a:ℕ):ZMod (p^2))⁻¹) + (p:ZMod (p^2)) * ∑ k ∈ (range (p * j + 1)).filter (fun k => ¬ p ∣ k),
      2 * (((g (p * j - k) : ℤ) : ZMod (p ^ 2)) * ((p * j - k : ℕ) : ZMod (p ^ 2))⁻¹) *
        ((κ k:ZMod (p^2)) * ((k:ℕ):ZMod (p^2))⁻¹) = 0) :
    ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧
      coeff (p^2 * j) (T (p^2)^2) - coeff (p^(2 - 1) * j) (T (p^(2 - 1))^2) =
        (p:ℚ)^(3 * 2) * u / v:=by
  have hp:=Fact.out (p:=p.Prime)
  have hp0:(p:ℚ) ≠ 0:=by exact_mod_cast hp.ne_zero
  have hexκ:∀ k,∃ κ:ℤ,¬ p ∣ k → g (p * k) - g k = (p:ℤ)^3 * κ:=by
    intro k
    by_cases hk:p ∣ k
    · exact ⟨0,fun h => absurd hk h⟩
    · have hk0 : 0 < k := Nat.pos_of_ne_zero (fun h => hk (h ▸ dvd_zero p))
      obtain ⟨κ,hκ⟩:=hs k 1 hk0 one_pos
      refine ⟨κ,fun _ => ?_⟩
      rw [mul_comm p k]
      simpa using hκ
  choose κ hκ using hexκ
  have hL:=hLg κ hκ
  have hrep : ∃ u : ℤ, ∃ v : ℕ, ¬ p ∣ v ∧ ((∑ a ∈ (range (p * (p * j) + 1)).filter (fun a => ¬ p ∣ a),
        (g a:ℚ) / (a:ℚ) * ((g (p * (p * j) - a):ℚ) / ((p * (p * j) - a:ℕ):ℚ))) + (p:ℚ) * ∑ k ∈ (range (p * j + 1)).filter (fun k => ¬ p ∣ k),
        2 * ((g (p * j - k):ℚ) / ((p * j - k:ℕ):ℚ)) * ((κ k:ℚ) / (k:ℚ))) = (u:ℚ) / (v:ℚ) ∧ (u:ZMod (p^2)) = (v:ZMod (p^2)) * (∑ a ∈ (range (p * (p * j) + 1)).filter (fun a => ¬ p ∣ a),
      ((g a : ℤ) : ZMod (p ^ 2)) * ((a : ℕ) : ZMod (p ^ 2))⁻¹ *
        (((g (p * (p * j) - a):ℤ):ZMod (p^2)) * ((p * (p * j) - a:ℕ):ZMod (p^2))⁻¹) + (p:ZMod (p^2)) * ∑ k ∈ (range (p * j + 1)).filter (fun k => ¬ p ∣ k),
      2 * (((g (p * j - k) : ℤ) : ZMod (p ^ 2)) * ((p * j - k : ℕ) : ZMod (p ^ 2))⁻¹) *
        ((κ k:ZMod (p^2)) * ((k:ℕ):ZMod (p^2))⁻¹)):=by
    apply rep_add p hp
    · apply rep_sum p hp
      intro a ha
      have ha':=mem_filter.mp ha
      have har:=mem_range.mp ha'.1
      have ha2:¬ p ∣ p * (p * j) - a:=fun h => by
        have:=Nat.dvd_sub (dvd_mul_right p (p * j)) h
        rw [Nat.sub_sub_self (by omega)] at this
        exact ha'.2 this
      exact rep_mul p hp (rep_div p hp (g a) a ha'.2 _ rfl _ rfl)
        (rep_div p hp (g (p * (p * j) - a)) _ ha2 _ rfl _ rfl)
    · apply rep_mul p hp (rep_nat p hp p)
      apply rep_sum p hp
      intro k hk
      have hk':=mem_filter.mp hk
      have hkr:=mem_range.mp hk'.1
      have hk2:¬ p ∣ p * j - k:=fun h => by
        have:=Nat.dvd_sub (dvd_mul_right p j) h
        rw [Nat.sub_sub_self (by omega)] at this
        exact hk'.2 this
      refine rep_mul p hp (rep_mul p hp (rep_div p hp 2 1 ?_ _ (by norm_num) _ ?_)
        (rep_div p hp (g (p * j - k)) _ hk2 _ rfl _ rfl))
        (rep_div p hp (κ k) k hk'.2 _ rfl _ rfl)
      · intro h; have:=Nat.le_of_dvd one_pos h; have:=hp.two_le; omega
      · rw [Nat.cast_one,ZMod.inv_eq_of_mul_eq_one _ 1 1 (mul_one 1),mul_one]; norm_num
  rw [hL] at hrep
  have hval:=rep_final p hp hrep
  have e1:coeff (p^2 * j) (T (p^2)^2) - coeff (p^(2 - 1) * j) (T (p^(2 - 1))^2) =
      (p : ℚ) ^ 2 * (2 * ∑ k ∈ range (p * j + 1), coeff (p * j - k) D * coeff (p * k) (T p) +
        coeff (p * (p * j)) (T p^2)):=by
    refine (A727H3B.mu_rec T hT D hD 1 le_rfl 2 j).trans ?_
    congr 1
    have hz:∀ k,coeff (p^1 * k) (T (p^1)^0) - coeff (p^(1 - 1) * k) (T (p^(1 - 1))^0) = 0 :=
      fun k => A727H3B.mu_zero T 1 k
    have hb1:∀ k,coeff (p^1 * k) (T (p^1)^1) - coeff (p^(1 - 1) * k) (T (p^(1 - 1))^1) =
        coeff (p * k) (T p^1):=fun k => A727H3B.mu_base T hT 1 k one_ne_zero
    have hb2:∀ k,coeff (p^1 * k) (T (p^1)^2) - coeff (p^(1 - 1) * k) (T (p^(1 - 1))^2) =
        coeff (p * k) (T p^2):=fun k => A727H3B.mu_base T hT 2 k two_ne_zero
    rw [sum_range_succ,sum_range_succ,sum_range_one]
    simp only [hz,hb1,hb2,mul_zero,sum_const_zero,zero_add]
    simp only [Nat.reduceSub,pow_one,pow_zero,Nat.choose_one_right,Nat.choose_self,Nat.cast_one,
      Nat.cast_ofNat,one_mul,coeff_one]
    rw [sum_range_succ (fun k => (if p * j - k = 0 then (1:ℚ) else 0) * coeff (p * k) (T p^2)),Nat.sub_self,
      if_pos rfl, one_mul, sum_eq_zero (s := range (p * j))
        (f:=fun k => (if p * j - k = 0 then (1:ℚ) else 0) * coeff (p * k) (T p^2))
        (fun k hk => by rw [if_neg (by have:=mem_range.mp hk; omega),zero_mul]),zero_add]
  have e2:2 * ∑ k ∈ range (p * j + 1),coeff (p * j - k) D * coeff (p * k) (T p) =
      2 * ∑ k ∈ (range (p * j + 1)).filter (fun k => p ∣ k),coeff (p * j - k) D * coeff (p * k) (T p) + (p:ℚ)^3 * ∑ k ∈ (range (p * j + 1)).filter (fun k => ¬ p ∣ k),
        2 * ((g (p * j - k):ℚ) / ((p * j - k:ℕ):ℚ)) * ((κ k:ℚ) / (k:ℚ)):=by
    conv_lhs => rw [← sum_filter_add_sum_filter_not _ (fun k => p ∣ k)]
    rw [mul_add]
    congr 1
    rw [mul_sum,mul_sum]
    apply sum_congr rfl
    intro k hk
    have hk':=mem_filter.mp hk
    have hkr:=mem_range.mp hk'.1
    have hk2:¬ p ∣ p * j - k:=fun h => by
      have:=Nat.dvd_sub (dvd_mul_right p j) h
      rw [Nat.sub_sub_self (by omega)] at this
      exact hk'.2 this
    have hk0:(k:ℚ) ≠ 0:=by exact_mod_cast (fun h0:k = 0 => hk'.2 (by rw [h0]; exact dvd_zero p))
    rw [hD,if_neg hk2,hT,if_pos (dvd_mul_right p k),Nat.mul_div_cancel_left k hp.pos]
    have hq:(g (p * k):ℚ) = (g k:ℚ) + (p:ℚ)^3 * (κ k:ℚ):=by
      have:=congrArg (Int.cast:ℤ → ℚ) (hκ k hk'.2)
      push_cast at this
      linarith
    rw [hq]
    push_cast
    field_simp
    ring
  have e3 : coeff (p * (p * j)) (T p ^ 2) = ∑ a ∈ (range (p * (p * j) + 1)).filter (fun a => p ∣ a), coeff a (T p) * coeff (p * (p * j) - a) (T p) + (p : ℚ) ^ 2 * ∑ a ∈ (range (p * (p * j) + 1)).filter (fun a => ¬ p ∣ a),
        (g a:ℚ) / (a:ℚ) * ((g (p * (p * j) - a):ℚ) / ((p * (p * j) - a:ℕ):ℚ)):=by
    rw [pow_two,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      ← sum_filter_add_sum_filter_not _ (fun i => p ∣ i)]
    congr 1
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [mem_filter,mem_range] at hi
    have h2:¬ p ∣ p * (p * j) - i:=fun h => by
      have:=Nat.dvd_sub (dvd_mul_right p (p * j)) h
      rw [Nat.sub_sub_self (by omega)] at this
      exact hi.2 this
    rw [hT,hT,if_neg hi.2,if_neg h2]
    ring
  have vB:(∑ k ∈ (range (p * j + 1)).filter (fun k => p ∣ k),coeff (p * j - k) D * coeff (p * k) (T p)) = 0 ∨ (4:ℤ) ≤ padicValRat p (∑ k ∈ (range (p * j + 1)).filter (fun k => p ∣ k),coeff (p * j - k) D * coeff (p * k) (T p)):=by
    apply A727A.valGE_sum
    intro k hk
    have hk':=(mem_filter.mp hk).2
    have hDk:coeff (p * j - k) D = 0 ∨ (0:ℤ) ≤ padicValRat p (coeff (p * j - k) D) :=
      A727H3B.D_int D hD hs (p * j - k)
    exact A727A.valGE_mono (by norm_num) (A727A.valGE_mul hDk (Tp_ppG g T hT hs k hk'))
  have vA:(∑ a ∈ (range (p * (p * j) + 1)).filter (fun a => p ∣ a),coeff a (T p) * coeff (p * (p * j) - a) (T p)) = 0 ∨ (4:ℤ) ≤ padicValRat p (∑ a ∈ (range (p * (p * j) + 1)).filter (fun a => p ∣ a),coeff a (T p) * coeff (p * (p * j) - a) (T p)):=by
    apply A727A.valGE_sum
    intro i hi
    have hi':=(mem_filter.mp hi).2
    have h2:p ∣ p * (p * j) - i:=Nat.dvd_sub (dvd_mul_right p (p * j)) hi'
    exact A727A.valGE_mono (by norm_num)
      (A727A.valGE_mul (A727H3B.Tp_dvd T hT hs i hi') (A727H3B.Tp_dvd T hT hs _ h2))
  have hv6 : (coeff (p ^ 2 * j) (T (p ^ 2) ^ 2) - coeff (p ^ (2 - 1) * j) (T (p ^ (2 - 1)) ^ 2)) = 0 ∨
      ((3 * 2 : ℕ) : ℤ) ≤ padicValRat p
        (coeff (p^2 * j) (T (p^2)^2) - coeff (p^(2 - 1) * j) (T (p^(2 - 1))^2)):=by
    rw [e1,e2,e3]
    have hre:(p:ℚ)^2 * (2 * ∑ k ∈ (range (p * j + 1)).filter (fun k => p ∣ k),coeff (p * j - k) D * coeff (p * k) (T p) + (p:ℚ)^3 * ∑ k ∈ (range (p * j + 1)).filter (fun k => ¬ p ∣ k),
        2 * ((g (p * j - k):ℚ) / ((p * j - k:ℕ):ℚ)) * ((κ k:ℚ) / (k:ℚ)) + (∑ a ∈ (range (p * (p * j) + 1)).filter (fun a => p ∣ a),coeff a (T p) * coeff (p * (p * j) - a) (T p) + (p:ℚ)^2 * ∑ a ∈ (range (p * (p * j) + 1)).filter (fun a => ¬ p ∣ a),
        (g a:ℚ) / (a:ℚ) * ((g (p * (p * j) - a):ℚ) / ((p * (p * j) - a:ℕ):ℚ)))) =
        (p:ℚ)^2 * ((∑ k ∈ (range (p * j + 1)).filter (fun k => p ∣ k),coeff (p * j - k) D * coeff (p * k) (T p) + ∑ k ∈ (range (p * j + 1)).filter (fun k => p ∣ k),coeff (p * j - k) D * coeff (p * k) (T p)) + ∑ a ∈ (range (p * (p * j) + 1)).filter (fun a => p ∣ a),coeff a (T p) * coeff (p * (p * j) - a) (T p) + (p:ℚ)^2 * ((∑ a ∈ (range (p * (p * j) + 1)).filter (fun a => ¬ p ∣ a),
        (g a:ℚ) / (a:ℚ) * ((g (p * (p * j) - a):ℚ) / ((p * (p * j) - a:ℕ):ℚ))) + (p:ℚ) * ∑ k ∈ (range (p * j + 1)).filter (fun k => ¬ p ∣ k),
        2 * ((g (p * j - k):ℚ) / ((p * j - k:ℕ):ℚ)) * ((κ k:ℚ) / (k:ℚ)))):=by ring
    rw [hre]
    have hin := A727A.valGE_add (A727A.valGE_add (A727A.valGE_add vB vB) vA)
      (A727A.valGE_mono (by norm_num) (A727A.valGE_mul (A727A.valGE_p_pow (p:=p) 2) hval))
    exact A727A.valGE_mono (by norm_num) (A727A.valGE_mul (A727A.valGE_p_pow (p:=p) 2) hin)
  exact A727H3B.pdiv_of_valGE hv6
end Q
end OMA.SisterH3d
namespace OMA.R_oeis_a362727_R1_H3_R1_H3_R1
def H1:Prop :=
  ∀ A:ℕ → ℤ,(∀ k,A k = (∑ i ∈ Finset.range k,(-1:ℤ)^i * (((k) - 1).choose i:ℤ) * ((2 * (k) - i - 1).choose ((k) - i):ℤ)^2)) →
  ∀ p : ℕ, p.Prime → 7 ≤ p →
    (10 : ZMod (p ^ 2)) * ∑ s ∈ Finset.Ico 1 p, ((A (p - s) : ℤ) : ZMod (p ^ 2)) *
        (((6 * A s - A (p + s) : ℤ) : ZMod (p ^ 2)) +
          3 * (p:ZMod (p^2)) * ((A s:ℤ):ZMod (p^2)) * ((s:ℕ):ZMod (p^2))⁻¹) *
        ((s * (p - s):ℕ):ZMod (p^2))⁻¹ =
      3 * ∑ k ∈ Finset.Ico 1 p,(((k:ℕ):ZMod (p^2))⁻¹)^2
def H2:Prop :=
  ∀ A:ℕ → ℤ,(∀ k,A k = (∑ i ∈ Finset.range k,(-1:ℤ)^i * (((k) - 1).choose i:ℤ) * ((2 * (k) - i - 1).choose ((k) - i):ℤ)^2)) →
  ∀ p : ℕ, p.Prime → 7 ≤ p → ∀ r j : ℕ, 3 ≤ r → 0 < j → ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧
    PowerSeries.coeff (p ^ r * j) ((PowerSeries.mk fun i : ℕ => ((p ^ r : ℕ) : ℚ) *
        (if i % 2 = 1 then 2 * (A i:ℚ) / (i:ℚ) else 0) - if p^r ∣ i then
        (if (i / p^r) % 2 = 1 then 2 * (A (i / p^r):ℚ) / ((i / p^r:ℕ):ℚ) else 0) else 0)^2) -
      PowerSeries.coeff (p ^ (r - 1) * j) ((PowerSeries.mk fun i : ℕ => ((p ^ (r - 1) : ℕ) : ℚ) *
        (if i % 2 = 1 then 2 * (A i:ℚ) / (i:ℚ) else 0) - if p^(r - 1) ∣ i then
        (if (i / p^(r - 1)) % 2 = 1 then 2 * (A (i / p^(r - 1)):ℚ) / ((i / p^(r - 1):ℕ):ℚ) else 0) else 0)^2) =
      (p:ℚ)^(3 * r) * u / v
theorem main:H1 → H2 → OMA.R_oeis_a362727_R1_H3_R1.H3:=by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  unfold OMA.R_oeis_a362727_R1_H3_R1.H3
  intro A hA p hp hp7 r j hr hj
  rcases Nat.lt_or_ge r 3 with h | h
  · obtain rfl : r = 2 := by omega
    have:Fact p.Prime:=⟨hp⟩
    have hpo:p % 2 = 1:=hp.eq_two_or_odd.resolve_left (by omega)
    have hAc:∀ n,0 < n → A n = (Classical.choose OMA.SisterRank1.cc_ex) n:=by
      intro n hn
      rw [hA,SisterSteps.AltA208675.alt_eq_A208675 n hn,OMA.SisterRank1.cc_def]
    have hcore : (10 : ZMod (p ^ 2)) * ∑ s ∈ Finset.Ico 1 p, (((Classical.choose OMA.SisterRank1.cc_ex) (p - s) : ℤ) : ZMod (p ^ 2)) *
        (((6 * (Classical.choose OMA.SisterRank1.cc_ex) s - (Classical.choose OMA.SisterRank1.cc_ex) (p + s) : ℤ) : ZMod (p ^ 2)) +
          3 * (p:ZMod (p^2)) * (((Classical.choose OMA.SisterRank1.cc_ex) s:ℤ):ZMod (p^2)) * ((s:ℕ):ZMod (p^2))⁻¹) *
        ((s * (p - s):ℕ):ZMod (p^2))⁻¹ =
      3 * ∑ k ∈ Finset.Ico 1 p,(((k:ℕ):ZMod (p^2))⁻¹)^2:=by
      rw [← h1 A hA p hp hp7]
      congr 1
      apply Finset.sum_congr rfl
      intro s hs
      have hs':=Finset.mem_Ico.mp hs
      rw [hAc (p - s) (by omega),hAc s (by omega),hAc (p + s) (by omega)]
    obtain ⟨g,hg⟩:∃ g:ℕ → ℤ,∀ i,g i = if i % 2 = 1 then 2 * A i else 0:=⟨_,fun _ => rfl⟩
    have hgq:∀ i:ℕ,(g i:ℚ) / (i:ℚ) = if i % 2 = 1 then 2 * (A i:ℚ) / (i:ℚ) else 0:=by
      intro i
      rw [hg i]
      split_ifs <;> push_cast <;> simp
    have hgc:∀ i,g i = (1 - (-1:ℤ)^i) * (Classical.choose OMA.SisterRank1.cc_ex) i:=by
      intro i
      rw [hg i]
      split_ifs with hi
      · rw [Odd.neg_one_pow (Nat.odd_iff.mpr hi), hAc i (by omega)]
        ring
      · rw [Even.neg_one_pow (Nat.even_iff.mpr (by omega))]
        ring
    have hsc : ∀ m s : ℕ, 0 < m → 0 < s →
        (p:ℤ)^(3 * s) ∣ (g (m * p^s):ℤ) - (g (m * p^(s - 1)):ℤ):=by
      intro m s hm hs
      have hd:=OMA.SisterSeed.seed_full p hp m s hm hs
      rw [if_pos hp7,← OMA.SisterRank1.cc_def,← OMA.SisterRank1.cc_def] at hd
      have hpar:(m * p^s) % 2 = (m * p^(s - 1)) % 2:=by
        have e:m * p^s = m * p^(s - 1) * p:=by
          rw [mul_assoc,← pow_succ,Nat.sub_add_cancel hs]
        rw [e,Nat.mul_mod,hpo,mul_one,Nat.mod_mod]
      have hpos:0 < m * p^(s - 1):=Nat.mul_pos hm (pow_pos hp.pos _)
      have hpos':0 < m * p^s:=Nat.mul_pos hm (pow_pos hp.pos _)
      rw [hg,hg,hpar]
      split_ifs
      · rw [hAc _ hpos', hAc _ hpos, ← mul_sub]
        exact dvd_mul_of_dvd_right hd _
      · simp
    have key := OMA.SisterH3d.level2G (p := p) g hp7
      (fun q => PowerSeries.mk fun i : ℕ => (q : ℚ) * ((g i : ℚ) / (i : ℚ)) -
        if q ∣ i then (g (i / q):ℚ) / ((i / q:ℕ):ℚ) else 0)
      (fun q i => PowerSeries.coeff_mk _ _)
      (PowerSeries.mk fun i : ℕ => if p ∣ i then (g i : ℚ) / (i : ℚ) -
        (g (i / p):ℚ) / ((i / p:ℕ):ℚ) / (p:ℚ) else (g i:ℚ) / (i:ℚ))
      (fun i => PowerSeries.coeff_mk _ _)
      hsc j hj (fun κg hκg => OMA.SisterH3d.hL727 p j hp hp7 hj g hgc hcore κg hκg)
    simpa only [hgq] using key
  · exact h2 A hA p hp hp7 r j h hj
end OMA.R_oeis_a362727_R1_H3_R1_H3_R1
namespace OMA.SisterSeed
open Finset
end OMA.SisterSeed
namespace OMA.SisterSeed
open Finset
end OMA.SisterSeed
namespace OMA.SisterSeed
open Finset
end OMA.SisterSeed
namespace OMA.SisterSeed
open Finset
end OMA.SisterSeed
namespace OMA.SisterSeed
open Finset
end OMA.SisterSeed
namespace OMA.SisterSeed
open Finset
end OMA.SisterSeed
namespace OMA.SisterSeed
open Finset
end OMA.SisterSeed
namespace OMA.SisterSeed
open Finset
end OMA.SisterSeed
namespace OMA.SisterSeed
open Finset
end OMA.SisterSeed
namespace OMA.SisterRank1
open Finset
open scoped Nat
end OMA.SisterRank1
open Finset
namespace A727Res
def aperyZetaTwo (n:ℕ):ℕ :=
  ∑ k ∈ range (n + 1),(n.choose k)^2 * (n + k).choose k
theorem apery_match (n : ℕ) :
    (aperyZetaTwo n:ℤ) = Classical.choose OMA.SisterRank1.bb_ex n:=by
  simp only [aperyZetaTwo,OMA.SisterRank1.bb_def,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow]
end A727Res
open A727Res
/- moment.Interior -/
section
open Finset
namespace A362728.Deform
namespace FilePrivate_moment_Interior
end FilePrivate_moment_Interior
open FilePrivate_moment_Interior
variable {R:Type*} [CommRing R]
def down (x t:R) (k:ℕ):R:=∏ j ∈ range k,((x-j)^2-t)
def up (x:R) (k:ℕ):R:=∏ j ∈ range k,(x+j+1)
def term (x t:R) (u:ℕ → R) (k:ℕ):R:=u k * down x t k * up x k
private theorem FilePrivate_moment_Interior.down_head (x t : R) (k : ℕ) :
    down x t (k+1) = (x^2-t)*down (x-1) t k:=by
  unfold down
  rw [prod_range_succ']
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,sub_zero]
  have h (i:ℕ):x-(i+1) = x-1-i:=by ring
  simp_rw [h]
  ring
private theorem FilePrivate_moment_Interior.up_head (x:R) (k:ℕ):up x (k+1) = (x+1)*up (x+1) k:=by
  unfold up
  rw [prod_range_succ']
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,add_zero]
  have h (i:ℕ):x+((i:R)+1)+1=x+1+i+1:=by ring
  simp_rw [h]
  ring
private theorem FilePrivate_moment_Interior.down_tail (x t : R) (k : ℕ) :
    down x t (k+1)=down x t k*((x-k)^2-t):=prod_range_succ _ _
private theorem FilePrivate_moment_Interior.up_tail (x:R) (k:ℕ):up x (k+1)=up x k*(x+k+1):=prod_range_succ _ _
def ca (x t:R):=x^2*(x+1)*((x+1)^4+4*t^2)
def cb (x t:R):=(11*x*(x+1)+3)*x^2*(x+1)^3+2*t^2*((x+1)^3+x^2*(x+1))
def cc (x t:R):=(x+1)^3*(x^4-t^2)
private def FilePrivate_moment_Interior.cert (x t k:R) :=
  (x^2+t)*(x+1)^3*k^2+
    x*(6*x^5+21*x^4-7*x^3*t+27*x^3-16*x^2*t+15*x^2+2*x*t^2-11*x*t+3*x-2*t)*k+
    (x+1)*(-11*x^6-31*x^5-31*x^4-13*x^3+x^2*t^2-2*x^2-2*x*t^2-t^2)
private def FilePrivate_moment_Interior.lhs (x t:R) (u:ℕ → R) (k:ℕ) :=
  ca x t * term (x+1) t u k - cb x t * term x t u k - cc x t * term (x-1) t u k
set_option maxHeartbeats 4000000 in
private theorem FilePrivate_moment_Interior.step (x t : R) (u : ℕ → R) (j : ℕ)
    (hu:u (j+1)*((j:R)+1)*(((j:R)+1)^2+t)=u j) :
    lhs x t u (j+1) =
      cert x t (j+1)*term x t u (j+1) - cert x t j * term x t u j:=by
  cases j with
  | zero =>
    simp only [Nat.cast_zero,Nat.zero_add] at hu ⊢
    simp only [lhs,term,down,up,cert,ca,cb,cc,prod_range_succ,prod_range_zero,
      Nat.cast_zero,sub_zero,add_zero,one_mul]
    rw [←hu]
    ring
  | succ k =>
    simp only [Nat.cast_add,Nat.cast_one] at hu ⊢
    have dxu:down (x+1) t (k+1+1) = ((x+1)^2-t)*(x^2-t)*down (x-1) t k:=by
      rw [down_head,add_sub_cancel_right,down_head]; ring
    have dxm:down x t (k+1+1) = (x^2-t)*down (x-1) t k*((x-1-k)^2-t):=by
      rw [down_head,down_tail]; ring
    have dxd:down (x-1) t (k+1+1) = down (x-1) t k*((x-1-k)^2-t)*((x-1-k-1)^2-t):=by
      rw [down_tail,down_tail,Nat.cast_add,Nat.cast_one]; ring
    have uxu:up (x+1) (k+1+1) = up (x+1) k*(x+k+2)*(x+k+3):=by
      rw [up_tail,up_tail,Nat.cast_add,Nat.cast_one]; ring
    have uxm:up x (k+1+1) = (x+1)*up (x+1) k*(x+k+2):=by
      rw [up_head,up_tail]; ring
    have uxd:up (x-1) (k+1+1) = x*(x+1)*up (x+1) k:=by
      rw [up_head,sub_add_cancel,up_head]; ring
    simp only [lhs,term,dxu,dxm,dxd,uxu,uxm,uxd,down_head x t k,up_head x k]
    rw [←hu]
    unfold ca cb cc cert
    ring
set_option maxHeartbeats 1000000 in
private theorem FilePrivate_moment_Interior.step_zero (x t : R) (u : ℕ → R) :
    lhs x t u 0 = cert x t 0 * term x t u 0:=by
  simp only [lhs,term,down,up,prod_range_zero,mul_one,ca,cb,cc,cert]
  ring
theorem recurrence (x t : R) (u : ℕ → R) (N : ℕ)
    (hu:∀ j < N,u (j+1)*((j:R)+1)*(((j:R)+1)^2+t)=u j)
    (hend:term x t u N=0) :
    ca x t * (∑ k ∈ range (N+1),term (x+1) t u k) =
    cb x t * (∑ k ∈ range (N+1),term x t u k) +
    cc x t * (∑ k ∈ range (N+1),term (x-1) t u k):=by
  let g (k:ℕ):=cert x t (k:R)*term x t u k
  have hrec:(∑ k ∈ range (N+1),lhs x t u k) = 0:=by
    rw [sum_range_succ',step_zero]
    have hh:(∑ k ∈ range N,lhs x t u (k+1)) =
        ∑ k ∈ range N,(g (k+1)-g k):=by
      apply sum_congr rfl
      intro k hk
      simpa [g] using step x t u k (hu k (mem_range.mp hk))
    rw [hh,sum_range_sub]
    simp [g,hend]
  simp only [lhs,sum_sub_distrib,←mul_sum] at hrec
  linear_combination hrec
end A362728.Deform
end
/- finitefield.MidRec -/
section
open Finset
namespace A362728.MidRec
namespace FilePrivate_finitefield_MidRec
end FilePrivate_finitefield_MidRec
open FilePrivate_finitefield_MidRec
private def FilePrivate_finitefield_MidRec.f (n k:ℕ):ℚ :=
  (n.choose k:ℚ)^2 * ((n+k).choose k:ℚ)
private theorem FilePrivate_finitefield_MidRec.van {n k:ℕ} (h:n<k):f n k = 0:=by
  simp [f,Nat.choose_eq_zero_of_lt h]
private theorem FilePrivate_finitefield_MidRec.up (n k : ℕ) :
    f (n+1) k * ((n:ℚ)+1-k)^2 = f n k * ((n:ℚ)+1)*(n+k+1):=by
  by_cases h:k≤n+1
  · have h1 := congrArg (fun t : ℕ => (t:ℚ)) (Nat.choose_mul_succ_eq n k)
    have h2:=congrArg (fun t:ℕ => (t:ℚ)) (Nat.choose_mul_succ_eq (n+k) k)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h] at h1
    rw [show n+k+1-k = n+1 by omega] at h2
    push_cast at h1 h2
    unfold f
    rw [show n+1+k=n+k+1 by omega]
    calc
      _ = (((n+1).choose k:ℚ)*((n:ℚ)+1-k))^2*((n+k+1).choose k:ℚ):=by ring
      _ = (n.choose k:ℚ)^2*((n:ℚ)+1)*(((n+k+1).choose k:ℚ)*(n+1)):=by
        rw [←h1]; ring
      _ = _:=by rw [←h2]; ring
  · rw [van (show n+1<k by omega),van (show n<k by omega)]; ring
private theorem FilePrivate_finitefield_MidRec.diagonal (n j : ℕ) :
    f (n+1) (j+1) * ((j:ℚ)+1)^3 =
      f n j * ((n:ℚ)+1)^2 * (n+j+2) * (n+j+1) / (n+1):=by
  have h1:=congrArg (fun t:ℕ => (t:ℚ)) (Nat.add_one_mul_choose_eq n j)
  have h2:=congrArg (fun t:ℕ => (t:ℚ)) (Nat.add_one_mul_choose_eq (n+j+1) j)
  have h3:=congrArg (fun t:ℕ => (t:ℚ)) (Nat.choose_mul_succ_eq (n+j) j)
  rw [show n+j+1-j=n+1 by omega] at h3
  push_cast at h1 h2 h3
  unfold f
  rw [show n+1+(j+1)=n+j+1+1 by omega]
  apply (eq_div_iff (by positivity)).mpr
  calc
    _ = (((n+1).choose (j+1):ℚ)*(j+1))^2*(((n+j+1+1).choose (j+1):ℚ)*(j+1))*(n+1):=by ring
    _ = _:=by rw [←h1,←h2]; linear_combination (n.choose j:ℚ)^2 * (n+1)^2 * (n+j+2) * -h3
private def FilePrivate_finitefield_MidRec.sigma (n k:ℚ):=k^2 + 3*(2*n+1)*k - 11*n^2 - 9*n - 2
private theorem FilePrivate_finitefield_MidRec.step (n j : ℕ) :
    ((n:ℚ)+2)^2*f (n+2) (j+1) -
      (11*((n:ℚ)+1)^2+11*(n+1)+3)*f (n+1) (j+1) -
      ((n:ℚ)+1)^2*f n (j+1) =
      sigma (n+1) (j+1)*f (n+1) (j+1) - sigma (n+1) j*f (n+1) j:=by
  have ha:=up (n+1) (j+1)
  have hb:=up n (j+1)
  have hc:=diagonal (n+1) j
  push_cast at ha hb hc
  have hA : f (n+1) (j+1) = f (n+2) (j+1) * ((n:ℚ)+1+1-(j+1))^2 /
      (((n:ℚ)+1+1)*(n+1+(j+1)+1)):=by
    apply (eq_div_iff (by positivity)).mpr
    linear_combination -ha
  have hB : f n (j+1) = f (n+1) (j+1) * ((n:ℚ)+1-(j+1))^2 /
      (((n:ℚ)+1)*(n+(j+1)+1)):=by
    apply (eq_div_iff (by positivity)).mpr
    linear_combination -hb
  have hC : f (n+1) j = f (n+2) (j+1) * ((j:ℚ)+1)^3/
      (((n:ℚ)+2)*(n+1+j+2)*(n+1+j+1)):=by
    apply (eq_div_iff (by positivity)).mpr
    field_simp at hc
    linear_combination -hc
  rw [hB,hA,hC]
  unfold sigma
  field_simp
  ring
theorem apery_recurrence (n : ℕ) :
    (n+2)^2 * aperyZetaTwo (n+2) =
      (11*(n+1)^2 + 11*(n+1) + 3)*aperyZetaTwo (n+1) + (n+1)^2*aperyZetaTwo n:=by
  let g (k:ℕ):ℚ:=sigma (n+1) k * f (n+1) k
  let u (k : ℕ) : ℚ := ((n:ℚ)+2)^2*f (n+2) k -
    (11*((n:ℚ)+1)^2+11*(n+1)+3)*f (n+1) k - ((n:ℚ)+1)^2*f n k
  have h0:u 0 = g 0:=by simp [u,g,sigma,f]; ring
  have h1 (j:ℕ):u (j+1) = g (j+1) - g j:=by simpa [u,g] using step n j
  have hz:∑ i ∈ range (n+2+1),u i = 0:=by
    rw [sum_range_succ',h0]
    simp_rw [h1]
    rw [sum_range_sub]
    simp [g,van (show n+1<n+2 by omega)]
  have hs (a b : ℕ) (hab : a≤b) :
      (∑ i ∈ range (b+1),f a i) = (aperyZetaTwo a:ℚ):=by
    unfold aperyZetaTwo
    push_cast
    symm
    exact sum_subset (range_mono (Nat.succ_le_succ hab)) (fun i hi hni => van (by
      simp at hni; omega))
  simp only [u,sum_sub_distrib,←mul_sum,hs _ _ (by omega:n+2≤n+2),
    hs _ _ (by omega:n+1≤n+2),hs _ _ (by omega:n≤n+2)] at hz
  exact_mod_cast (show ((n:ℚ)+2)^2*(aperyZetaTwo (n+2):ℚ) =
    (11*((n:ℚ)+1)^2+11*(n+1)+3)*(aperyZetaTwo (n+1):ℚ) +
    ((n:ℚ)+1)^2*(aperyZetaTwo n:ℚ) by linarith only [hz])
end A362728.MidRec
end
/- heighttwo.structural.Terminating -/
section
open Finset
namespace A362728.HeightTwo.Terminating
namespace FilePrivate_heighttwo_structural_Terminating
end FilePrivate_heighttwo_structural_Terminating
open FilePrivate_heighttwo_structural_Terminating
variable {R:Type*} [CommRing R]
abbrev B (R:Type*) [NatCast R] (n:ℕ):R:=(aperyZetaTwo n:R)
theorem apery_rec (n : ℕ) :
    ((n:R)+1)^2 * B R (n+1) =
    (11*(n:R)*((n:R)+1)+3)*B R n + (n:R)^2*B R (n-1):=by
  cases n with
  | zero => norm_num [B,aperyZetaTwo,sum_range_succ]
  | succ n =>
    have h:=congrArg (fun m:ℕ => (m:R)) (MidRec.apery_recurrence n)
    push_cast at h
    unfold B
    simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    linear_combination h
def weighted (G d:ℕ → R) (i:ℕ):R :=
  (-1:R)^(i-1)*(2*B R i-B R (i-1))*(G i+2*G (i-1))*d i
private def FilePrivate_heighttwo_structural_Terminating.wronskian (δ:R) (G d:ℕ → R) (i:ℕ):R :=
  (-1:R)^i * (i:R)^2 * (B R (i-1)*G i-B R i*G (i-1)) +
    δ*(-1:R)^(i-1)*B R (i-1)*(G i+2*G (i-1))*d i
def adjoint (δ:R) (G d:ℕ → R) (n:ℕ):Prop :=
  ((n:R)+1)^2*G (n+1) - (11*(n:R)*((n:R)+1)+3)*G n - (n:R)^2*G (n-1) =
    δ*(G (n+1)*d (n+1)+2*G n*(d (n+1)+d n)+4*G (n-1)*d n)
private theorem FilePrivate_heighttwo_structural_Terminating.green_step (δ : R) (G d : ℕ → R) (k : ℕ)
    (hg:adjoint δ G d (k+1)) :
    δ * weighted G d (k+1) = wronskian δ G d (k+2) - wronskian δ G d (k+1):=by
  have hb:=apery_rec (R:=R) (k+1)
  unfold adjoint at hg
  simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at hb hg
  unfold weighted wronskian
  simp only [show k+2=k+1+1 by omega,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,
    pow_succ (-1:R)]
  linear_combination -((-1:R)^k)*(B R (k+1)*hg-G (k+1)*hb)
theorem green_sum (N : ℕ) (hN : 2 ≤ N) (δ : R) (G d : ℕ → R)
    (hg:∀ i,0 < i → i+1 < N → adjoint δ G d i) :
    δ * (∑ j ∈ range (N-1),weighted G d (j+1)) =
      wronskian δ G d (N-1) - wronskian δ G d 1 + δ*weighted G d (N-1):=by
  have hbulk:δ * (∑ j ∈ range (N-2),weighted G d (j+1)) =
      wronskian δ G d (N-1) - wronskian δ G d 1:=by
    rw [mul_sum]
    calc
      _ = ∑ j ∈ range (N-2),(wronskian δ G d (j+1+1)-wronskian δ G d (j+1)):=by
        apply sum_congr rfl
        intro j hj
        exact green_step δ G d j (hg _ (by omega) (by have:=mem_range.mp hj; omega))
      _ = _:=by
        rw [sum_range_sub (fun j => wronskian δ G d (j+1))]
        simp only [show N-2+1=N-1 by omega,zero_add]
  conv_lhs => rw [show N-1=N-2+1 by omega,sum_range_succ]
  rw [mul_add,hbulk,show N-2+1=N-1 by omega]
private theorem FilePrivate_heighttwo_structural_Terminating.endpoint (n q d g h K H P : R)
    (hq:(1+n^2)*q=1) (hd:(n-1)^2*d=1)
    (hg:g=(3-2*n^2)*q) (hh:h=-(3-5*n+3*n^2)*q)
    (hrec:(n-1)^2*K=n^2*P-(11*n*(n-1)+3)*H) :
    (n-1)^2*(K-h*H)-(3-g)
      + n^4*(-2*H*(1+2*h)*d-(g+2)) = n^2*(P+2*H-5):=by
  rw [hg,hh]
  have hh':1+2*(-(3-5*n+3*n^2)*q) = -5*(n-1)^2*q:=by
    linear_combination -hq
  rw [hh']
  linear_combination hrec + 10*n^4*H*q*hd +
    ((13*n^2-11*n+3)*H+2*n^4-5*n^2+3)*hq
def row (N:ℕ) (u:ℕ → R) (x:R):R :=
  ∑ k ∈ range N,Deform.term x ((N:R)^2) u k
def mirror (N:ℕ) (u:ℕ → R) (i:ℕ):R :=
  (-1:R)^i * row N u (-(i:R)-1)
private lemma FilePrivate_heighttwo_structural_Terminating.up_zero (x : R) {k j : ℕ} (hj : j < k) (hz : x+j+1=0) :
    Deform.up x k=0:=by
  exact prod_eq_zero (mem_range.mpr hj) hz
private lemma FilePrivate_heighttwo_structural_Terminating.down_zero (x t : R) {k j : ℕ} (hj : j < k) (hz : (x-j)^2-t=0) :
    Deform.down x t k=0:=by
  exact prod_eq_zero (mem_range.mpr hj) hz
private lemma FilePrivate_heighttwo_structural_Terminating.row_pair (N : ℕ) (hN : 2 ≤ N) (u : ℕ → R) (x : R) (hu : u 0=1)
    (hz:∀ k,2 ≤ k → k < N → Deform.term x ((N:R)^2) u k=0) :
    row N u x=1+u 1*(x^2-(N:R)^2)*(x+1):=by
  unfold row
  have h:=sum_range_add (Deform.term x ((N:R)^2) u) 2 (N-2)
  rw [show 2+(N-2)=N by omega] at h
  rw [h,Finset.sum_eq_zero (f:=fun j => Deform.term x ((N:R)^2) u (2+j)) (by
    intro j hj
    exact hz _ (by omega) (by have:=mem_range.mp hj; omega)),add_zero]
  simp [Deform.term,Deform.down,Deform.up,sum_range_succ,hu]
theorem mirror_endpoints (N : ℕ) (hN : 3 ≤ N) (ho : Odd N) (u : ℕ → R) (hu : u 0=1)
    (h1:u 1*(1+(N:R)^2)=1) :
    mirror N u 0=1 ∧ mirror N u 1=(3-2*(N:R)^2)*u 1 ∧
    mirror N u (N-2)=-(3-5*(N:R)+3*(N:R)^2)*u 1 ∧ mirror N u (N-1)=1:=by
  have hs:(-1:R)^(N-1)=1:=(show Even (N-1) by obtain ⟨j,hj⟩:=ho; exact ⟨j,by omega⟩).neg_one_pow
  have ht:(-1:R)^(N-2) = -1 :=
    (show Odd (N-2) by obtain ⟨j,hj⟩:=ho; exact ⟨j-1,by omega⟩).neg_one_pow
  have lo (i:ℕ) (hi:i ≤ 1):row N u (-(i:R)-1)=
      1+u 1*((-(i:R)-1)^2-(N:R)^2)*((-(i:R)-1)+1):=by
    apply row_pair N (by omega) u _ hu
    intro k hk _
    simp only [Deform.term,up_zero (-(i:R)-1) (j:=i) (by omega:i < k) (by ring),mul_zero]
  have high (i:ℕ) (hi:i ≤ 1):row N u ((i:R)-(N:R))=
      1+u 1*(((i:R)-(N:R))^2-(N:R)^2)*(((i:R)-(N:R))+1):=by
    apply row_pair N (by omega) u _ hu
    intro k hk _
    simp only [Deform.term,down_zero ((i:R)-(N:R)) ((N:R)^2) (j:=i) (by omega : i < k)
      (by ring),mul_zero,zero_mul]
  unfold mirror
  rw [hs,ht,lo 0 (by decide),lo 1 (by decide)]
  have hc:-((N-2:ℕ):R)-1 = (1:ℕ)-(N:R):=by rw [Nat.cast_sub (by omega:2 ≤ N)]; push_cast; ring
  have hc':-((N-1:ℕ):R)-1 = (0:ℕ)-(N:R):=by rw [Nat.cast_sub (by omega:1 ≤ N)]; push_cast; ring
  rw [hc,hc',high 1 (by decide),high 0 (by decide)]
  push_cast
  constructor
  · ring
  constructor
  · linear_combination h1
  constructor
  · linear_combination h1
  · ring
private theorem FilePrivate_heighttwo_structural_Terminating.normalize (x t a b c d e : R) (hd : x^2*d=1) (he : (x+1)^2*e=1)
    (hr:Deform.ca (-x-1) t*c + Deform.cb (-x-1) t*b - Deform.cc (-x-1) t*a=0) :
    (x+1)^2*a-(11*x*(x+1)+3)*b-x^2*c =
      t^2*(a*e+2*b*(e+d)+4*c*d):=by
  have hx:IsUnit x:=isUnit_iff_exists_inv.mpr ⟨x*d,by linear_combination hd⟩
  have hy:IsUnit (x+1):=isUnit_iff_exists_inv.mpr ⟨(x+1)*e,by linear_combination he⟩
  apply ((hx.pow 3).mul (hy.pow 2)).mul_left_inj.mp
  unfold Deform.ca Deform.cb Deform.cc at hr
  linear_combination hr - x*(x+1)^2*t^2*(2*b+4*c)*hd - x^3*t^2*(a+2*b)*he
theorem mirror_adjoint (N : ℕ) (u d : ℕ → R)
    (hu:∀ k,k < N-1 → u (k+1)*((k:R)+1)*(((k:R)+1)^2+(N:R)^2)=u k)
    (hd:∀ k,0 < k → k < N → (k:R)^2*d k=1) (i:ℕ) (hi:0 < i) (hiN:i+1 < N) :
    adjoint ((N:R)^4) (mirror N u) d i:=by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
  let x:R:=(k:R)+1
  have wz:=Deform.recurrence (-x-1) ((N:R)^2) u (N-1) hu (by
    unfold Deform.term
    rw [up_zero (-x-1) (j:=k+1) (by omega : k+1 < N-1)
      (by dsimp [x]; push_cast; ring),mul_zero])
  rw [show N-1+1=N by omega] at wz
  change Deform.ca (-x-1) ((N:R)^2) * row N u (-x-1+1) =
    Deform.cb (-x-1) ((N:R)^2) * row N u (-x-1) +
    Deform.cc (-x-1) ((N:R)^2) * row N u (-x-1-1) at wz
  have hr : Deform.ca (-x-1) ((N:R)^2)*mirror N u k +
      Deform.cb (-x-1) ((N:R)^2)*mirror N u (k+1) -
      Deform.cc (-x-1) ((N:R)^2)*mirror N u (k+2)=0:=by
    unfold mirror
    simp only [show k+2=k+1+1 by omega,Nat.cast_add,Nat.cast_one,pow_succ (-1:R)]
    rw [show -(k:R)-1=(-x-1+1) by dsimp [x]; ring,
      show -((k:R)+1)-1=-x-1 by rfl,
      show -((k:R)+1+1)-1=-x-1-1 by dsimp [x]; ring]
    linear_combination ((-1:R)^k)*wz
  have h0:=hd (k+1) (by omega) (by omega)
  have h1:=hd (k+2) (by omega) (by omega)
  simp only [show k+2=k+1+1 by omega,Nat.cast_add,Nat.cast_one] at h0 h1
  simpa only [adjoint,Nat.succ_eq_add_one,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,x,← pow_mul,
    show 2*2=4 by decide] using normalize x ((N:R)^2) _ _ _ _ _ h0 h1 hr
theorem finite_identity (N : ℕ) (hN : 3 ≤ N) (ho : Odd N) (u d : ℕ → R)
    (hu0:u 0=1)
    (hu:∀ k,k < N-1 → u (k+1)*((k:R)+1)*(((k:R)+1)^2+(N:R)^2)=u k)
    (hd:∀ k,0 < k → k < N → (k:R)^2*d k=1) :
    (N:R)^4*(∑ j ∈ range (N-1),weighted (mirror N u) d (j+1)) =
      (N:R)^2*(B R N+2*B R (N-1)-5):=by
  have h1:=hu 0 (by omega)
  simp only [Nat.cast_zero,zero_add,one_pow,mul_one,hu0] at h1
  obtain ⟨e0,e1,eh,ee⟩:=mirror_endpoints N hN ho u hu0 h1
  have hsum:=green_sum N (by omega) ((N:R)^4) (mirror N u) d (mirror_adjoint N u d hu hd)
  have b0:B R 0=1:=by norm_num [B,aperyZetaTwo]
  have b1:B R 1=3:=by norm_num [B,aperyZetaTwo,sum_range_succ]
  have d1:=hd 1 (by decide) (by omega)
  simp only [Nat.cast_one,one_pow,one_mul] at d1
  have hm:((N-1:ℕ):R)=(N:R)-1:=by rw [Nat.cast_sub (by omega:1 ≤ N),Nat.cast_one]
  have dh:=hd (N-1) (by omega) (by omega)
  rw [hm] at dh
  have hrecB:=apery_rec (R:=R) (N-1)
  rw [hm,show N-1+1=N by omega,show N-1-1=N-2 by omega] at hrecB
  have hb:((N:R)-1)^2*B R (N-2)=(N:R)^2*B R N-(11*(N:R)*((N:R)-1)+3)*B R (N-1):=by
    linear_combination -hrecB
  have hs:(-1:R)^(N-1)=1 :=
    (show Even (N-1) by obtain ⟨j,hj⟩:=ho; exact ⟨j,by omega⟩).neg_one_pow
  have ht:(-1:R)^(N-2) = -1 :=
    (show Odd (N-2) by obtain ⟨j,hj⟩:=ho; exact ⟨j-1,by omega⟩).neg_one_pow
  rw [hsum]
  unfold weighted wronskian
  simp only [show N-1-1=N-2 by omega,hs,ht,ee,eh,hm,one_mul,neg_one_mul,
    Nat.sub_self,pow_zero,pow_one,Nat.cast_one,one_pow,e0,e1,b0,b1,d1,mul_one]
  have hend := endpoint (R:=R) (N:R) (u 1) (d (N-1))
    ((3-2*(N:R)^2)*u 1) (-(3-5*(N:R)+3*(N:R)^2)*u 1)
    (B R (N-2)) (B R (N-1)) (B R N) (by simpa [mul_comm] using h1) dh rfl rfl hb
  linear_combination hend
theorem nilpotent_identity (N : ℕ) (hN : 3 ≤ N) (ho : Odd N) (u d : ℕ → R)
    (hu0:u 0=1) (hnil:(N:R)^6=0)
    (hu:∀ k,k < N-1 → u (k+1)*((k:R)+1)*(((k:R)+1)^2+(N:R)^2)=u k)
    (hd:∀ k,0 < k → k < N → (k:R)^2*d k=1) :
    (N:R)^4*(∑ j ∈ range (N-1),weighted (B R) d (j+1)) =
      (N:R)^2*(B R N+2*B R (N-1)-5):=by
  let G:=mirror N u
  have h1:=hu 0 (by omega)
  simp only [Nat.cast_zero,zero_add,one_pow,mul_one,hu0] at h1
  obtain ⟨g0,g1,_,_⟩:=mirror_endpoints N hN ho u hu0 h1
  have hz8:(N:R)^8=0:=by rw [show 8=6+2 by decide,pow_add,hnil,zero_mul]
  have hG (j:ℕ) (hj:j < N):(N:R)^4*G j=(N:R)^4*B R j:=by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      obtain _|j:=j
      · simp [G,g0,B,aperyZetaTwo]
      obtain _|j:=j
      · change (N:R)^4*mirror N u 1=_
        rw [g1]
        have b1:B R 1=3:=by norm_num [B,aperyZetaTwo,sum_range_succ]
        rw [b1]
        linear_combination 3*(N:R)^4*h1-5*(u 1)*hnil
      have hrec:=mirror_adjoint N u d hu hd (j+1) (by omega) hj
      have hb:=apery_rec (R:=R) (j+1)
      have hd':=hd (j+2) (by omega) hj
      have hprev:=ih j (by omega) (by omega)
      have hcur:=ih (j+1) (by omega) (by omega)
      change adjoint ((N:R)^4) G d (j+1) at hrec
      unfold adjoint at hrec
      simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at hrec hb
      rw [show j+2=j+1+1 by omega,Nat.cast_add,Nat.cast_add,Nat.cast_one] at hd'
      have hxy:IsUnit (((j:R)+1+1)^2):=isUnit_iff_exists_inv.mpr ⟨_,hd'⟩
      apply hxy.mul_left_inj.mp
      linear_combination (N:R)^4*(hrec-hb) + (11*((j:R)+1)*((j:R)+1+1)+3)*hcur +
        ((j:R)+1)^2*hprev +
        (G (j+1+1)*d (j+1+1)+2*G (j+1)*(d (j+1+1)+d (j+1))+4*G j*d (j+1))*hz8
  have htot:=finite_identity N hN ho u d hu0 hu hd
  rw [←htot,mul_sum,mul_sum]
  apply sum_congr rfl
  intro j hj
  have hj':=mem_range.mp hj
  have a:=hG j (by omega)
  have b:=hG (j+1) (by omega)
  unfold weighted
  simp only [Nat.add_sub_cancel]
  change _ = (N:R)^4 * ((-1:R)^j*(2*B R (j+1)-B R j)*(G (j+1)+2*G j)*d (j+1))
  linear_combination -((-1:R)^j)*(2*B R (j+1)-B R j)*d (j+1)*(b+2*a)
end A362728.HeightTwo.Terminating
namespace A362728.HeightTwo.Terminating
def primeWeight (e p i:ℕ):ZMod (p^e) :=
  weighted (B (ZMod (p^e))) (fun j => ((j:ZMod (p^e))⁻¹)^2) i
theorem signed_six {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) :
    (p:ZMod (p^6))^4*(∑ j ∈ range (p-1),primeWeight 6 p (j+1)) =
      (p:ZMod (p^6))^2*(B (ZMod (p^6)) p+2*B (ZMod (p^6)) (p-1)-5):=by
  let R:=ZMod (p^6)
  have pn:(p:R)^6=0:=by rw [←Nat.cast_pow,ZMod.natCast_self]
  have ni:IsNilpotent ((p:R)^2):=⟨3,by simpa only [←pow_mul] using pn⟩
  have uk (k:ℕ) (h0:0 < k) (hk:k < p):IsUnit (k:R) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 6)).mpr
      (Nat.not_dvd_of_pos_of_lt h0 hk)
  let v (k:ℕ):R:=(k:R)*((k:R)^2+(p:R)^2)
  let u (k:ℕ):R:=∏ j ∈ range k,(v (j+1))⁻¹
  apply nilpotent_identity p (by omega) (hp.odd_of_ne_two (by omega)) u _
    (by simp [u]) pn
  · intro k hk
    have w:=uk (k+1) (by omega) (by omega)
    have vunit:IsUnit (v (k+1)) :=
      w.mul (ni.isUnit_add_left_of_commute (w.pow 2) (Commute.all _ _))
    have hv:=ZMod.inv_mul_of_unit _ vunit
    have hv':u (k+1)*v (k+1)=u k:=by
      simp only [u,prod_range_succ,mul_assoc,hv,mul_one]
    simpa only [v,Nat.cast_add,Nat.cast_one,mul_assoc] using hv'
  · intro k hk hkp
    rw [←mul_pow,ZMod.mul_inv_of_unit _ (uk k hk hkp),one_pow]
end A362728.HeightTwo.Terminating
namespace A362728.HeightTwo.Terminating
namespace FilePrivate_heighttwo_structural_Terminating
end FilePrivate_heighttwo_structural_Terminating
open FilePrivate_heighttwo_structural_Terminating
def reduceSix (p:ℕ):ZMod (p^6) →+* ZMod (p^2) :=
  ZMod.castHom (pow_dvd_pow p (by decide:2 ≤ 6)) _
private theorem FilePrivate_heighttwo_structural_Terminating.division_four {p : ℕ} (hp : p.Prime) (z : ZMod (p^6))
    (hz:(p:ZMod (p^6))^4*z=0):reduceSix p z=0:=by
  have:NeZero (p^6):=⟨pow_ne_zero _ hp.ne_zero⟩
  have ha:p^6 ∣ p^4*z.val:=by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simpa only [Nat.cast_mul,Nat.cast_pow,ZMod.natCast_zmod_val] using hz
  have hb:p^4*p^2 ∣ p^4*z.val:=by calc
    p^4*p^2 = p^6:=by ring
    _ ∣ _:=ha
  have hh:=Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos 4) hb
  rw [←ZMod.natCast_zmod_val z,map_natCast,ZMod.natCast_eq_zero_iff]
  exact hh
theorem signed_residue {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) (z : ZMod (p^6))
    (hz:(p:ZMod (p^6))^2*(B (ZMod (p^6)) p+2*B (ZMod (p^6)) (p-1)-5) =
      (p:ZMod (p^6))^4*z) :
    (∑ j ∈ range (p-1),primeWeight 2 p (j+1)) = reduceSix p z:=by
  let f:=reduceSix p
  have hzero := division_four hp ((∑ j ∈ range (p-1), primeWeight 6 p (j+1))-z)
    (by rw [mul_sub,signed_six hp h7,hz,sub_self])
  rw [map_sub,sub_eq_zero,map_sum] at hzero
  rw [←hzero]
  refine sum_congr rfl fun j hj => ?_
  have hlt:=mem_range.mp hj
  have ku:IsUnit ((j+1:ℕ):ZMod (p^6)) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 6)).mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have inv:(((j+1:ℕ):ZMod (p^2))⁻¹) = f (((j+1:ℕ):ZMod (p^6))⁻¹):=by
    apply ZMod.inv_eq_of_mul_eq_one
    have h:=congrArg f (ZMod.mul_inv_of_unit _ ku)
    simpa only [map_mul,map_natCast,map_one] using h
  unfold primeWeight weighted B
  simp only [map_mul,map_sub,map_add,map_pow,map_neg,map_one,map_natCast,map_ofNat]
  rw [inv]
end A362728.HeightTwo.Terminating
namespace A362728.HeightTwo.Terminating
theorem signed_residue_integer {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) (z : ℤ)
    (hz:(p:ℤ)^4 ∣ B ℤ p+2*B ℤ (p-1)-5-(p:ℤ)^2*z) :
    (∑ j ∈ range (p-1),primeWeight 2 p (j+1)) = (z:ZMod (p^2)):=by
  obtain ⟨w,hw⟩:=hz
  let S:=ZMod (p^6)
  have hw':=congrArg (fun i:ℤ => (i:S)) hw
  dsimp only [S,B] at hw'
  push_cast at hw'
  have hnil:(p:S)^6=0:=by rw [←Nat.cast_pow,ZMod.natCast_self]
  have hz':(p:S)^2*(B S p+2*B S (p-1)-5)=(p:S)^4*(z:S):=by
    unfold B
    linear_combination (p:S)^2*hw'+(w:S)*hnil
  simpa only [map_intCast] using signed_residue hp h7 (z:S) hz'
end A362728.HeightTwo.Terminating
end
open Finset
namespace A727Res
def A208675 (k:ℕ):ℕ :=
  ∑ j ∈ Finset.range (k + 1),k.choose j * (k - 1).choose j * (k + j - 1).choose j
theorem five_coeff (q n : ℕ) :
    5 * (A208675 (n + 1):ZMod q) =
      (aperyZetaTwo (n + 1):ZMod q) + 2 * (aperyZetaTwo n:ZMod q):=by
  have h:=congrArg (fun z:ℤ => (z:ZMod q)) (OMA.SisterRank1.five_c n)
  rw [← apery_match,← apery_match,OMA.SisterRank1.cc_def] at h
  simp only [Int.cast_mul,Int.cast_add,Int.cast_ofNat,Int.cast_natCast] at h
  exact h
theorem choose_wrap (p n k : ℕ) (hp : p.Prime)
    (hn:n < p) (hk:k < p) (hwrap:p ≤ n + k) :
    ((n + k).choose k:ZMod p) = 0:=by
  rw [ZMod.natCast_eq_zero_iff]
  have h:=Nat.Prime.dvd_choose_add hp hk hn (by omega)
  rwa [add_comm k n] at h
theorem bend0 (p : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) :
    (aperyZetaTwo (p - 1):ZMod p) = 1:=by
  unfold aperyZetaTwo
  rw [Nat.cast_sum,sum_range_succ']
  rw [sum_eq_zero,zero_add]
  · simp
  · intro k hk
    have hk':=mem_range.mp hk
    rw [Nat.cast_mul,choose_wrap p (p - 1) (k + 1) hp (by omega) (by omega) (by omega),mul_zero]
theorem bend1 (p : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) :
    (aperyZetaTwo (p - 2):ZMod p) = -3:=by
  unfold aperyZetaTwo
  rw [Nat.cast_sum,show p - 2 + 1 = (p - 3) + 1 + 1 by omega,sum_range_succ',sum_range_succ']
  rw [sum_eq_zero,zero_add]
  · have h2:((p - 2:ℕ):ZMod p) = -2:=by
      rw [Nat.cast_sub (by omega:2 ≤ p),ZMod.natCast_self]; ring
    have h1:((p - 2 + 1:ℕ):ZMod p) = -1:=by
      rw [show p - 2 + 1 = p - 1 by omega,Nat.cast_sub (by omega:1 ≤ p),ZMod.natCast_self]; ring
    simp only [Nat.choose_zero_right,Nat.choose_one_right,zero_add,Nat.add_zero,Nat.cast_mul,
      Nat.cast_pow,Nat.cast_one,one_pow,mul_one]
    rw [h1,h2]
    ring
  · intro k hk
    have hk':=mem_range.mp hk
    rw [Nat.cast_mul,choose_wrap p (p - 2) (k + 1 + 1) hp (by omega) (by omega) (by omega),mul_zero]
theorem b_rec (p n : ℕ) :
    ((n:ZMod p) + 2)^2 * (aperyZetaTwo (n + 2):ZMod p) =
      (11 * ((n : ZMod p) + 1) ^ 2 + 11 * ((n : ZMod p) + 1) + 3) * (aperyZetaTwo (n + 1) : ZMod p) +
        ((n:ZMod p) + 1)^2 * (aperyZetaTwo n:ZMod p):=by
  have h:=congrArg (fun t:ℕ => (t:ZMod p)) (A362728.MidRec.apery_recurrence n)
  push_cast at h
  linear_combination h
theorem apery_reflect (p : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (n : ℕ) (hn : n < p) :
    (aperyZetaTwo (p - 1 - n):ZMod p) = (-1:ZMod p)^n * (aperyZetaTwo n:ZMod p):=by
  haveI:Fact p.Prime:=⟨hp⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | (_ | k)
    · rw [Nat.sub_zero,bend0 p hp hp7]; simp [aperyZetaTwo]
    · rw [show p - 1 - 1 = p - 2 by omega, bend1 p hp hp7]
      simp [aperyZetaTwo,sum_range_succ] <;> norm_num
    · have hk := ih k (by omega) (by omega)
      have hks:=ih (k + 1) (by omega) (by omega)
      let m:=p - 3 - k
      have hm:m + (k + 3) = p:=by dsimp [m]; omega
      have hmcast:(m:ZMod p) = -((k:ZMod p) + 3):=by
        have h:=congrArg (fun n:ℕ => (n:ZMod p)) hm
        push_cast at h
        rw [ZMod.natCast_self] at h
        linear_combination h
      have h0:=b_rec p m
      have h1:=b_rec p k
      rw [hmcast,show m + 2 = p - 1 - k by dsimp [m]; omega,
        show m + 1 = p - 1 - (k + 1) by dsimp [m]; omega,hk,hks] at h0
      have hsign : ((-1 : ZMod p) ^ k) * ((k : ZMod p) + 1) ^ 2 * (aperyZetaTwo k : ZMod p) -
          (-1 : ZMod p) ^ k *
            (11 * ((k:ZMod p) + 1)^2 + 11 * ((k:ZMod p) + 1) + 3) *
            (-(aperyZetaTwo (k + 1):ZMod p)) =
          ((k:ZMod p) + 2)^2 * (aperyZetaTwo m:ZMod p):=by
        rw [pow_succ] at h0
        linear_combination h0
      have hne:((k:ZMod p) + 2)^2 ≠ 0:=by
        apply pow_ne_zero
        intro h
        have hd:=(ZMod.natCast_eq_zero_iff (k + 2) p).mp (by push_cast; exact h)
        exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hd
      apply mul_left_cancel₀ hne
      rw [show p - 1 - (k + 2) = m by dsimp [m]; omega,← hsign,pow_add]
      norm_num
      linear_combination -((-1:ZMod p)^k) * h1
theorem endpoint_dvd (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) :
    (p:ℤ)^3 ∣ (aperyZetaTwo p:ℤ) + 2 * (aperyZetaTwo (p - 1):ℤ) - 5:=by
  have hs:=OMA.SisterSeed.seed_full p hp 1 1 (by decide) (by decide)
  simp only [if_pos h7,Nat.mul_one,pow_one,Nat.sub_self,pow_zero,one_mul] at hs
  have h5:=OMA.SisterRank1.five_c (p - 1)
  rw [show p - 1 + 1 = p by omega,← apery_match,← apery_match,OMA.SisterRank1.cc_def] at h5
  have hc1:((∑ j ∈ range (1 + 1),(1:ℕ).choose j * (1 - 1).choose j * (1 + j - 1).choose j:ℕ):ℤ) = 1:=by
    decide
  rw [hc1] at hs
  obtain ⟨w,hw⟩:=hs
  exact ⟨5 * w,by linear_combination -h5 + 5 * hw⟩
private def reduceToPrime (p:ℕ):ZMod (p^2) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (by decide:2 ≠ 0)) (ZMod p)
theorem weight_bridge (p s : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p)
    (hs:0 < s) (hsp:s < p) :
    25 * (((A208675 s * A208675 (p - s):ℕ):ZMod p) * ((s:ZMod p)^2)⁻¹) =
      -reduceToPrime p (A362728.HeightTwo.Terminating.primeWeight 2 p s):=by
  let ψ:=reduceToPrime p
  change _ = -ψ _
  haveI:Fact p.Prime:=⟨hp⟩
  have u:IsUnit (s:ZMod (p^2)) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 2)).mpr
      (Nat.not_dvd_of_pos_of_lt hs hsp)
  have hinv:(s:ZMod p)⁻¹ = ψ ((s:ZMod (p^2))⁻¹):=by
    apply ZMod.inv_eq_of_mul_eq_one
    simpa only [map_mul, map_natCast, map_one] using
      congrArg ψ (ZMod.mul_inv_of_unit _ u)
  have hr0:=apery_reflect p hp hp7 (s - 1) (by omega)
  have hr1:=apery_reflect p hp hp7 s hsp
  rw [show p - 1 - (s - 1) = p - s by omega] at hr0
  rw [show p - 1 - s = p - s - 1 by omega] at hr1
  have hpows:(-1:ZMod p)^s = -((-1:ZMod p)^(s - 1)):=by
    conv_lhs => rw [show s = (s - 1) + 1 by omega]
    rw [pow_succ,mul_neg_one]
  rw [hpows] at hr1
  have e1:=five_coeff p (s - 1)
  have e2:=five_coeff p (p - s - 1)
  rw [show s - 1 + 1 = s by omega] at e1
  rw [show p - s - 1 + 1 = p - s by omega] at e2
  unfold A362728.HeightTwo.Terminating.primeWeight A362728.HeightTwo.Terminating.weighted
    A362728.HeightTwo.Terminating.B
  simp only [map_mul,map_sub,map_add,map_pow,map_neg,map_one,map_natCast,map_ofNat,
    ← hinv,inv_pow]
  rw [Nat.cast_mul]
  have key:(25:ZMod p) * ((A208675 s:ZMod p) * (A208675 (p - s):ZMod p)) =
      ((aperyZetaTwo s : ZMod p) + 2 * (aperyZetaTwo (s - 1) : ZMod p)) *
        ((aperyZetaTwo (p - s):ZMod p) + 2 * (aperyZetaTwo (p - s - 1):ZMod p)):=by
    rw [← e1,← e2]; ring
  rw [show (25:ZMod p) * ((A208675 s:ZMod p) * (A208675 (p - s):ZMod p) * ((s:ZMod p)^2)⁻¹) =
      (25:ZMod p) * ((A208675 s:ZMod p) * (A208675 (p - s):ZMod p)) * ((s:ZMod p)^2)⁻¹ by ring,
    key,hr0,hr1]
  ring
theorem residue (p : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) :
    (∑ s ∈ Finset.Ico 1 p,((A208675 s * A208675 (p - s):ℕ):ZMod p) * ((s:ZMod p)^2)⁻¹) = 0:=by
  haveI:Fact p.Prime:=⟨hp⟩
  obtain ⟨w,hw⟩:=endpoint_dvd p hp hp7
  have hd : (p : ℤ) ^ 4 ∣ (aperyZetaTwo p : ℤ) + 2 * (aperyZetaTwo (p - 1) : ℤ) - 5 -
      (p:ℤ)^2 * ((p:ℤ) * w):=by
    rw [hw]
    have h:(p:ℤ)^3 * w - (p:ℤ)^2 * ((p:ℤ) * w) = 0:=by ring
    rw [h]
    exact dvd_zero _
  have hs:=A362728.HeightTwo.Terminating.signed_residue_integer hp hp7 ((p:ℤ) * w) hd
  let φ:=reduceToPrime p
  have hzero:(∑ j ∈ range (p - 1),φ (A362728.HeightTwo.Terminating.primeWeight 2 p (j + 1))) = 0:=by
    have hh:=congrArg φ hs
    simpa only [map_sum,map_intCast,map_mul,map_natCast,Int.cast_mul,Int.cast_natCast,
      ZMod.natCast_self,zero_mul] using hh
  have h5:(5:ZMod p) ≠ 0:=by
    intro hz
    have hd5:=(ZMod.natCast_eq_zero_iff 5 p).mp (show ((5:ℕ):ZMod p) = 0 from hz)
    exact Nat.not_dvd_of_pos_of_lt (by decide:0 < 5) (by omega:5 < p) hd5
  have h25:(25:ZMod p) ≠ 0:=by
    rw [show (25:ZMod p) = 5 * 5 by norm_num]
    exact mul_ne_zero h5 h5
  have hc:∀ j ∈ range (p - 1),
      25 * (((A208675 (1 + j) * A208675 (p - (1 + j)):ℕ):ZMod p) * (((1 + j:ℕ):ZMod p)^2)⁻¹) =
        -φ (A362728.HeightTwo.Terminating.primeWeight 2 p (j + 1)):=by
    intro j hj
    rw [add_comm 1 j]
    exact weight_bridge p (j + 1) hp hp7 (by omega) (by have:=mem_range.mp hj; omega)
  apply (mul_eq_zero.mp _).resolve_left h25
  rw [mul_sum,sum_Ico_eq_sum_range,sum_congr rfl hc,sum_neg_distrib,hzero,neg_zero]
end A727Res
namespace SisterSteps.AltA208675
open Finset
end SisterSteps.AltA208675
theorem A727asm.h2:OMA.R_oeis_a362727_R1.H2:=by
  intro p hp hp7
  rw [← A727Res.residue p hp hp7]
  apply Finset.sum_congr rfl
  intro s hs
  have hs':=Finset.mem_Ico.mp hs
  rw [SisterSteps.AltA208675.alt_eq_A208675 s (by omega),
    SisterSteps.AltA208675.alt_eq_A208675 (p - s) (by omega)]
  simp only [A727Res.A208675]
  push_cast
  ring
open Finset
namespace A727Res
end A727Res
open A727Res
/- moment.Interior -/
section
open Finset
namespace A362728.Deform
namespace FilePrivate_moment_Interior
end FilePrivate_moment_Interior
open FilePrivate_moment_Interior
variable {R:Type*} [CommRing R]
end A362728.Deform
end
/- finitefield.MidRec -/
section
open Finset
namespace A362728.MidRec
namespace FilePrivate_finitefield_MidRec
end FilePrivate_finitefield_MidRec
open FilePrivate_finitefield_MidRec
end A362728.MidRec
end
/- heighttwo.structural.Terminating -/
section
open Finset
namespace A362728.HeightTwo.Terminating
namespace FilePrivate_heighttwo_structural_Terminating
end FilePrivate_heighttwo_structural_Terminating
open FilePrivate_heighttwo_structural_Terminating
variable {R:Type*} [CommRing R]
end A362728.HeightTwo.Terminating
namespace A362728.HeightTwo.Terminating
end A362728.HeightTwo.Terminating
namespace A362728.HeightTwo.Terminating
namespace FilePrivate_heighttwo_structural_Terminating
end FilePrivate_heighttwo_structural_Terminating
open FilePrivate_heighttwo_structural_Terminating
end A362728.HeightTwo.Terminating
namespace A362728.HeightTwo.Terminating
end A362728.HeightTwo.Terminating
end
namespace A726Core
open Finset
theorem unit_shift {R : Type*} [CommRing R] (a c : R) (ha : IsUnit a) (hc : c ^ 2 = 0) :
    IsUnit (a - c):=by
  obtain ⟨v,hv⟩:=ha.exists_right_inv
  exact IsUnit.of_mul_eq_one ((a + c) * v ^ 2)
    (by linear_combination (a * v + 1) * hv - v^2 * hc)
theorem pair_zero {R : Type*} [CommRing R] (p : ℕ) (g : ℕ → R) (h2 : IsUnit (2 : R))
    (h:∀ s ∈ Ico 1 p,g (p - s) = -g s):∑ s ∈ Ico 1 p,g s = 0:=by
  have hr:∑ s ∈ Ico 1 p,g (p - s) = ∑ s ∈ Ico 1 p,g s:=by
    have h0:=Finset.sum_Ico_reflect g 1 (show p ≤ p + 1 by omega)
    simpa using h0
  have h3:∑ s ∈ Ico 1 p,g (p - s) = -∑ s ∈ Ico 1 p,g s:=by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl h
  have h4:(2:R) * ∑ s ∈ Ico 1 p,g s = 0:=by linear_combination h3 - hr
  exact (h2.mul_right_eq_zero).mp h4
theorem alg_base1 {R : Type*} [CommRing R] (P x g t : R) (hP : P ^ 2 = 0) (hx : x = P - 2)
    (e1:(x + 2)^2 * 3 = (11 * (x + 1)^2 + 11 * (x + 1) + 3) * 1 + (x + 1)^2 * g)
    (e2:(x + 1 + 2)^2 * t =
      (11 * (x + 1 + 1)^2 + 11 * (x + 1 + 1) + 3) * 3 + (x + 1 + 1)^2 * 1) :
    3 * -1 * g + t - 6 * 3 = 0:=by
  subst hx
  grind
theorem alg_base2 {R : Type*} [CommRing R] (P x t v z w : R) (hP : P ^ 2 = 0) (hx : x = P - 2)
    (hv:v = 3)
    (e2:(x + 1 + 2)^2 * t =
      (11 * (x + 1 + 1)^2 + 11 * (x + 1 + 1) + 3) * 3 + (x + 1 + 1)^2 * 1)
    (e4:(P + x + 2)^2 * z =
      (11 * (P + x + 1)^2 + 11 * (P + x + 1) + 3) * v + (P + x + 1)^2 * w) :
    -1 * w + 2 * t - 9 * 3 = 0:=by
  subst hx hv
  grind
theorem alg_step1 {R : Type*} [CommRing R] (P x y s bm bm1 bm2 B0 B1 B2 b0 b1 b2 : R)
    (hP:P^2 = 0) (hy:y = P - x - 3)
    (hm:(y + 2)^2 * bm2 = (11 * (y + 1)^2 + 11 * (y + 1) + 3) * bm1 + (y + 1)^2 * bm)
    (hβ:(P + x + 2)^2 * B2 =
      (11 * (P + x + 1)^2 + 11 * (P + x + 1) + 3) * B1 + (P + x + 1)^2 * B0)
    (hb:(x + 2)^2 * b2 = (11 * (x + 1)^2 + 11 * (x + 1) + 3) * b1 + (x + 1)^2 * b0)
    (L0:P * B0 = 3 * P * b0) (L1:P * B1 = 3 * P * b1) (L2:P * B2 = 3 * P * b2)
    (X0:3 * s * bm2 + B0 - 6 * b0 = 0) (X1:3 * -s * bm1 + B1 - 6 * b1 = 0) :
    (x + 2 - P)^2 * (3 * s * bm + B2 - 6 * b2) = 0:=by
  subst hy
  linear_combination (-3 * s) * hm + hβ - 6 * hb - 4 * (x + 2) * L2 + 22 * (2 * x + 3) * L1 +
    4 * (x + 1) * L0 + (11 * (x + 1 - P)^2 + 11 * (x + 1 - P) + 3) * X1 + (x + 1 - P)^2 * X0 +
    (-6 * b2 + 66 * b1 + 6 * b0) * hP
theorem alg_step2 {R : Type*} [CommRing R] (P x y s vm vm1 vm2 B0 B1 B2 b0 b1 b2 : R)
    (hP:P^2 = 0) (hy:y = P - x - 3)
    (hm:(P + y + 2)^2 * vm2 =
      (11 * (P + y + 1)^2 + 11 * (P + y + 1) + 3) * vm1 + (P + y + 1)^2 * vm)
    (hβ:(P + x + 2)^2 * B2 =
      (11 * (P + x + 1)^2 + 11 * (P + x + 1) + 3) * B1 + (P + x + 1)^2 * B0)
    (hb:(x + 2)^2 * b2 = (11 * (x + 1)^2 + 11 * (x + 1) + 3) * b1 + (x + 1)^2 * b0)
    (L0:P * B0 = 3 * P * b0) (L1:P * B1 = 3 * P * b1) (L2:P * B2 = 3 * P * b2)
    (Y0:s * vm2 + 2 * B0 - 9 * b0 = 0) (Y1:-s * vm1 + 2 * B1 - 9 * b1 = 0) :
    (x + 2 - 2 * P)^2 * (s * vm + 2 * B2 - 9 * b2) = 0:=by
  subst hy
  linear_combination (-s) * hm + 2 * hβ - 9 * hb - 12 * (x + 2) * L2 + 66 * (2 * x + 3) * L1 +
    12 * (x + 1) * L0 + (11 * (x + 1 - 2 * P)^2 + 11 * (x + 1 - 2 * P) + 3) * Y1 +
    (x + 1 - 2 * P)^2 * Y0 +
    (6 * B2 - 36 * b2 - 66 * B1 + 396 * b1 - 6 * B0 + 36 * b0) * hP
theorem alg_refl {R : Type*} [CommRing R] (P s fm fn Fn Fm gn gm : R)
    (hs:s^2 = 1) (a:3 * s * fm + Fn - 6 * fn = 0) (b:s * Fm + 2 * Fn - 9 * fn = 0)
    (c:Fn = 3 * fn + P * gn) (d:Fm = 3 * fm + P * gm) :
    3 * fm = s * (3 * fn - P * gn) ∧ P * gm = -s * (P * gn):=by
  subst c d
  constructor <;> grind
theorem alg_v {R : Type*} [CommRing R] (P a u v : R) (hP : P ^ 2 = 0) (h1 : a * u = 1)
    (h2:(P - a) * v = 1):v = -u * (1 + P * u):=by
  grind
theorem alg_T {R : Type*} [CommRing R] (P e a1 a0 c1 c0 g1 g0 A1 A0 u v : R) (hP : P ^ 2 = 0)
    (r1:3 * c1 = e * (3 * a0 - P * g0)) (r3:3 * c0 = -e * (3 * a1 - P * g1))
    (hv:v = -u * (1 + P * u)) (d1:A1 = 3 * a1 + P * g1) (d0:A0 = 3 * a0 + P * g0) :
    27 * (10 * (c1 + 2 * c0) * (6 * (a1 + 2 * a0) - (A1 + 2 * A0) + 3 * P * (a1 + 2 * a0) * u) *
        (u * v)) =
      810 * (e * (2 * a1 - a0) * (a1 + 2 * a0) * u ^ 2) +
        30 * (9 * -e * P * ((2 * a1 - a0) * (g1 + 2 * g0) + (a1 + 2 * a0) * (2 * g1 - g0)) * u^2) -
        180 * (9 * P * -e * (a1 + 2 * a0) * (2 * a1 - a0) * u^3):=by
  grind
theorem alg_G {R : Type*} [CommRing R] (P e a1 a0 c1 c0 g1 g0 k1 k0 u v : R) (hP : P ^ 2 = 0)
    (he:e^2 = 1)
    (r1:3 * c1 = e * (3 * a0 - P * g0)) (r2:P * k1 = -e * (P * g0))
    (r3:3 * c0 = -e * (3 * a1 - P * g1)) (r4:P * k0 = e * (P * g1))
    (hv:v = -u * (1 + P * u)) :
    9 * e * P * ((2 * c1 - c0) * (k1 + 2 * k0) + (c1 + 2 * c0) * (2 * k1 - k0)) * v^2 =
      -(9 * -e * P * ((2 * a1 - a0) * (g1 + 2 * g0) + (a1 + 2 * a0) * (2 * g1 - g0)) * u^2):=by
  have h1:3 * (2 * c1 - c0) = e * (3 * (a1 + 2 * a0) - P * (g1 + 2 * g0)):=by
    linear_combination 2 * r1 - r3
  have h2:P * (k1 + 2 * k0) = e * P * (2 * g1 - g0):=by linear_combination r2 + 2 * r4
  have h3:3 * (c1 + 2 * c0) = e * (-3 * (2 * a1 - a0) + P * (2 * g1 - g0)):=by
    linear_combination r1 + 2 * r3
  have h4:P * (2 * k1 - k0) = -e * P * (g1 + 2 * g0):=by linear_combination 2 * r2 - r4
  subst hv
  linear_combination (3 * e * (-u * (1 + P * u)) ^ 2 * (P * (k1 + 2 * k0))) * h1 +
    (3 * e * (-u * (1 + P * u))^2 * (e * (3 * (a1 + 2 * a0) - P * (g1 + 2 * g0)))) * h2 +
    (3 * e * (-u * (1 + P * u))^2 * (P * (2 * k1 - k0))) * h3 +
    (3 * e * (-u * (1 + P * u))^2 * (e * (-3 * (2 * a1 - a0) + P * (2 * g1 - g0)))) * h4 +
    (9 * e * P * ((2 * a1 - a0) * (g1 + 2 * g0) + (a1 + 2 * a0) * (2 * g1 - g0)) * u^2) * he +
    (9 * e ^ 3 * ((2 * a1 - a0) * (g1 + 2 * g0) + (a1 + 2 * a0) * (2 * g1 - g0)) * u ^ 2 *
        (2 * u + P * u^2) -
      6 * e^3 * u^2 * (1 + P * u)^2 * ((g1 + 2 * g0) * (2 * g1 - g0))) * hP
theorem alg_K {R : Type*} [CommRing R] (P e a1 a0 c1 c0 g1 g0 u v : R) (hP : P ^ 2 = 0)
    (he:e^2 = 1)
    (r1:3 * c1 = e * (3 * a0 - P * g0)) (r3:3 * c0 = -e * (3 * a1 - P * g1))
    (hv:v = -u * (1 + P * u)) :
    9 * P * e * (c1 + 2 * c0) * (2 * c1 - c0) * v^3 =
      -(9 * P * -e * (a1 + 2 * a0) * (2 * a1 - a0) * u^3):=by
  grind
theorem r1 {R : Type*} [CommRing R] (p : ℕ) (f : ℕ → R) (hP : (p : R) ^ 2 = 0)
    (hrec:∀ n:ℕ,((n:R) + 2)^2 * f (n + 2) =
      (11 * ((n:R) + 1)^2 + 11 * ((n:R) + 1) + 3) * f (n + 1) + ((n:R) + 1)^2 * f n)
    (hluc:∀ s,s < p → (p:R) * f (p + s) = 3 * (p:R) * f s)
    (hun:∀ k:ℕ,0 < k → k < p → IsUnit (k:R))
    (hf0:f 0 = 1) (hf1:f 1 = 3) (hfp:f p = 3) (hfm:∀ m,m + 1 = p → f m = 1) :
    ∀ n m,n + m + 1 = p → 3 * (-1:R)^n * f m + f (p + n) - 6 * f n = 0:=by
  intro n
  induction n using Nat.twoStepInduction with
  | zero =>
    intro m hm
    rw [hfm m (by omega),hf0,pow_zero,Nat.add_zero,hfp]
    norm_num
  | one =>
    intro m hm
    have e1:=hrec m
    have e2:=hrec (m + 1)
    have hx:(m:R) = (p:R) - 2:=by
      have h0:((1 + m + 1:ℕ):R) = (p:R):=by rw [hm]
      push_cast at h0
      linear_combination h0
    rw [show m + 2 = p by omega,hfm (m + 1) (by omega),hfp] at e1
    rw [show m + 1 + 2 = p + 1 by omega,show m + 1 + 1 = p by omega,hfm (m + 1) (by omega),
      hfp] at e2
    push_cast at e2
    rw [hf1,pow_one]
    exact alg_base1 (p : R) (m : R) (f m) (f (p + 1)) hP hx (by linear_combination e1)
      (by linear_combination e2)
  | more n ih0 ih1 =>
    intro m hm
    have X0:=ih0 (m + 2) (by omega)
    have X1:=ih1 (m + 1) (by omega)
    have hy:(m:R) = (p:R) - (n:R) - 3:=by
      have h0:((n + 2 + m + 1:ℕ):R) = (p:R):=by rw [hm]
      push_cast at h0
      linear_combination h0
    have e1:=hrec m
    have e2:=hrec (p + n)
    rw [Nat.add_assoc p n 2,Nat.add_assoc p n 1] at e2
    push_cast at e2
    have e3:=hrec n
    have L0:=hluc n (by omega)
    have L1:=hluc (n + 1) (by omega)
    have L2:=hluc (n + 2) (by omega)
    have hs1:(-1:R)^(n + 1) = -(-1)^n:=by rw [pow_succ]; ring
    have hs2:(-1:R)^(n + 2) = (-1)^n:=by rw [pow_add]; norm_num
    rw [hs1] at X1
    rw [hs2]
    have hunit:IsUnit (((n:R) + 2 - (p:R))^2):=by
      have h:=hun (n + 2) (by omega) (by omega)
      push_cast at h
      exact (unit_shift _ _ h hP).pow 2
    apply (hunit.mul_right_eq_zero).mp
    exact alg_step1 (p : R) (n : R) (m : R) ((-1) ^ n) (f m) (f (m + 1)) (f (m + 2)) (f (p + n))
      (f (p + (n + 1))) (f (p + (n + 2))) (f n) (f (n + 1)) (f (n + 2)) hP hy
      (by linear_combination e1) (by linear_combination e2) (by linear_combination e3) L0 L1 L2
      (by linear_combination X0) (by linear_combination X1)
theorem r2 {R : Type*} [CommRing R] (p : ℕ) (f : ℕ → R) (hP : (p : R) ^ 2 = 0)
    (hrec:∀ n:ℕ,((n:R) + 2)^2 * f (n + 2) =
      (11 * ((n:R) + 1)^2 + 11 * ((n:R) + 1) + 3) * f (n + 1) + ((n:R) + 1)^2 * f n)
    (hluc:∀ s,s < p → (p:R) * f (p + s) = 3 * (p:R) * f s)
    (hun:∀ k:ℕ,0 < k → k < p → IsUnit (k:R))
    (hf0:f 0 = 1) (hf1:f 1 = 3) (hfp:f p = 3) (hfm:∀ m,m + 1 = p → f m = 1) (hsgn:(-1:R)^p = -1) :
    ∀ n m,n + m + 1 = p → (-1:R)^n * f (p + m) + 2 * f (p + n) - 9 * f n = 0:=by
  have hr1:=r1 p f hP hrec hluc hun hf0 hf1 hfp hfm
  intro n
  induction n using Nat.twoStepInduction with
  | zero =>
    intro m hm
    have h1:=hr1 m 0 (by omega)
    have hsm:(-1:R)^m = 1:=by
      have h:=hsgn
      rw [show p = m + 1 by omega,pow_succ] at h
      linear_combination -h
    rw [hsm,hf0,hfm m (by omega)] at h1
    rw [pow_zero,Nat.add_zero,hfp,hf0]
    linear_combination h1
  | one =>
    intro m hm
    have h1:=hr1 (m + 1) 0 (by omega)
    have hsm:(-1:R)^(m + 1) = 1:=by
      have h:=hsgn
      rw [show p = m + 1 + 1 by omega,pow_succ] at h
      linear_combination -h
    rw [hsm,hf0,hfm (m + 1) (by omega)] at h1
    have e2:=hrec (m + 1)
    have e4:=hrec (p + m)
    have hx:(m:R) = (p:R) - 2:=by
      have h0:((1 + m + 1:ℕ):R) = (p:R):=by rw [hm]
      push_cast at h0
      linear_combination h0
    rw [show m + 1 + 2 = p + 1 by omega,show m + 1 + 1 = p by omega,hfm (m + 1) (by omega),
      hfp] at e2
    push_cast at e2
    rw [Nat.add_assoc p m 2,Nat.add_assoc p m 1] at e4
    push_cast at e4
    rw [hf1,pow_one]
    exact alg_base2 (p : R) (m : R) (f (p + 1)) (f (p + (m + 1))) (f (p + (m + 2))) (f (p + m)) hP hx
      (by linear_combination h1) (by linear_combination e2) (by linear_combination e4)
  | more n ih0 ih1 =>
    intro m hm
    have Y0:=ih0 (m + 2) (by omega)
    have Y1:=ih1 (m + 1) (by omega)
    have hy:(m:R) = (p:R) - (n:R) - 3:=by
      have h0:((n + 2 + m + 1:ℕ):R) = (p:R):=by rw [hm]
      push_cast at h0
      linear_combination h0
    have e1:=hrec (p + m)
    rw [Nat.add_assoc p m 2,Nat.add_assoc p m 1] at e1
    push_cast at e1
    have e2:=hrec (p + n)
    rw [Nat.add_assoc p n 2,Nat.add_assoc p n 1] at e2
    push_cast at e2
    have e3:=hrec n
    have L0:=hluc n (by omega)
    have L1:=hluc (n + 1) (by omega)
    have L2:=hluc (n + 2) (by omega)
    have hs1:(-1:R)^(n + 1) = -(-1)^n:=by rw [pow_succ]; ring
    have hs2:(-1:R)^(n + 2) = (-1)^n:=by rw [pow_add]; norm_num
    rw [hs1] at Y1
    rw [hs2]
    have hunit:IsUnit (((n:R) + 2 - 2 * (p:R))^2):=by
      have h:=hun (n + 2) (by omega) (by omega)
      push_cast at h
      exact (unit_shift _ _ h (by linear_combination 4 * hP)).pow 2
    apply (hunit.mul_right_eq_zero).mp
    exact alg_step2 (p : R) (n : R) (m : R) ((-1) ^ n) (f (p + m)) (f (p + (m + 1)))
      (f (p + (m + 2))) (f (p + n)) (f (p + (n + 1))) (f (p + (n + 2))) (f n) (f (n + 1))
      (f (n + 2)) hP hy
      (by linear_combination e1) (by linear_combination e2) (by linear_combination e3) L0 L1 L2
      (by linear_combination Y0) (by linear_combination Y1)
theorem refl_abs {R : Type*} [CommRing R] (p : ℕ) (f g : ℕ → R) (hP : (p : R) ^ 2 = 0)
    (hrec:∀ n:ℕ,((n:R) + 2)^2 * f (n + 2) =
      (11 * ((n:R) + 1)^2 + 11 * ((n:R) + 1) + 3) * f (n + 1) + ((n:R) + 1)^2 * f n)
    (hlucg:∀ s,s < p → f (p + s) = 3 * f s + (p:R) * g s)
    (hun:∀ k:ℕ,0 < k → k < p → IsUnit (k:R))
    (hf0:f 0 = 1) (hf1:f 1 = 3) (hfp:f p = 3) (hfm:∀ m,m + 1 = p → f m = 1) (hsgn:(-1:R)^p = -1) :
    ∀ n m, n + m + 1 = p → 3 * f m = (-1 : R) ^ n * (3 * f n - (p : R) * g n) ∧
      (p:R) * g m = -(-1:R)^n * ((p:R) * g n):=by
  have hluc:∀ s,s < p → (p:R) * f (p + s) = 3 * (p:R) * f s:=by
    intro s hs
    rw [hlucg s hs]
    linear_combination g s * hP
  have h1:=r1 p f hP hrec hluc hun hf0 hf1 hfp hfm
  have h2:=r2 p f hP hrec hluc hun hf0 hf1 hfp hfm hsgn
  intro n m h
  have hs:((-1:R)^n)^2 = 1:=by
    rw [← pow_mul,mul_comm,pow_mul]
    norm_num
  exact alg_refl (p : R) ((-1) ^ n) (f m) (f n) (f (p + n)) (f (p + m)) (g n) (g m) hs
    (h1 n m h) (h2 n m h) (hlucg n (by omega)) (hlucg m (by omega))
theorem core_abs {R : Type*} [CommRing R] (p : ℕ) (f g u : ℕ → R) (hP : (p : R) ^ 2 = 0)
    (hrec:∀ n:ℕ,((n:R) + 2)^2 * f (n + 2) =
      (11 * ((n:R) + 1)^2 + 11 * ((n:R) + 1) + 3) * f (n + 1) + ((n:R) + 1)^2 * f n)
    (hlucg:∀ s,s < p → f (p + s) = 3 * f s + (p:R) * g s)
    (hu:∀ k:ℕ,0 < k → k < p → (k:R) * u k = 1)
    (hf0:f 0 = 1) (hf1:f 1 = 3) (hfp:f p = 3) (hfm:∀ m,m + 1 = p → f m = 1) (hsgn:(-1:R)^p = -1) (h2:IsUnit (2:R)) :
    27 * ∑ s ∈ Ico 1 p,10 * (f (p - s) + 2 * f (p - s - 1)) * (6 * (f s + 2 * f (s - 1)) - (f (p + s) + 2 * f (p + s - 1)) + 3 * (p:R) * (f s + 2 * f (s - 1)) * u s) * (u s * u (p - s)) =
      810 * ∑ s ∈ Ico 1 p,(-1:R)^(s - 1) * (2 * f s - f (s - 1)) * (f s + 2 * f (s - 1)) * u s^2:=by
  have hun:∀ k:ℕ,0 < k → k < p → IsUnit (k:R) :=
    fun k h1 h2 => IsUnit.of_mul_eq_one _ (hu k h1 h2)
  have hR:=refl_abs p f g hP hrec hlucg hun hf0 hf1 hfp hfm hsgn
  have loc:∀ s ∈ Ico 1 p,∃ t m:ℕ,s = t + 1 ∧ p - s = m + 1 ∧ p = t + 1 + (m + 1):=by
    intro s hs
    obtain ⟨h1,h2⟩:=mem_Ico.mp hs
    exact ⟨s - 1,p - s - 1,by omega,by omega,by omega⟩
  have facts : ∀ t m : ℕ, p = t + 1 + (m + 1) →
      3 * f (m + 1) = (-1:R)^t * (3 * f t - (p:R) * g t) ∧
      (p:R) * g (m + 1) = -(-1:R)^t * ((p:R) * g t) ∧
      3 * f m = -(-1:R)^t * (3 * f (t + 1) - (p:R) * g (t + 1)) ∧
      (p:R) * g m = (-1:R)^t * ((p:R) * g (t + 1)) ∧
      u (m + 1) = -u (t + 1) * (1 + (p:R) * u (t + 1)) ∧
      (-1:R)^(m + 1) = (-1)^t ∧ ((-1:R)^t)^2 = 1 ∧ (-1:R)^(t + 1) = -(-1)^t:=by
    intro t m hpm
    have ra:=hR t (m + 1) (by omega)
    have rb:=hR (t + 1) m (by omega)
    have hs1:(-1:R)^(t + 1) = -(-1)^t:=by rw [pow_succ]; ring
    rw [hs1] at rb
    have he:((-1:R)^t)^2 = 1:=by
      rw [← pow_mul,mul_comm,pow_mul]
      norm_num
    have hee:(-1:R)^(m + 1) = (-1)^t:=by
      have h:=hsgn
      rw [hpm,pow_add,hs1] at h
      linear_combination (-(-1:R)^t) * h - (-1:R)^(m + 1) * he
    have hua:=hu (t + 1) (by omega) (by omega)
    have hub:=hu (m + 1) (by omega) (by omega)
    have hcast:((m + 1:ℕ):R) = (p:R) - ((t + 1:ℕ):R):=by
      have h0:((p:ℕ):R) = ((t + 1 + (m + 1):ℕ):R):=by rw [← hpm]
      rw [Nat.cast_add] at h0
      linear_combination -h0
    rw [hcast] at hub
    have hv:=alg_v (p:R) ((t + 1:ℕ):R) (u (t + 1)) (u (m + 1)) hP hua hub
    exact ⟨ra.1,ra.2,rb.1,by linear_combination rb.2,hv,hee,he,hs1⟩
  have hG:∑ s ∈ Ico 1 p,9 * (-1:R)^s * (p:R) * ((2 * f s - f (s - 1)) * (g s + 2 * g (s - 1)) + (f s + 2 * f (s - 1)) * (2 * g s - g (s - 1))) * u s^2 = 0:=by
    apply pair_zero p (fun s => 9 * (-1:R)^s * (p:R) * ((2 * f s - f (s - 1)) * (g s + 2 * g (s - 1)) + (f s + 2 * f (s - 1)) * (2 * g s - g (s - 1))) * u s^2) h2
    intro s hs
    obtain ⟨t,m,rfl,e2,e3⟩:=loc s hs
    obtain ⟨r1,r2,r3,r4,hv,hee,he,hs1⟩:=facts t m e3
    rw [e2]
    simp only [Nat.add_sub_cancel]
    rw [hee,hs1]
    exact alg_G (p : R) ((-1) ^ t) (f (t + 1)) (f t) (f (m + 1)) (f m) (g (t + 1)) (g t) (g (m + 1))
      (g m) (u (t + 1)) (u (m + 1)) hP he r1 r2 r3 r4 hv
  have hK:∑ s ∈ Ico 1 p,9 * (p:R) * (-1:R)^s * (f s + 2 * f (s - 1)) * (2 * f s - f (s - 1)) * u s^3 = 0:=by
    apply pair_zero p (fun s => 9 * (p:R) * (-1:R)^s * (f s + 2 * f (s - 1)) * (2 * f s - f (s - 1)) * u s^3) h2
    intro s hs
    obtain ⟨t,m,rfl,e2,e3⟩:=loc s hs
    obtain ⟨r1,r2,r3,r4,hv,hee,he,hs1⟩:=facts t m e3
    rw [e2]
    simp only [Nat.add_sub_cancel]
    rw [hee,hs1]
    exact alg_K (p : R) ((-1) ^ t) (f (t + 1)) (f t) (f (m + 1)) (f m) (g (t + 1)) (g t)
      (u (t + 1)) (u (m + 1)) hP he r1 r3 hv
  have hT:∀ s ∈ Ico 1 p,27 * (10 * (f (p - s) + 2 * f (p - s - 1)) * (6 * (f s + 2 * f (s - 1)) - (f (p + s) + 2 * f (p + s - 1)) + 3 * (p:R) * (f s + 2 * f (s - 1)) * u s) * (u s * u (p - s))) =
      810 * ((-1:R)^(s - 1) * (2 * f s - f (s - 1)) * (f s + 2 * f (s - 1)) * u s^2) + 30 * (9 * (-1:R)^s * (p:R) * ((2 * f s - f (s - 1)) * (g s + 2 * g (s - 1)) + (f s + 2 * f (s - 1)) * (2 * g s - g (s - 1))) * u s^2) - 180 * (9 * (p:R) * (-1:R)^s * (f s + 2 * f (s - 1)) * (2 * f s - f (s - 1)) * u s^3):=by
    intro s hs
    obtain ⟨t,m,rfl,e2,e3⟩:=loc s hs
    obtain ⟨r1,r2,r3,r4,hv,hee,he,hs1⟩:=facts t m e3
    rw [e2,show p + (t + 1) - 1 = p + t by omega]
    simp only [Nat.add_sub_cancel]
    rw [hs1]
    exact alg_T (p : R) ((-1) ^ t) (f (t + 1)) (f t) (f (m + 1)) (f m) (g (t + 1)) (g t)
      (f (p + (t + 1))) (f (p + t)) (u (t + 1)) (u (m + 1)) hP r1 r3 hv
      (hlucg (t + 1) (by omega)) (hlucg t (by omega))
  have e1:∑ s ∈ Ico 1 p,(810 * ((-1:R)^(s - 1) * (2 * f s - f (s - 1)) * (f s + 2 * f (s - 1)) * u s^2) + 30 * (9 * (-1:R)^s * (p:R) * ((2 * f s - f (s - 1)) * (g s + 2 * g (s - 1)) + (f s + 2 * f (s - 1)) * (2 * g s - g (s - 1))) * u s^2) - 180 * (9 * (p:R) * (-1:R)^s * (f s + 2 * f (s - 1)) * (2 * f s - f (s - 1)) * u s^3)) =
      810 * ∑ s ∈ Ico 1 p, (-1 : R) ^ (s - 1) * (2 * f s - f (s - 1)) * (f s + 2 * f (s - 1)) * u s ^ 2 + 30 * ∑ s ∈ Ico 1 p, 9 * (-1 : R) ^ s * (p : R) * ((2 * f s - f (s - 1)) * (g s + 2 * g (s - 1)) + (f s + 2 * f (s - 1)) * (2 * g s - g (s - 1))) * u s ^ 2 -
        180 * ∑ s ∈ Ico 1 p,9 * (p:R) * (-1:R)^s * (f s + 2 * f (s - 1)) * (2 * f s - f (s - 1)) * u s^3:=by
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum,
      Finset.mul_sum]
  rw [Finset.mul_sum,Finset.sum_congr rfl hT,e1,hG,hK]
  ring
theorem alg_L {R : Type*} [CommRing R] (P A Bc Cc FA FB FC us iv : R) (ha : 5 * A = FA)
    (hb:5 * Bc = FB) (hc:5 * Cc = FC) :
    25 * (10 * (A * (6 * Bc - Cc + 3 * P * Bc * us) * iv)) =
      10 * FA * (6 * FB - FC + 3 * P * FB * us) * iv:=by
  subst ha hb hc
  ring
theorem endpoint_dvd (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) :
    (p:ℤ)^3 ∣ (A727Res.aperyZetaTwo p:ℤ) + 2 * (A727Res.aperyZetaTwo (p - 1):ℤ) - 5:=by
  have hs:=OMA.SisterSeed.seed_full p hp 1 1 (by decide) (by decide)
  simp only [if_pos h7,Nat.mul_one,pow_one,Nat.sub_self,pow_zero,one_mul] at hs
  have h5:=OMA.SisterRank1.five_c (p - 1)
  rw [show p - 1 + 1 = p by omega,← A727Res.apery_match,← A727Res.apery_match,
    OMA.SisterRank1.cc_def] at h5
  have hc1:((∑ j ∈ range (1 + 1),(1:ℕ).choose j * (1 - 1).choose j * (1 + j - 1).choose j:ℕ):ℤ) = 1:=by
    decide
  rw [hc1] at hs
  obtain ⟨w,hw⟩:=hs
  exact ⟨5 * w,by linear_combination -h5 + 5 * hw⟩
theorem descend (p : ℕ) (hp : p.Prime) (x : ZMod (p ^ 4))
    (h:(p:ZMod (p^4))^2 * x = 0) :
    ZMod.castHom (pow_dvd_pow p (by norm_num:2 ≤ 4)) (ZMod (p^2)) x = 0:=by
  have:NeZero (p^4):=⟨pow_ne_zero _ hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val x] at h ⊢
  rw [map_natCast,ZMod.natCast_eq_zero_iff]
  rw [← Nat.cast_pow,← Nat.cast_mul,ZMod.natCast_eq_zero_iff] at h
  have h':p^2 * p^2 ∣ p^2 * x.val:=by rw [← pow_add]; exact h
  exact Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos 2) h'
theorem l1 (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    2 * ((((Classical.choose OMA.SisterRank1.cc_ex) p:ℤ):ZMod (p^4)) - 1) =
      (p:ZMod (p^4))^2 * (Classical.choose OMA.SisterKappa.hinvsq_ex) (p^4) p:=by
  obtain ⟨ν,hν⟩:=OMA.SisterKappa.exists_nu p hp h5
  have e:=OMA.SisterKappa.phi_eq p hp h5 ν hν 1 one_pos
  have g:=OMA.SisterH3d.glaisher p hp h5 ν hν
  have hXA:(Classical.choose OMA.SisterKappa.XA_ex) (p^4) 1 = 0:=by
    rw [OMA.SisterKappa.XA_def]
    simp [sum_range_succ,OMA.SisterKappa.tt_def]
  have hee:(Classical.choose OMA.SisterKappa.ee_ex) (p^4) 1 = 1:=by
    rw [OMA.SisterKappa.ee_def]
    simp [OMA.SisterKappa.kap_def]
  have hc1:(((Classical.choose OMA.SisterRank1.cc_ex) 1:ℤ):ZMod (p^4)) = 1:=by
    rw [OMA.SisterKappa.cc_cast]
    simp [sum_range_succ,OMA.SisterKappa.tt_def]
  rw [mul_one,hc1,OMA.SisterKappa.Phi_def,hXA,hee] at e
  rw [hν]
  linear_combination e + g
theorem core_cc (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) :
    (10 : ZMod (p ^ 2)) * ∑ s ∈ Ico 1 p, (((Classical.choose OMA.SisterRank1.cc_ex) (p - s) : ℤ) : ZMod (p ^ 2)) *
        (((6 * (Classical.choose OMA.SisterRank1.cc_ex) s - (Classical.choose OMA.SisterRank1.cc_ex) (p + s) : ℤ) : ZMod (p ^ 2)) +
          3 * (p:ZMod (p^2)) * (((Classical.choose OMA.SisterRank1.cc_ex) s:ℤ):ZMod (p^2)) * ((s:ℕ):ZMod (p^2))⁻¹) *
        ((s * (p - s):ℕ):ZMod (p^2))⁻¹ =
      3 * ∑ k ∈ Ico 1 p,(((k:ℕ):ZMod (p^2))⁻¹)^2:=by
  obtain ⟨f,hf⟩:∃ f:ℕ → ZMod (p^2),∀ n,f n = (((Classical.choose OMA.SisterRank1.bb_ex) n:ℤ):ZMod (p^2)) :=
    ⟨fun n => (((Classical.choose OMA.SisterRank1.bb_ex) n:ℤ):ZMod (p^2)),fun _ => rfl⟩
  obtain ⟨u,hud⟩:∃ u:ℕ → ZMod (p^2),∀ k,u k = ((k:ℕ):ZMod (p^2))⁻¹ :=
    ⟨fun k => ((k:ℕ):ZMod (p^2))⁻¹,fun _ => rfl⟩
  have hP:((p:ℕ):ZMod (p^2))^2 = 0:=OMA.SisterRank1.sq_zero p
  have hrec:∀ n:ℕ,((n:ZMod (p^2)) + 2)^2 * f (n + 2) =
      (11 * ((n : ZMod (p ^ 2)) + 1) ^ 2 + 11 * ((n : ZMod (p ^ 2)) + 1) + 3) * f (n + 1) +
        ((n:ZMod (p^2)) + 1)^2 * f n:=by
    intro n
    have h:=congrArg (Int.cast:ℤ → ZMod (p^2)) (OMA.SisterRank1.apery_rec n)
    push_cast at h
    rw [hf,hf,hf]
    exact h
  have hu:∀ k:ℕ,0 < k → k < p → (k:ZMod (p^2)) * u k = 1:=by
    intro k h1 h2
    rw [hud]
    exact OMA.SisterKappa.unit_nat p 2 k hp (Nat.not_dvd_of_pos_of_lt h1 h2)
  have hf0:f 0 = 1:=by rw [hf,OMA.SisterRank1.bb_zero]; norm_num
  have hf1:f 1 = 3:=by rw [hf,OMA.SisterRank1.bb_one]; norm_num
  have hfp:f p = 3:=by
    have h:=OMA.SisterRank1.bb_pm p 1 hp
    rw [mul_one,OMA.SisterRank1.bb_one] at h
    rw [hf,h]
    norm_num
  have h2u:IsUnit (2:ZMod (p^2)):=by
    simpa using OMA.SisterRank1.unit_small p 2 2 hp (by norm_num) (by omega)
  have h3u:IsUnit (3:ZMod (p^2)):=by
    simpa using OMA.SisterRank1.unit_small p 2 3 hp (by norm_num) (by omega)
  have h5u:IsUnit (5:ZMod (p^2)):=by
    simpa using OMA.SisterRank1.unit_small p 2 5 hp (by norm_num) (by omega)
  obtain ⟨w,hw⟩:=endpoint_dvd p hp h7
  have hd : (p : ℤ) ^ 4 ∣ (A727Res.aperyZetaTwo p : ℤ) + 2 * (A727Res.aperyZetaTwo (p - 1) : ℤ) - 5 -
      (p:ℤ)^2 * ((p:ℤ) * w):=by
    rw [hw]
    have h:(p:ℤ)^3 * w - (p:ℤ)^2 * ((p:ℤ) * w) = 0:=by ring
    rw [h]
    exact dvd_zero _
  have hres:=A362728.HeightTwo.Terminating.signed_residue_integer hp h7 ((p:ℤ) * w) hd
  rw [A727Res.apery_match,A727Res.apery_match] at hw
  have hfm:∀ m,m + 1 = p → f m = 1:=by
    intro m hm
    have h:=congrArg (Int.cast:ℤ → ZMod (p^2)) hw
    push_cast at h
    rw [← hf,← hf,hfp,show p - 1 = m by omega] at h
    have h':(2:ZMod (p^2)) * (f m - 1) = 0:=by
      linear_combination h + ((p:ZMod (p^2)) * (w:ZMod (p^2))) * hP
    have h0:=(h2u.mul_right_eq_zero).mp h'
    linear_combination h0
  have hsgn:(-1:ZMod (p^2))^p = -1:=(hp.odd_of_ne_two (by omega)).neg_one_pow
  have hex:∀ s,∃ gs:ZMod (p^2),s < p → f (p + s) = 3 * f s + (p:ZMod (p^2)) * gs:=by
    intro s
    by_cases hs:s < p
    · have h := OMA.SisterRank1.lucas_b p 1 hp s hs
      rw [mul_one,OMA.SisterRank1.bb_one] at h
      have h':(((Classical.choose OMA.SisterRank1.bb_ex) (p + s):ℤ):ZMod p) = ((3 * (Classical.choose OMA.SisterRank1.bb_ex) s:ℤ):ZMod p):=by
        rw [h,Int.cast_mul]
      obtain ⟨c,hc⟩:=(ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h'
      refine ⟨-(c:ZMod (p^2)),fun _ => ?_⟩
      have h2:=congrArg (Int.cast:ℤ → ZMod (p^2)) hc
      push_cast at h2
      rw [hf,hf]
      linear_combination -h2
    · exact ⟨0,fun h => absurd h hs⟩
  choose g hg using hex
  have hA:=core_abs p f g u hP hrec hg hu hf0 hf1 hfp hfm hsgn h2u
  have hfB:∀ n,f n = ((A727Res.aperyZetaTwo n:ℕ):ZMod (p^2)):=by
    intro n
    rw [hf,← A727Res.apery_match,Int.cast_natCast]
  have hSW:∑ s ∈ Ico 1 p,(-1:ZMod (p^2))^(s - 1) * (2 * f s - f (s - 1)) * (f s + 2 * f (s - 1)) * u s^2 = (p:ZMod (p^2)) * (w:ZMod (p^2)):=by
    have hc:∀ j ∈ range (p - 1),(-1:ZMod (p^2))^((1 + j) - 1) * (2 * f (1 + j) - f ((1 + j) - 1)) * (f (1 + j) + 2 * f ((1 + j) - 1)) * u (1 + j)^2 =
        A362728.HeightTwo.Terminating.primeWeight 2 p (j + 1):=by
      intro j _
      rw [add_comm 1 j]
      simp only [hfB,hud,A362728.HeightTwo.Terminating.primeWeight,A362728.HeightTwo.Terminating.weighted,A362728.HeightTwo.Terminating.B]
    rw [sum_Ico_eq_sum_range,sum_congr rfl hc,hres]
    push_cast
    ring
  have hH:2 * ((p:ZMod (p^2)) * (w:ZMod (p^2))) = 5 * ∑ k ∈ Ico 1 p,(((k:ℕ):ZMod (p^2))⁻¹)^2:=by
    have h5:=OMA.SisterRank1.five_c (p - 1)
    rw [show p - 1 + 1 = p by omega] at h5
    have hl:=l1 p hp (by omega)
    have h4:(5:ZMod (p^4)) * ((((Classical.choose OMA.SisterRank1.cc_ex) p:ℤ):ZMod (p^4)) - 1) =
        (p:ZMod (p^4))^3 * ((w:ℤ):ZMod (p^4)):=by
      have h := congrArg (Int.cast : ℤ → ZMod (p ^ 4))
        (show 5 * ((Classical.choose OMA.SisterRank1.cc_ex) p - 1) = (p:ℤ)^3 * w by linear_combination h5 + hw)
      push_cast at h
      exact h
    have hx := descend p hp (2 * (p : ZMod (p ^ 4)) * ((w : ℤ) : ZMod (p ^ 4)) -
      5 * (Classical.choose OMA.SisterKappa.hinvsq_ex) (p^4) p)
      (by linear_combination -2 * h4 + 5 * hl)
    simp only [map_sub,map_mul,map_natCast,map_intCast,map_ofNat] at hx
    rw [OMA.SisterKappa.h2_map p hp 4 2 (by norm_num),OMA.SisterKappa.hinvsq_def] at hx
    have hfil:(range p).filter (fun l => ¬ p ∣ l) = Ico 1 p:=by
      ext l
      simp only [mem_filter,mem_range,mem_Ico]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨Nat.pos_of_ne_zero (fun h0 => h2 (h0 ▸ dvd_zero p)),h1⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h2,Nat.not_dvd_of_pos_of_lt h1 h2⟩
    rw [hfil] at hx
    linear_combination hx
  have h5c:∀ n,0 < n → 5 * (((Classical.choose OMA.SisterRank1.cc_ex) n:ℤ):ZMod (p^2)) = f n + 2 * f (n - 1):=by
    intro n hn
    obtain ⟨k,rfl⟩:∃ k,n = k + 1:=⟨n - 1,by omega⟩
    have h:=congrArg (Int.cast:ℤ → ZMod (p^2)) (OMA.SisterRank1.five_c k)
    push_cast at h
    rw [hf,hf,Nat.add_sub_cancel]
    exact h
  have hL : ∀ s ∈ Ico 1 p, 25 * (10 * ((((Classical.choose OMA.SisterRank1.cc_ex) (p - s) : ℤ) : ZMod (p ^ 2)) *
        (((6 * (Classical.choose OMA.SisterRank1.cc_ex) s - (Classical.choose OMA.SisterRank1.cc_ex) (p + s) : ℤ) : ZMod (p ^ 2)) +
          3 * (p:ZMod (p^2)) * (((Classical.choose OMA.SisterRank1.cc_ex) s:ℤ):ZMod (p^2)) * ((s:ℕ):ZMod (p^2))⁻¹) *
        ((s * (p - s):ℕ):ZMod (p^2))⁻¹)) =
      10 * (f (p - s) + 2 * f (p - s - 1)) * (6 * (f s + 2 * f (s - 1)) - (f (p + s) + 2 * f (p + s - 1)) + 3 * (p:ZMod (p^2)) * (f s + 2 * f (s - 1)) * u s) * (u s * u (p - s)):=by
    intro s hs
    obtain ⟨h1,h2⟩:=mem_Ico.mp hs
    have hinv:((s * (p - s):ℕ):ZMod (p^2))⁻¹ = u s * u (p - s):=by
      apply ZMod.inv_eq_of_mul_eq_one
      rw [Nat.cast_mul]
      linear_combination (((p - s : ℕ) : ZMod (p ^ 2)) * u (p - s)) * hu s h1 h2 +
        hu (p - s) (by omega) (by omega)
    rw [hinv,← hud s,Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
    exact alg_L (p : ZMod (p ^ 2)) _ _ _ _ _ _ (u s) (u s * u (p - s)) (h5c (p - s) (by omega))
      (h5c s h1) (h5c (p + s) (by omega))
  have h25 : 25 * (10 * ∑ s ∈ Ico 1 p, (((Classical.choose OMA.SisterRank1.cc_ex) (p - s) : ℤ) : ZMod (p ^ 2)) *
        (((6 * (Classical.choose OMA.SisterRank1.cc_ex) s - (Classical.choose OMA.SisterRank1.cc_ex) (p + s) : ℤ) : ZMod (p ^ 2)) +
          3 * (p:ZMod (p^2)) * (((Classical.choose OMA.SisterRank1.cc_ex) s:ℤ):ZMod (p^2)) * ((s:ℕ):ZMod (p^2))⁻¹) *
        ((s * (p - s):ℕ):ZMod (p^2))⁻¹) =
      ∑ s ∈ Ico 1 p,10 * (f (p - s) + 2 * f (p - s - 1)) * (6 * (f s + 2 * f (s - 1)) - (f (p + s) + 2 * f (p + s - 1)) + 3 * (p:ZMod (p^2)) * (f s + 2 * f (s - 1)) * u s) * (u s * u (p - s)):=by
    rw [mul_sum,mul_sum]
    exact sum_congr rfl hL
  have h675:IsUnit (675:ZMod (p^2)):=by
    have h:(675:ZMod (p^2)) = 3^3 * 5^2:=by norm_num
    rw [h]
    exact (h3u.pow 3).mul (h5u.pow 2)
  apply h675.mul_left_cancel
  linear_combination 27 * h25 + hA + 810 * hSW + 405 * hH
end A726Core
theorem A727asm.d1:OMA.R_oeis_a362727_R1_H3_R1_H3_R1.H1:=by
  intro A hA p hp h7
  have hAc:∀ n,0 < n → A n = (Classical.choose OMA.SisterRank1.cc_ex) n:=by
    intro n hn
    rw [hA,SisterSteps.AltA208675.alt_eq_A208675 n hn,OMA.SisterRank1.cc_def]
  rw [← A726Core.core_cc p hp h7]
  congr 1
  apply Finset.sum_congr rfl
  intro s hs
  obtain ⟨h1,h2⟩:=Finset.mem_Ico.mp hs
  rw [hAc (p - s) (by omega),hAc s (by omega),hAc (p + s) (by omega)]
def BalaAux.crystalBall (m:ℕ):ℕ :=
  ∑ j ∈ Finset.range (m + 1),m.choose j * (m + 1).choose j * (m + j + 1).choose j
namespace BalaAux.Cseed
open Finset
theorem filter_succ_dvd (p k : ℕ) (h : p ∣ k + 1) :
    (range (k + 1 + 1)).filter (fun i => ¬ p ∣ i) = (range (k + 1)).filter (fun i => ¬ p ∣ i):=by
  rw [range_add_one (n:=k + 1),filter_insert,if_neg (not_not.mpr h)]
theorem filter_succ_ndvd (p k : ℕ) (h : ¬ p ∣ k + 1) :
    (range (k + 1 + 1)).filter (fun i => ¬ p ∣ i) =
      insert (k + 1) ((range (k + 1)).filter (fun i => ¬ p ∣ i)):=by
  rw [range_add_one (n:=k + 1),filter_insert,if_pos h]
theorem not_mem_filter_succ (p k : ℕ) :
    k + 1 ∉ (range (k + 1)).filter (fun i => ¬ p ∣ i):=by
  simp
theorem filter_one (p:ℕ):(range 1).filter (fun i => ¬ p ∣ i) = ∅:=by
  ext i
  simp only [mem_filter,mem_range,Finset.notMem_empty,iff_false,not_and,not_not]
  intro hi; rw [Nat.lt_one_iff.mp hi]; exact dvd_zero p
theorem choose_add_id (p M:ℕ):∀ k:ℕ,
    (((p * M + k).choose k:ℕ):ℤ) * ∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i),(i:ℤ) =
      (((M + k / p).choose (k / p) : ℕ) : ℤ) *
        ∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i),((p:ℤ) * M + (i:ℤ))
  | 0 => by rw [filter_one]; simp
  | k + 1 => by
    have IH:=choose_add_id p M k
    have e1:((p:ℤ) * M + k + 1) * (((p * M + k).choose k:ℕ):ℤ) =
        (((p * M + k + 1).choose (k + 1):ℕ):ℤ) * ((k:ℤ) + 1):=by
      exact_mod_cast Nat.add_one_mul_choose_eq (p * M + k) k
    rw [show p * M + (k + 1) = p * M + k + 1 by ring]
    set P:=∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i),(i:ℤ) with hP
    set Q:=∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i),((p:ℤ) * M + (i:ℤ)) with hQ
    by_cases h:p ∣ k + 1
    · rw [filter_succ_dvd p k h, Nat.succ_div_of_dvd h, ← hP, ← hQ]
      have hkN:k + 1 = p * (k / p + 1):=by
        have:=Nat.div_mul_cancel h
        rw [Nat.succ_div_of_dvd h] at this
        rw [mul_comm]; exact this.symm
      generalize k / p = q at IH hkN ⊢
      have hk:(k:ℤ) + 1 = (p:ℤ) * ((q:ℤ) + 1):=by exact_mod_cast hkN
      have e2:((M:ℤ) + q + 1) * (((M + q).choose q:ℕ):ℤ) =
          (((M + q + 1).choose (q + 1):ℕ):ℤ) * ((q:ℤ) + 1):=by
        exact_mod_cast Nat.add_one_mul_choose_eq (M + q) q
      rw [show M + (q + 1) = M + q + 1 by ring]
      have hpos:(k:ℤ) + 1 ≠ 0:=by positivity
      apply mul_right_cancel₀ hpos
      linear_combination (-P) * e1 + ((p : ℤ) * M + k + 1) * IH
        + ((((M + q).choose q:ℕ):ℤ) * Q - (((M + q + 1).choose (q + 1):ℕ):ℤ) * Q) * hk
        + ((p:ℤ) * Q) * e2
    · rw [filter_succ_ndvd p k h,prod_insert (not_mem_filter_succ p k),
        prod_insert (not_mem_filter_succ p k),Nat.succ_div_of_not_dvd h,← hP,← hQ]
      push_cast
      linear_combination (-P) * e1 + ((p:ℤ) * M + k + 1) * IH
theorem choose_sub_id (p M:ℕ) (hM:0 < M) (hp:0 < p):∀ k:ℕ,
    (((p * M - 1).choose k:ℕ):ℤ) * ∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i),(i:ℤ) =
      (((M - 1).choose (k / p) : ℕ) : ℤ) *
        ∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i),((p:ℤ) * M - (i:ℤ))
  | 0 => by rw [filter_one]; simp
  | k + 1 => by
    have IH:=choose_sub_id p M hM hp k
    have hpM:1 ≤ p * M:=Nat.one_le_iff_ne_zero.mpr (by positivity)
    have e1:(((p * M - 1).choose (k + 1):ℕ):ℤ) * ((k:ℤ) + 1) =
        (((p * M - 1).choose k:ℕ):ℤ) * ((p:ℤ) * M - 1 - k):=by
      have:=Nat.choose_succ_right_eq (p * M - 1) k
      rcases le_or_gt k (p * M - 1) with hk | hk
      · have hc:(((p * M - 1 - k:ℕ)):ℤ) = (p:ℤ) * M - 1 - k:=by
          rw [Nat.cast_sub hk,Nat.cast_sub hpM]; push_cast; ring
        rw [← hc]; exact_mod_cast this
      · rw [Nat.choose_eq_zero_of_lt hk, Nat.choose_eq_zero_of_lt (by omega : p * M - 1 < k + 1)]
        simp
    set P:=∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i),(i:ℤ) with hP
    set Q:=∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i),((p:ℤ) * M - (i:ℤ)) with hQ
    by_cases h:p ∣ k + 1
    · rw [filter_succ_dvd p k h, Nat.succ_div_of_dvd h, ← hP, ← hQ]
      have hkN:k + 1 = p * (k / p + 1):=by
        have:=Nat.div_mul_cancel h
        rw [Nat.succ_div_of_dvd h] at this
        rw [mul_comm]; exact this.symm
      generalize k / p = q at IH hkN ⊢
      have hk:(k:ℤ) + 1 = (p:ℤ) * ((q:ℤ) + 1):=by exact_mod_cast hkN
      have e2:(((M - 1).choose (q + 1):ℕ):ℤ) * ((q:ℤ) + 1) =
          (((M - 1).choose q:ℕ):ℤ) * ((M:ℤ) - 1 - q):=by
        have:=Nat.choose_succ_right_eq (M - 1) q
        rcases le_or_gt q (M - 1) with hq | hq
        · have hc:(((M - 1 - q:ℕ)):ℤ) = (M:ℤ) - 1 - q:=by
            rw [Nat.cast_sub hq,Nat.cast_sub hM]; push_cast; ring
          rw [← hc]; exact_mod_cast this
        · rw [Nat.choose_eq_zero_of_lt hq, Nat.choose_eq_zero_of_lt (by omega : M - 1 < q + 1)]
          simp
      have hpos:(k:ℤ) + 1 ≠ 0:=by positivity
      apply mul_right_cancel₀ hpos
      linear_combination P * e1 + ((p : ℤ) * M - 1 - k) * IH
        - ((((M - 1).choose q:ℕ):ℤ) * Q + (((M - 1).choose (q + 1):ℕ):ℤ) * Q) * hk
        - ((p:ℤ) * Q) * e2
    · rw [filter_succ_ndvd p k h,prod_insert (not_mem_filter_succ p k),
        prod_insert (not_mem_filter_succ p k),Nat.succ_div_of_not_dvd h,← hP,← hQ]
      push_cast
      linear_combination P * e1 + ((p:ℤ) * M - 1 - k) * IH
theorem choose_pred_add_mul (n j : ℕ) (hn : 0 < n) :
    (n + j - 1).choose j * (n + j) = (n + j).choose j * n:=by
  have:=Nat.choose_mul_succ_eq (n + j - 1) j
  rw [show n + j - 1 + 1 = n + j by omega,show n + j - j = n by omega] at this
  exact this
theorem choose_mul_sub (n j : ℕ) (hn : 0 < n) :
    (n - 1).choose j * n = n.choose j * (n - j):=by
  have:=Nat.choose_mul_succ_eq (n - 1) j
  rw [show n - 1 + 1 = n by omega] at this
  exact this
theorem coprime_of_not_dvd {p m : ℕ} (hp : p.Prime) (h : ¬ p ∣ m) (k : ℕ) :
    Nat.Coprime m (p^k) :=
  Nat.Coprime.pow_right k ((Nat.coprime_comm).1 ((Nat.Prime.coprime_iff_not_dvd hp).2 h))
theorem isUnit_F (p E Y : ℕ) (hp : p.Prime) :
    IsUnit (∏ i ∈ (range Y).filter (fun i => ¬ p ∣ i),((i:ℕ):ZMod (p^E))):=by
  apply IsUnit.prod_iff.mpr
  intro i hi
  rw [mem_filter] at hi
  exact (ZMod.isUnit_iff_coprime i (p^E)).2 (coprime_of_not_dvd hp hi.2 E)
theorem term_unit (p N j E : ℕ) (hp : p.Prime) (hj : ¬ p ∣ j) (hE : p ^ E ∣ N) :
    p^E ∣ N.choose j:=by
  rcases Nat.eq_zero_or_pos j with h0 | hj0
  · exact absurd (h0 ▸ dvd_zero p) hj
  rcases Nat.eq_zero_or_pos N with hN0 | hN0
  · rw [hN0,Nat.choose_eq_zero_of_lt hj0]; exact dvd_zero _
  have e:=Nat.add_one_mul_choose_eq (N - 1) (j - 1)
  rw [show N - 1 + 1 = N by omega,show j - 1 + 1 = j by omega] at e
  have:p^E ∣ N.choose j * j:=e ▸ dvd_mul_of_dvd_left hE _
  exact (Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.symm (coprime_of_not_dvd hp hj E)) this)
theorem split_sum (p M : ℕ) (hp : 0 < p) (f : ℕ → ℤ) :
    ∑ j ∈ range (p * M + 1),f j =
      ∑ k ∈ range (M + 1),f (p * k) + ∑ j ∈ (range (p * M + 1)).filter (fun j => ¬ p ∣ j),f j:=by
  rw [← sum_filter_add_sum_filter_not (range (p * M + 1)) (fun j => p ∣ j)]
  congr 1
  have himg:(range (p * M + 1)).filter (fun j => p ∣ j) = (range (M + 1)).image (fun k => p * k):=by
    ext j
    simp only [mem_filter,mem_range,mem_image]
    constructor
    · rintro ⟨hj, ⟨k, rfl⟩⟩
      refine ⟨k,?_,rfl⟩
      by_contra h
      have:p * (M + 1) ≤ p * k:=Nat.mul_le_mul_left p (by omega)
      rw [mul_add] at this
      omega
    · rintro ⟨k, hk, rfl⟩
      refine ⟨?_,dvd_mul_right p k⟩
      have:p * k ≤ p * M:=Nat.mul_le_mul_left p (by omega)
      omega
  rw [himg,sum_image]
  intro a _ b _ h
  exact Nat.eq_of_mul_eq_mul_left hp h
theorem prod_add_sq {ι R : Type*} [CommRing R] [DecidableEq ι] (a b : ι → R) (t : R)
    (ht:t^2 = 0):∀ s:Finset ι,(∀ i ∈ s,a i * b i = 1) →
    ∏ i ∈ s,(a i + t) = (∏ i ∈ s,a i) * (1 + t * ∑ i ∈ s,b i):=by
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | insert x s hx ih =>
    intro hab
    rw [prod_insert hx,prod_insert hx,sum_insert hx,
      ih (fun i hi => hab i (mem_insert_of_mem hi))]
    have hx1:=hab x (mem_insert_self x s)
    linear_combination (-((∏ i ∈ s,a i) * t)) * hx1 + ((∏ i ∈ s,a i) * ∑ i ∈ s,b i) * ht
theorem units_inv_sq_sum (n : ℕ) [NeZero n] (h2 : Nat.Coprime 2 n) (h3 : Nat.Coprime 3 n) :
    ∑ u:(ZMod n)ˣ,(((u⁻¹:(ZMod n)ˣ):ZMod n))^2 = 0:=by
  set S:=∑ u:(ZMod n)ˣ,(((u⁻¹:(ZMod n)ˣ):ZMod n))^2 with hS
  set v:(ZMod n)ˣ:=ZMod.unitOfCoprime 2 h2
  have hre:S = ((v⁻¹:(ZMod n)ˣ):ZMod n)^2 * S:=by
    rw [hS,mul_sum]
    rw [← Equiv.sum_comp (Equiv.mulLeft v)]
    apply sum_congr rfl
    intro u _
    simp only [Equiv.coe_mulLeft,mul_inv_rev,Units.val_mul]
    ring
  have hv:(2:ZMod n) * ((v⁻¹:(ZMod n)ˣ):ZMod n) = 1:=by
    have:((v:ZMod n)) = 2:=by simp [v]
    rw [← this,← Units.val_mul,mul_inv_cancel,Units.val_one]
  have hw:(3:ZMod n) * ((3:ℕ):ZMod n)⁻¹ = 1:=by
    have:=ZMod.coe_mul_inv_eq_one 3 h3
    simpa using this
  linear_combination ((((3 : ℕ) : ZMod n)⁻¹) * S * (2 * ((v⁻¹ : (ZMod n)ˣ) : ZMod n) + 1)) * hv
    + (((3:ℕ):ZMod n)⁻¹ * 4) * hre - S * hw
theorem filter_inv_sq_sum (p r : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hr : 1 ≤ r) :
    ∑ m ∈ (range (p^r)).filter (fun m => ¬ p ∣ m),(((m:ℕ):ZMod (p^r))⁻¹)^2 = 0:=by
  have:NeZero (p^r):=⟨pow_ne_zero _ hp.ne_zero⟩
  have h2:¬ p ∣ 2:=fun h => by have:=Nat.le_of_dvd (by norm_num) h; omega
  have h3:¬ p ∣ 3:=fun h => by have:=Nat.le_of_dvd (by norm_num) h; omega
  have himg:(range (p^r)).filter (fun m => ¬ p ∣ m) =
      (univ:Finset (ZMod (p^r))ˣ).image (fun u:(ZMod (p^r))ˣ => ((u:ZMod (p^r))).val):=by
    ext m
    simp only [mem_filter,mem_range,mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨hm, hpm⟩
      refine ⟨ZMod.unitOfCoprime m (coprime_of_not_dvd hp hpm r),?_⟩
      rw [ZMod.coe_unitOfCoprime,ZMod.val_natCast,Nat.mod_eq_of_lt hm]
    · rintro ⟨u, rfl⟩
      refine ⟨ZMod.val_lt _,fun hd => ?_⟩
      have hc := Nat.Coprime.coprime_dvd_right (dvd_pow_self p (by omega : r ≠ 0))
        (ZMod.val_coe_unit_coprime u)
      exact (Nat.Prime.coprime_iff_not_dvd hp).1 hc.symm hd
  rw [himg,sum_image (fun u _ v _ h => Units.ext (ZMod.val_injective _ h))]
  have:=units_inv_sq_sum (p^r) (coprime_of_not_dvd hp h2 r) (coprime_of_not_dvd hp h3 r)
  rw [← this]
  apply sum_congr rfl
  intro u _
  rw [ZMod.natCast_zmod_val,ZMod.inv_coe_unit]
theorem sum_mul_blocks {R:Type*} [AddCommMonoid R] (f:ℕ → R) (n:ℕ):∀ L:ℕ,
    ∑ j ∈ range (n * L),f j = ∑ l ∈ range L,∑ a ∈ range n,f (n * l + a)
  | 0 => by simp
  | L + 1 => by rw [mul_add,mul_one,sum_range_add,sum_mul_blocks f n L,sum_range_succ]
theorem periodic_shift {R : Type*} (f : ℕ → R) (n : ℕ) (hf : ∀ i, f (n + i) = f i) :
    ∀ b a:ℕ,f (n * b + a) = f a
  | 0,a => by simp
  | b + 1,a => by
    rw [show n * (b + 1) + a = n + (n * b + a) by ring,hf,periodic_shift f n hf b a]
theorem periodic_sum {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) (hf : ∀ i, f (n + i) = f i)
    (B c:ℕ) (hB:n ∣ B) :
    ∑ a ∈ range (n * c),f (B + a) = c • ∑ a ∈ range n,f a:=by
  obtain ⟨b,rfl⟩:=hB
  rw [sum_mul_blocks (fun a => f (n * b + a)) n c]
  have:∀ l a,f (n * b + (n * l + a)) = f a:=by
    intro l a
    rw [show n * b + (n * l + a) = n * (b + l) + a by ring,periodic_shift f n hf]
  simp only [this]
  rw [sum_const,card_range]
theorem unit_int (p E : ℕ) (hp : p.Prime) (z : ℤ) (h : ¬ (p : ℤ) ∣ z) :
    IsUnit ((z:ZMod (p^E))):=by
  have hc:IsCoprime z ((p:ℤ)^E) :=
    ((Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp)).mpr h).symm.pow_right
  obtain ⟨a,b,hab⟩:=hc
  have h2:=congrArg (Int.cast:ℤ → ZMod (p^E)) hab
  push_cast at h2
  have hz:((p:ZMod (p^E)))^E = 0:=by exact_mod_cast ZMod.natCast_self (p^E)
  rw [hz,mul_zero,add_zero] at h2
  exact isUnit_iff_exists_inv'.mpr ⟨_,h2⟩
theorem cast_inv (p E w n : ℕ) (hp : p.Prime) (hwE : w ≤ E) (hn : ¬ p ∣ n) :
    ZMod.castHom (pow_dvd_pow p hwE) (ZMod (p^w)) (((n:ℕ):ZMod (p^E))⁻¹) =
      ((n:ℕ):ZMod (p^w))⁻¹:=by
  have h1:=ZMod.coe_mul_inv_eq_one n (coprime_of_not_dvd hp hn E)
  have h2:=ZMod.coe_mul_inv_eq_one n (coprime_of_not_dvd hp hn w)
  have h3:=congrArg (ZMod.castHom (pow_dvd_pow p hwE) (ZMod (p^w))) h1
  rw [map_mul,map_natCast,map_one] at h3
  linear_combination (((n : ℕ) : ZMod (p ^ w))⁻¹) * h3 -
    (ZMod.castHom (pow_dvd_pow p hwE) (ZMod (p^w)) (((n:ℕ):ZMod (p^E))⁻¹)) * h2
theorem ker_mul (p E w : ℕ) (hp : p.Prime) (hwE : w ≤ E) (x : ZMod (p ^ E))
    (hx:ZMod.castHom (pow_dvd_pow p hwE) (ZMod (p^w)) x = 0) :
    ∃ y:ZMod (p^E),x = (p:ZMod (p^E))^w * y:=by
  have:NeZero (p^E):=⟨pow_ne_zero _ hp.ne_zero⟩
  have hv:(x.val:ZMod (p^w)) = 0:=by
    have:=map_natCast (ZMod.castHom (pow_dvd_pow p hwE) (ZMod (p^w))) x.val
    rw [ZMod.natCast_zmod_val] at this
    rw [← this]; exact hx
  obtain ⟨y,hy⟩:=(ZMod.natCast_eq_zero_iff _ _).1 hv
  refine ⟨(y:ZMod (p^E)),?_⟩
  rw [← ZMod.natCast_zmod_val x,hy]
  push_cast; ring
theorem blk (p E w B c : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hwE : w ≤ E) (hB : p ^ w ∣ B) :
    ∃ y:ZMod (p^E),∑ a ∈ range (p^w * c),
      (if ¬ p ∣ (B + a) then (((B + a:ℕ):ZMod (p^E))⁻¹)^2 else 0) =
        (p:ZMod (p^E))^w * y:=by
  rcases Nat.eq_zero_or_pos w with hw0 | hw1
  · subst hw0
    simp only [pow_zero,one_mul]
    exact ⟨_,rfl⟩
  apply ker_mul p E w hp hwE
  rw [map_sum]
  have hφ : ∀ a ∈ range (p ^ w * c), ZMod.castHom (pow_dvd_pow p hwE) (ZMod (p ^ w))
      (if ¬ p ∣ (B + a) then (((B + a:ℕ):ZMod (p^E))⁻¹)^2 else 0) =
      (fun i:ℕ => if ¬ p ∣ i then (((i:ℕ):ZMod (p^w))⁻¹)^2 else 0) (B + a):=by
    intro a _
    by_cases h:p ∣ B + a
    · simp [h]
    · simp only [h, not_false_eq_true, if_true, map_pow]
      rw [cast_inv p E w (B + a) hp hwE h]
  rw [sum_congr rfl hφ]
  have hper:∀ i,(fun i:ℕ => if ¬ p ∣ i then (((i:ℕ):ZMod (p^w))⁻¹)^2 else 0) (p^w + i) =
      (fun i:ℕ => if ¬ p ∣ i then (((i:ℕ):ZMod (p^w))⁻¹)^2 else 0) i:=by
    intro i
    have e:p ∣ p^w + i ↔ p ∣ i:=Nat.dvd_add_right (dvd_pow_self p (by omega))
    simp only [e,Nat.cast_add,ZMod.natCast_self,zero_add]
  rw [periodic_sum (fun i : ℕ => if ¬ p ∣ i then (((i : ℕ) : ZMod (p ^ w))⁻¹) ^ 2 else 0)
    (p^w) hper B c hB]
  have h0 : ∑ a ∈ range (p ^ w), (fun i : ℕ => if ¬ p ∣ i then (((i : ℕ) : ZMod (p ^ w))⁻¹) ^ 2 else 0) a
      = 0:=by
    simp only
    rw [← sum_filter]
    exact filter_inv_sq_sum p w hp h5 hw1
  rw [h0,smul_zero]
theorem reflect_gen {M : Type*} [CommMonoid M] (p Y : ℕ) (hpY : p ∣ Y) (f : ℕ → M) :
    ∏ i ∈ (range Y).filter (fun i => ¬ p ∣ i),f (Y - i) =
      ∏ i ∈ (range Y).filter (fun i => ¬ p ∣ i),f i:=by
  have key:∀ a ∈ (range Y).filter (fun i => ¬ p ∣ i),
      Y - a ∈ (range Y).filter (fun i => ¬ p ∣ i):=by
    intro a ha
    rw [mem_filter,mem_range] at ha ⊢
    have ha0:a ≠ 0:=by rintro rfl; exact ha.2 (dvd_zero p)
    refine ⟨by omega,fun hd => ha.2 ?_⟩
    have:=Nat.dvd_sub hpY hd
    rwa [Nat.sub_sub_self ha.1.le] at this
  refine prod_nbij' (fun i => Y - i) (fun i => Y - i) key key ?_ ?_ (fun _ _ => rfl)
  · intro a ha
    rw [mem_filter,mem_range] at ha
    omega
  · intro a ha
    rw [mem_filter,mem_range] at ha
    omega
theorem core_gen (p E u w c : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (X : ℤ) (hX : (p : ℤ) ∣ X)
    (hw1:1 ≤ w) (hwE:w ≤ E) (hu1:E ≤ u + w) (hu2:E ≤ 2 * u)
    (hT:(p:ℤ)^u ∣ X * (X + ((p^w * c:ℕ):ℤ))) :
    (p : ℤ) ^ E ∣ ∏ i ∈ (range (p ^ w * c)).filter (fun i => ¬ p ∣ i), (X + (i : ℤ)) -
      ∏ i ∈ (range (p^w * c)).filter (fun i => ¬ p ∣ i),(i:ℤ):=by
  set Y:=p^w * c with hY
  have hpY:p ∣ Y:=Dvd.dvd.mul_right (dvd_pow_self p (by omega)) c
  set U:=(range Y).filter (fun i => ¬ p ∣ i) with hU
  have memU:∀ i ∈ U,i < Y ∧ ¬ p ∣ i:=by
    intro i hi; rw [hU,mem_filter,mem_range] at hi; exact hi
  have memU':∀ i ∈ U,¬ p ∣ Y - i:=by
    intro i hi hd
    have h:=memU i hi
    have:=Nat.dvd_sub hpY hd
    rw [Nat.sub_sub_self h.1.le] at this
    exact h.2 this
  have hGF:¬ (p:ℤ) ∣ (∏ i ∈ U,(X + (i:ℤ))) + ∏ i ∈ U,(i:ℤ):=by
    have:Fact p.Prime:=⟨hp⟩
    intro hd
    have h0:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hd
    have hX0:((X:ℤ):ZMod p) = 0:=(ZMod.intCast_zmod_eq_zero_iff_dvd X p).2 hX
    push_cast at h0
    rw [hX0] at h0
    simp only [zero_add] at h0
    have hF0:(∏ i ∈ U,((i:ℕ):ZMod p)) ≠ 0:=by
      rw [prod_ne_zero_iff]
      intro i hi h
      exact (memU i hi).2 ((ZMod.natCast_eq_zero_iff i p).1 h)
    have h20:((2:ℕ):ZMod p) ≠ 0:=by
      intro h
      have:=Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).1 h)
      omega
    apply mul_ne_zero h20 hF0
    push_cast
    linear_combination h0
  have hunit:=unit_int p E hp _ hGF
  rw [show (p:ℤ)^E = ((p^E:ℕ):ℤ) by push_cast; ring,← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast at hunit ⊢
  set x:ZMod (p^E):=((X:ℤ):ZMod (p^E)) with hx
  have hz:((p:ZMod (p^E)))^E = 0:=by exact_mod_cast ZMod.natCast_self (p^E)
  obtain ⟨τ,hτ⟩:=hT
  have hTz:x * (x + ((Y:ℕ):ZMod (p^E))) = (p:ZMod (p^E))^u * (τ:ZMod (p^E)):=by
    have:=congrArg (Int.cast:ℤ → ZMod (p^E)) hτ
    push_cast at this
    rw [hx]
    push_cast
    exact this
  set T:=x * (x + ((Y:ℕ):ZMod (p^E))) with hTdef
  have hT2:T^2 = 0:=by
    have h2u:(p:ZMod (p^E))^(2 * u) = 0:=pow_eq_zero_of_le hu2 hz
    rw [hTz]
    calc ((p : ZMod (p ^ E)) ^ u * (τ : ZMod (p ^ E))) ^ 2
        = (p:ZMod (p^E))^(2 * u) * (τ:ZMod (p^E))^2:=by ring
      _ = 0:=by rw [h2u,zero_mul]
  have hTw:T * (p:ZMod (p^E))^w = 0:=by
    have huw:(p:ZMod (p^E))^(u + w) = 0:=pow_eq_zero_of_le hu1 hz
    rw [hTz]
    calc (p : ZMod (p ^ E)) ^ u * (τ : ZMod (p ^ E)) * (p : ZMod (p ^ E)) ^ w
        = (p:ZMod (p^E))^(u + w) * (τ:ZMod (p^E)):=by ring
      _ = 0:=by rw [huw,zero_mul]
  have hcast:∀ i ∈ U,((Y - i:ℕ):ZMod (p^E)) = ((Y:ℕ):ZMod (p^E)) - (i:ZMod (p^E)):=by
    intro i hi
    rw [Nat.cast_sub (memU i hi).1.le]
  set G:=∏ i ∈ U,(x + ((i:ℕ):ZMod (p^E))) with hG
  set F:=∏ i ∈ U,((i:ℕ):ZMod (p^E)) with hF
  have hG2:G * G = ∏ i ∈ U,(((i:ℕ):ZMod (p^E)) * ((Y - i:ℕ):ZMod (p^E)) + T):=by
    have hr:=reflect_gen p Y hpY (fun i => x + ((i:ℕ):ZMod (p^E)))
    nth_rewrite 2 [hG]
    rw [← hr,hG,← prod_mul_distrib]
    apply prod_congr rfl
    intro i hi
    rw [hcast i hi,hTdef]
    ring
  have hF2:F * F = ∏ i ∈ U,(((i:ℕ):ZMod (p^E)) * ((Y - i:ℕ):ZMod (p^E))):=by
    have hr:=reflect_gen p Y hpY (fun i => ((i:ℕ):ZMod (p^E)))
    nth_rewrite 2 [hF]
    rw [← hr,hF,← prod_mul_distrib]
  have hinv:∀ i ∈ U,((i:ℕ):ZMod (p^E)) * ((i:ℕ):ZMod (p^E))⁻¹ = 1 :=
    fun i hi => ZMod.coe_mul_inv_eq_one i (coprime_of_not_dvd hp (memU i hi).2 E)
  have hinv':∀ i ∈ U,((Y - i:ℕ):ZMod (p^E)) * ((Y - i:ℕ):ZMod (p^E))⁻¹ = 1 :=
    fun i hi => ZMod.coe_mul_inv_eq_one (Y - i) (coprime_of_not_dvd hp (memU' i hi) E)
  have hsq:G * G = F * F:=by
    rw [hG2, hF2, prod_add_sq (fun i : ℕ => ((i : ℕ) : ZMod (p ^ E)) * ((Y - i : ℕ) : ZMod (p ^ E)))
      (fun i:ℕ => ((i:ℕ):ZMod (p^E))⁻¹ * ((Y - i:ℕ):ZMod (p^E))⁻¹) T hT2 U]
    · have hb : ∀ i ∈ U, ((i : ℕ) : ZMod (p ^ E))⁻¹ * ((Y - i : ℕ) : ZMod (p ^ E))⁻¹ =
          -(((i : ℕ) : ZMod (p ^ E))⁻¹) ^ 2 +
            ((Y:ℕ):ZMod (p^E)) * ((((i:ℕ):ZMod (p^E))⁻¹)^2 * ((Y - i:ℕ):ZMod (p^E))⁻¹):=by
        intro i hi
        have h1:=hinv i hi
        have h2:=hinv' i hi
        have h3:=hcast i hi
        linear_combination (-(((i : ℕ) : ZMod (p ^ E))⁻¹ * ((Y - i : ℕ) : ZMod (p ^ E))⁻¹)) * h1
          - (((i:ℕ):ZMod (p^E))⁻¹)^2 * h2
          + ((((i:ℕ):ZMod (p^E))⁻¹)^2 * ((Y - i:ℕ):ZMod (p^E))⁻¹) * h3
      rw [sum_congr rfl hb,sum_add_distrib,← mul_sum,sum_neg_distrib]
      obtain ⟨y,hy⟩:=blk p E w 0 c hp h5 hwE (dvd_zero _)
      rw [← hY] at hy
      simp only [zero_add] at hy
      have hs:∑ i ∈ U,(((i:ℕ):ZMod (p^E))⁻¹)^2 = (p:ZMod (p^E))^w * y:=by
        rw [hU,sum_filter]; exact hy
      have hYc:((Y:ℕ):ZMod (p^E)) = (p:ZMod (p^E))^w * (c:ZMod (p^E)):=by
        rw [hY]; push_cast; ring
      rw [hs,hYc]
      linear_combination (-y + (c:ZMod (p^E)) * ∑ i ∈ U,
        (((i:ℕ):ZMod (p^E))⁻¹)^2 * ((Y - i:ℕ):ZMod (p^E))⁻¹) *
        (∏ i ∈ U,(((i:ℕ):ZMod (p^E)) * ((Y - i:ℕ):ZMod (p^E)))) * hTw
    · intro i hi
      have h1:=hinv i hi
      have h2:=hinv' i hi
      linear_combination (((Y - i:ℕ):ZMod (p^E)) * ((Y - i:ℕ):ZMod (p^E))⁻¹) * h1 + h2
  have hprod:(G - F) * (G + F) = 0:=by linear_combination hsq
  exact (hunit.mul_left_eq_zero).1 hprod
theorem pow_dvd_of_mul {p a b x k' : ℕ} (hp : p.Prime) (h : p ^ (a + b) ∣ x * (p ^ a * k'))
    (hk':¬ p ∣ k'):p^b ∣ x:=by
  rw [pow_add,show x * (p^a * k') = p^a * (x * k') by ring] at h
  have h2:=Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos a) h
  exact Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.symm (coprime_of_not_dvd hp hk' b)) h2
theorem filter_mul_succ (p k : ℕ) :
    (range (p * k + 1)).filter (fun i => ¬ p ∣ i) = (range (p * k)).filter (fun i => ¬ p ∣ i):=by
  rw [range_add_one,filter_insert,if_neg (not_not.mpr (dvd_mul_right p k))]
theorem int_coprime_F (p E Y : ℕ) (hp : p.Prime) :
    IsCoprime (∏ i ∈ (range Y).filter (fun i => ¬ p ∣ i),(i:ℤ)) ((p:ℤ)^E):=by
  apply IsCoprime.prod_left
  intro i hi
  rw [mem_filter] at hi
  have:=Nat.isCoprime_iff_coprime.2 (coprime_of_not_dvd hp hi.2 E)
  push_cast at this
  exact this
theorem ch_succ_int (n k : ℕ) :
    ((n.choose (k + 1):ℕ):ℤ) * ((k:ℤ) + 1) = ((n.choose k:ℕ):ℤ) * ((n:ℤ) - k):=by
  rcases le_or_gt k n with h | h
  · have := Nat.choose_succ_right_eq n k
    have hc:((n - k:ℕ):ℤ) = (n:ℤ) - k:=by push_cast [Nat.cast_sub h]; ring
    rw [← hc]
    exact_mod_cast this
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega : n < k + 1)]
    simp
theorem K_rec (p M' t x : ℕ) (hp : p.Prime) (hM : 0 < M') (ht : p ^ t ∣ p * M') :
    (p : ℤ) ^ t ∣ ((((p * M' - 1).choose x) ^ 2 * (p * M' + x).choose x : ℕ) : ℤ) -
      ((((M' - 1).choose (x / p))^2 * (M' + x / p).choose (x / p):ℕ):ℤ):=by
  have ha:=choose_sub_id p M' hM hp.pos x
  have hb:=choose_add_id p M' x
  rw [show (p:ℤ)^t = ((p^t:ℕ):ℤ) by push_cast; ring,← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hN:((p:ZMod (p^t)) * (M':ZMod (p^t))) = 0:=by
    have:=(ZMod.natCast_eq_zero_iff (p * M') (p^t)).2 ht
    push_cast at this; exact this
  have ha2:=congrArg (Int.cast:ℤ → ZMod (p^t)) ha
  have hb2:=congrArg (Int.cast:ℤ → ZMod (p^t)) hb
  push_cast at ha2 hb2
  rw [hN] at ha2 hb2
  simp only [zero_sub,zero_add] at ha2 hb2
  have hQ:(∏ i ∈ (range (x + 1)).filter (fun i => ¬ p ∣ i),(-((i:ℕ):ZMod (p^t))))^2 =
      (∏ i ∈ (range (x + 1)).filter (fun i => ¬ p ∣ i),((i:ℕ):ZMod (p^t)))^2:=by
    rw [← prod_pow,← prod_pow]
    apply prod_congr rfl
    intro i _; ring
  have hu:=isUnit_F p t (x + 1) hp
  set P:=∏ i ∈ (range (x + 1)).filter (fun i => ¬ p ∣ i),((i:ℕ):ZMod (p^t))
  set Q:=∏ i ∈ (range (x + 1)).filter (fun i => ¬ p ∣ i),(-((i:ℕ):ZMod (p^t)))
  push_cast
  have : ((((p * M' - 1).choose x : ℕ) : ZMod (p ^ t)) ^ 2 * (((p * M' + x).choose x : ℕ) : ZMod (p ^ t))
      - (((M' - 1).choose (x / p):ℕ):ZMod (p^t))^2 * (((M' + x / p).choose (x / p):ℕ):ZMod (p^t)))
      * P^3 = 0:=by
    linear_combination ((((p * M' - 1).choose x : ℕ) : ZMod (p ^ t)) * P
        * (((p * M' + x).choose x:ℕ):ZMod (p^t)) * P
        + (((M' - 1).choose (x / p):ℕ):ZMod (p^t)) * Q * (((p * M' + x).choose x:ℕ):ZMod (p^t)) * P) * ha2
      + ((((M' - 1).choose (x / p):ℕ):ZMod (p^t)) * Q)^2 * hb2
      + (((M' - 1).choose (x / p):ℕ):ZMod (p^t))^2 * (((M' + x / p).choose (x / p):ℕ):ZMod (p^t)) * P * hQ
  exact ((hu.pow 3).mul_left_eq_zero).1 this
theorem pow_self_zero (p s:ℕ):(p:ZMod (p^s))^s = 0:=by
  rw [← Nat.cast_pow,ZMod.natCast_self]
theorem tele_base (p s m : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (G : ℕ → ZMod (p ^ s)) :
    ∑ j ∈ range (p^s * m),
      (if ¬ p ∣ j then (((j:ℕ):ZMod (p^s))⁻¹)^2 else 0) * G (j / p^s) = 0:=by
  rw [sum_mul_blocks]
  apply sum_eq_zero
  intro l _
  have hpos:0 < p^s:=pow_pos hp.pos s
  have e:∀ a ∈ range (p^s),(p^s * l + a) / p^s = l:=by
    intro a ha
    rw [Nat.mul_add_div hpos,Nat.div_eq_of_lt (mem_range.1 ha),add_zero]
  rw [sum_congr rfl (fun a ha => by rw [e a ha]),← sum_mul]
  obtain ⟨y,hy⟩:=blk p s s (p^s * l) 1 hp h5 le_rfl (dvd_mul_right _ _)
  rw [mul_one] at hy
  rw [hy,pow_self_zero,zero_mul,zero_mul]
theorem tele_step (p s m u : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hu : u + 1 ≤ s)
    (K:ℕ → ℕ → ZMod (p^s))
    (hK:∀ l,∃ z,K (m * p^(u + 1)) l - K (m * p^u) (l / p) = (p:ZMod (p^s))^(u + 1) * z) :
    ∑ j ∈ range (p^s * m),
      (if ¬ p ∣ j then (((j:ℕ):ZMod (p^s))⁻¹)^2 else 0) * K (m * p^(u + 1)) (j / p^(s - (u + 1))) =
    ∑ j ∈ range (p^s * m),
      (if ¬ p ∣ j then (((j:ℕ):ZMod (p^s))⁻¹)^2 else 0) * K (m * p^u) (j / p^(s - u)):=by
  rw [← sub_eq_zero,← sum_sub_distrib]
  have hN:p^s * m = p^(s - (u + 1)) * (m * p^(u + 1)):=by
    rw [mul_comm m,← mul_assoc,← pow_add,show s - (u + 1) + (u + 1) = s by omega]
  rw [hN,sum_mul_blocks]
  apply sum_eq_zero
  intro l _
  have hpos:0 < p^(s - (u + 1)):=pow_pos hp.pos _
  have e1:∀ a ∈ range (p^(s - (u + 1))),(p^(s - (u + 1)) * l + a) / p^(s - (u + 1)) = l:=by
    intro a ha
    rw [Nat.mul_add_div hpos,Nat.div_eq_of_lt (mem_range.1 ha),add_zero]
  have e2:∀ a ∈ range (p^(s - (u + 1))),(p^(s - (u + 1)) * l + a) / p^(s - u) = l / p:=by
    intro a ha
    rw [show s - u = s - (u + 1) + 1 by omega,pow_succ,← Nat.div_div_eq_div_mul,e1 a ha]
  rw [sum_congr rfl (fun a ha => by rw [← mul_sub,e1 a ha,e2 a ha]),← sum_mul]
  obtain ⟨z,hz⟩:=hK l
  obtain ⟨y,hy⟩:=blk p s (s - (u + 1)) (p^(s - (u + 1)) * l) 1 hp h5 (by omega) (dvd_mul_right _ _)
  rw [mul_one] at hy
  rw [hy,hz]
  calc (p : ZMod (p ^ s)) ^ (s - (u + 1)) * y * ((p : ZMod (p ^ s)) ^ (u + 1) * z)
      = (p:ZMod (p^s))^(s - (u + 1) + (u + 1)) * (y * z):=by rw [pow_add]; ring
    _ = 0:=by rw [show s - (u + 1) + (u + 1) = s by omega,pow_self_zero,zero_mul]
theorem telescope (p s m : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (K : ℕ → ℕ → ZMod (p ^ s))
    (hK:∀ u,u + 1 ≤ s → ∀ l,∃ z,
      K (m * p^(u + 1)) l - K (m * p^u) (l / p) = (p:ZMod (p^s))^(u + 1) * z) :
    ∑ j ∈ range (p^s * m),
      (if ¬ p ∣ j then (((j:ℕ):ZMod (p^s))⁻¹)^2 else 0) * K (m * p^s) j = 0:=by
  have key:∀ t,t ≤ s → ∑ j ∈ range (p^s * m),
      (if ¬ p ∣ j then (((j:ℕ):ZMod (p^s))⁻¹)^2 else 0) * K (m * p^t) (j / p^(s - t)) = 0:=by
    intro t
    induction t with
    | zero =>
      intro _
      simp only [pow_zero,mul_one,Nat.sub_zero]
      exact tele_base p s m hp h5 (K m)
    | succ u ih =>
      intro hu
      rw [tele_step p s m u hp h5 hu K (hK u hu)]
      exact ih (by omega)
  have:=key s le_rfl
  simpa using this
theorem pred_div_of_not_dvd (p j:ℕ) (hp:0 < p) (hj:¬ p ∣ j):(j - 1) / p = j / p:=by
  have h1:j % p ≠ 0:=fun h => hj (Nat.dvd_of_mod_eq_zero h)
  have h2:j % p < p:=Nat.mod_lt j hp
  have e:j - 1 = p * (j / p) + (j % p - 1):=by
    have:=Nat.div_add_mod j p
    generalize p * (j / p) = a at this ⊢
    generalize j % p = b at this h1 ⊢
    omega
  rw [e,Nat.mul_add_div hp,Nat.div_eq_of_lt (show j % p - 1 < p by omega),add_zero]
theorem K_rec_z (p M' t x E : ℕ) (hp : p.Prime) (hM : 0 < M') (ht : p ^ t ∣ p * M') :
    ∃ z:ZMod (p^E),
      ((((p * M' - 1).choose x)^2 * (p * M' + x).choose x:ℕ):ZMod (p^E)) =
        ((((M' - 1).choose (x / p)) ^ 2 * (M' + x / p).choose (x / p) : ℕ) : ZMod (p ^ E)) +
          (p:ZMod (p^E))^t * z:=by
  obtain ⟨z,hz⟩:=K_rec p M' t x hp hM ht
  refine ⟨(z:ZMod (p^E)),?_⟩
  have h2:=congrArg (Int.cast:ℤ → ZMod (p^E)) hz
  push_cast at h2 ⊢
  linear_combination h2
theorem X_zero (p s m : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hs : 1 ≤ s) (hm : 0 < m) :
    ∑ j ∈ (range (m * p^s + 1)).filter (fun j => ¬ p ∣ j),
      (((j : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 *
        ((((m * p^s - 1).choose (j - 1))^2 * (m * p^s + (j - 1)).choose (j - 1):ℕ):ZMod (p^s)) = 0:=by
  set K : ℕ → ℕ → ZMod (p ^ s) := fun n x => ((((n - 1).choose x) ^ 2 * (n + x).choose x : ℕ) : ZMod (p ^ s))
    with hKdef
  have hN:m * p^s = p * (m * p^(s - 1)):=by
    rw [mul_left_comm,← pow_succ',show s - 1 + 1 = s by omega]
  have hM':0 < m * p^(s - 1):=Nat.mul_pos hm (pow_pos hp.pos _)
  have hsN:p^s ∣ p * (m * p^(s - 1)):=by rw [← hN]; exact dvd_mul_left _ _
  have hshift:∀ j ∈ (range (m * p^s + 1)).filter (fun j => ¬ p ∣ j),
      (((j : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 *
        ((((m * p^s - 1).choose (j - 1))^2 * (m * p^s + (j - 1)).choose (j - 1):ℕ):ZMod (p^s)) =
      (if ¬ p ∣ j then (((j:ℕ):ZMod (p^s))⁻¹)^2 else 0) * K (m * p^s) j:=by
    intro j hj
    rw [mem_filter] at hj
    rw [if_pos hj.2]
    congr 1
    simp only [hKdef]
    obtain ⟨z1,h1⟩:=K_rec_z p (m * p^(s - 1)) s (j - 1) s hp hM' hsN
    obtain ⟨z2,h2⟩:=K_rec_z p (m * p^(s - 1)) s j s hp hM' hsN
    rw [← hN,pred_div_of_not_dvd p j hp.pos hj.2] at h1
    rw [← hN] at h2
    rw [h1,h2,pow_self_zero,zero_mul,zero_mul]
  rw [sum_congr rfl hshift]
  rw [sum_filter_of_ne (fun x _ hx => by
    by_contra hc
    exact hx (by rw [if_neg (not_not.2 hc),zero_mul]))]
  rw [sum_range_succ,if_neg (not_not.2 (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) m)),
    zero_mul,add_zero]
  rw [show range (m * p^s) = range (p^s * m) by rw [mul_comm]]
  apply telescope p s m hp h5 K
  intro u hu l
  obtain ⟨z, hz⟩ := K_rec_z p (m * p ^ u) (u + 1) l s hp (Nat.mul_pos hm (pow_pos hp.pos _))
    (by rw [mul_left_comm,← pow_succ']; exact dvd_mul_left _ _)
  refine ⟨z,?_⟩
  simp only [hKdef]
  rw [show m * p^(u + 1) = p * (m * p^u) by rw [mul_left_comm,← pow_succ'],hz]
  ring
theorem pk_pred_div (p k:ℕ) (hp:0 < p) (hk:0 < k):(p * k - 1) / p = k - 1:=by
  obtain ⟨k',rfl⟩:∃ k',k = k' + 1:=⟨k - 1,by omega⟩
  rw [show p * (k' + 1) - 1 = p * k' + (p - 1) by rw [mul_add,mul_one]; omega,
    Nat.mul_add_div hp,Nat.div_eq_of_lt (by omega:p - 1 < p)]
  simp
theorem cq_id (p M k : ℕ) (hp : 0 < p) (hM : 0 < M) (hk : 0 < k) :
    (((p * M).choose (p * k):ℕ):ℤ) * ∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i),(i:ℤ) =
      ((M.choose k:ℕ):ℤ) * ∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i),((p:ℤ) * M - (i:ℤ)):=by
  have hpk:0 < p * k:=Nat.mul_pos hp hk
  have hpM:0 < p * M:=Nat.mul_pos hp hM
  have ha:=choose_sub_id p M hM hp (p * k - 1)
  rw [show p * k - 1 + 1 = p * k by omega,pk_pred_div p k hp hk] at ha
  set F:=∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i),(i:ℤ)
  set Q:=∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i),((p:ℤ) * M - (i:ℤ))
  have e1:=Nat.add_one_mul_choose_eq (p * M - 1) (p * k - 1)
  rw [show p * M - 1 + 1 = p * M by omega,show p * k - 1 + 1 = p * k by omega] at e1
  have e2:=Nat.add_one_mul_choose_eq (M - 1) (k - 1)
  rw [show M - 1 + 1 = M by omega,show k - 1 + 1 = k by omega] at e2
  have e1':((p:ℤ) * M) * (((p * M - 1).choose (p * k - 1):ℕ):ℤ) =
      (((p * M).choose (p * k):ℕ):ℤ) * ((p:ℤ) * k):=by exact_mod_cast e1
  have e2':(M:ℤ) * (((M - 1).choose (k - 1):ℕ):ℤ) = ((M.choose k:ℕ):ℤ) * (k:ℤ):=by
    exact_mod_cast e2
  have hne:(p:ℤ) * k ≠ 0:=by
    have:(0:ℤ) < p * k:=by exact_mod_cast hpk
    omega
  apply mul_right_cancel₀ hne
  linear_combination (-F) * e1' + ((p:ℤ) * Q) * e2' + ((p:ℤ) * M) * ha
theorem cr_id (p M k : ℕ) (hp : 0 < p) (hk : 0 < k) :
    (((p * M + (p * k - 1)).choose (p * k - 1) : ℕ) : ℤ) *
        ∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i),(i:ℤ) =
      (((M + (k - 1)).choose (k - 1) : ℕ) : ℤ) *
        ∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i),((p:ℤ) * M + (i:ℤ)):=by
  have hpk:0 < p * k:=Nat.mul_pos hp hk
  have hb:=choose_add_id p M (p * k - 1)
  rw [show p * k - 1 + 1 = p * k by omega,pk_pred_div p k hp hk] at hb
  exact hb
theorem choose_shift (N k:ℕ) (hk:0 < k):(N + k - 1).choose N = (N + (k - 1)).choose (k - 1):=by
  rw [show N + k - 1 = N + (k - 1) by omega,Nat.choose_symm_add]
theorem v_term_id (p M k : ℕ) (hp : 0 < p) (hM : 0 < M) (hk : 0 < k) :
    ((((p * M).choose (p * k)) ^ 2 * (p * M + p * k - 1).choose (p * M) : ℕ) : ℤ) *
        (∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i),(i:ℤ))^3 =
      (((M.choose k) ^ 2 * (M + k - 1).choose M : ℕ) : ℤ) *
        (∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i),((p:ℤ) * M - (i:ℤ)))^2 *
        ∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i),((p:ℤ) * M + (i:ℤ)):=by
  have hpk:0 < p * k:=Nat.mul_pos hp hk
  have hc:=cq_id p M k hp hM hk
  have hd:=cr_id p M k hp hk
  rw [choose_shift (p * M) (p * k) hpk,choose_shift M k hk]
  set F:=∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i),(i:ℤ)
  set Q:=∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i),((p:ℤ) * M - (i:ℤ))
  set R:=∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i),((p:ℤ) * M + (i:ℤ))
  push_cast
  linear_combination ((((p * M).choose (p * k) : ℕ) : ℤ) * F + ((M.choose k : ℕ) : ℤ) * Q) *
      (((p * M + (p * k - 1)).choose (p * k - 1):ℕ):ℤ) * F * hc
    + ((M.choose k:ℕ):ℤ)^2 * Q^2 * hd
theorem v_zero (N:ℕ) (hN:0 < N):(N.choose 0)^2 * (N + 0 - 1).choose N = 0:=by
  rw [Nat.choose_eq_zero_of_lt (by omega:N + 0 - 1 < N),mul_zero]
theorem partA (p s M k : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hs : 1 ≤ s) (hM : 0 < M)
    (hMs:p^(s - 1) ∣ M) :
    (p : ℤ) ^ (3 * s) ∣
      ((((p * M).choose (p * k)) ^ 2 * (p * M + p * k - 1).choose (p * M) : ℕ) : ℤ) -
        (((M.choose k)^2 * (M + k - 1).choose M:ℕ):ℤ):=by
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · subst hk0
    rw [mul_zero,v_zero (p * M) (Nat.mul_pos hp.pos hM),v_zero M hM]
    simp
  obtain ⟨a,k',hk',hkk⟩:=Nat.exists_eq_pow_mul_and_not_dvd hk0.ne' p hp.one_lt.ne'
  set σ:=min (a + 1) s with hσ
  have hσ1:1 ≤ σ:=by omega
  have hσs:σ ≤ s:=by omega
  have hid:=v_term_id p M k hp.pos hM hk0
  have hpk:p * k = p^σ * (p^(a + 1 - σ) * k'):=by
    rw [hkk,← mul_assoc (p^σ),← pow_add,show σ + (a + 1 - σ) = a + 1 by omega,pow_succ]; ring
  rw [hpk] at hid
  set U:=(range (p^σ * (p^(a + 1 - σ) * k'))).filter (fun i => ¬ p ∣ i) with hU
  set F:=∏ i ∈ U,(i:ℤ) with hF
  set Q:=∏ i ∈ U,((p:ℤ) * M - (i:ℤ)) with hQ
  set R:=∏ i ∈ U,((p:ℤ) * M + (i:ℤ)) with hR
  set Q':=∏ i ∈ U,(-((p:ℤ) * M) + (i:ℤ)) with hQ'
  have hQQ:Q^2 = Q'^2:=by
    rw [hQ,hQ',← prod_pow,← prod_pow]
    apply prod_congr rfl
    intro i _; ring
  have hpsN:(p:ℤ)^s ∣ (p:ℤ) * M:=by
    obtain ⟨d,hd⟩:=hMs
    refine ⟨d,?_⟩
    rw [hd]; push_cast
    rw [← mul_assoc,← pow_succ',show s - 1 + 1 = s by omega]
  have hpσN:(p:ℤ)^σ ∣ (p:ℤ) * M:=(pow_dvd_pow (p:ℤ) hσs).trans hpsN
  have hpσY:(p:ℤ)^σ ∣ (((p^σ * (p^(a + 1 - σ) * k')):ℕ):ℤ):=by
    push_cast; exact dvd_mul_right _ _
  have hpX:(p:ℤ) ∣ (p:ℤ) * M:=dvd_mul_right _ _
  have hR' := core_gen p (s + 2 * σ) (s + σ) σ (p ^ (a + 1 - σ) * k') hp h5 ((p : ℤ) * M) hpX
    hσ1 (by omega) (by omega) (by omega)
    (by rw [pow_add]; exact mul_dvd_mul hpsN (dvd_add hpσN hpσY))
  have hQ'' := core_gen p (s + 2 * σ) (s + σ) σ (p ^ (a + 1 - σ) * k') hp h5 (-((p : ℤ) * M))
    ((dvd_neg).2 hpX) hσ1 (by omega) (by omega) (by omega)
    (by rw [pow_add]; exact mul_dvd_mul ((dvd_neg).2 hpsN) (dvd_add ((dvd_neg).2 hpσN) hpσY))
  rw [← hU,← hF] at hR' hQ''
  rw [← hR] at hR'
  rw [← hQ'] at hQ''
  have hmain:(p:ℤ)^(s + 2 * σ) ∣ Q^2 * R - F^3:=by
    have:Q^2 * R - F^3 = (Q' - F) * ((Q' + F) * R) + F^2 * (R - F):=by rw [hQQ]; ring
    rw [this]
    exact dvd_add (Dvd.dvd.mul_right hQ'' _) (Dvd.dvd.mul_left hR' _)
  have htM:(p:ℤ)^(2 * (s - σ)) ∣ (((M.choose k)^2 * (M + k - 1).choose M:ℕ):ℤ):=by
    rcases eq_or_lt_of_le hσs with heq | hlt
    · rw [heq,Nat.sub_self,mul_zero,pow_zero]; exact one_dvd _
    have hsplit:s - 1 = a + (s - σ):=by omega
    have hMs':p^(a + (s - σ)) ∣ M:=hsplit ▸ hMs
    have h1:p^(s - σ) ∣ M.choose k:=by
      have e:=Nat.add_one_mul_choose_eq (M - 1) (k - 1)
      rw [show M - 1 + 1 = M by omega,show k - 1 + 1 = k by omega] at e
      refine pow_dvd_of_mul (a:=a) (k':=k') hp ?_ hk'
      rw [← hkk,← e]
      exact Dvd.dvd.mul_right hMs' _
    have h3:p^(2 * (s - σ)) ∣ (M.choose k)^2 * (M + k - 1).choose M:=by
      rw [mul_comm 2 (s - σ),pow_mul]
      exact Dvd.dvd.mul_right (pow_dvd_pow_of_dvd h1 2) _
    exact_mod_cast Int.natCast_dvd_natCast.2 h3
  have htot : (p : ℤ) ^ (3 * s) ∣
      (((((p * M).choose (p * k)) ^ 2 * (p * M + p * k - 1).choose (p * M) : ℕ) : ℤ) -
        (((M.choose k)^2 * (M + k - 1).choose M:ℕ):ℤ)) * F^3:=by
    rw [show 3 * s = 2 * (s - σ) + (s + 2 * σ) by omega,pow_add]
    rw [hpk]
    have : (((((p * M).choose (p ^ σ * (p ^ (a + 1 - σ) * k'))) ^ 2 *
          (p * M + p^σ * (p^(a + 1 - σ) * k') - 1).choose (p * M):ℕ):ℤ) -
        (((M.choose k)^2 * (M + k - 1).choose M:ℕ):ℤ)) * F^3 =
        (((M.choose k)^2 * (M + k - 1).choose M:ℕ):ℤ) * (Q^2 * R - F^3):=by
      rw [sub_mul,hid]; ring
    rw [this]
    exact mul_dvd_mul htM hmain
  have hcop:IsCoprime (F^3) ((p:ℤ)^(3 * s)):=by
    have:=int_coprime_F p (3 * s) (p^σ * (p^(a + 1 - σ) * k')) hp
    rw [← hU,← hF] at this
    exact this.pow_left
  exact hcop.symm.dvd_of_dvd_mul_right htot
theorem term_modE (p M k E : ℕ) (hp : p.Prime) (hM : 0 < M) (hE : p ^ E ∣ p * M) :
    ((p ^ E : ℕ) : ℤ) ∣
      ((((p * M).choose (p * k)) ^ 2 * (p * M + p * k - 1).choose (p * M) : ℕ) : ℤ) -
        (((M.choose k)^2 * (M + k - 1).choose M:ℕ):ℤ):=by
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · subst hk0
    rw [mul_zero,v_zero (p * M) (Nat.mul_pos hp.pos hM),v_zero M hM]
    simp
  have hid:=v_term_id p M k hp.pos hM hk0
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hN:((p:ZMod (p^E)) * (M:ZMod (p^E))) = 0:=by
    have:=(ZMod.natCast_eq_zero_iff (p * M) (p^E)).2 hE
    push_cast at this; exact this
  have h2:=congrArg (Int.cast:ℤ → ZMod (p^E)) hid
  push_cast at h2
  rw [hN] at h2
  simp only [zero_sub,zero_add] at h2
  have hQ:(∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i),(-((i:ℕ):ZMod (p^E))))^2 =
      (∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i),((i:ℕ):ZMod (p^E)))^2:=by
    rw [← prod_pow,← prod_pow]
    apply prod_congr rfl
    intro i _
    ring
  rw [hQ] at h2
  have hu:=isUnit_F p E (p * k) hp
  set F:=∏ i ∈ (range (p * k)).filter (fun i => ¬ p ∣ i),((i:ℕ):ZMod (p^E))
  have hu3:IsUnit (F^3):=hu.pow 3
  push_cast
  have : ((((p * M).choose (p * k) : ℕ) : ZMod (p ^ E)) ^ 2 *
        (((p * M + p * k - 1).choose (p * M):ℕ):ZMod (p^E))
      - ((M.choose k:ℕ):ZMod (p^E))^2 * (((M + k - 1).choose M:ℕ):ZMod (p^E))) * F^3 = 0:=by
    linear_combination h2
  exact (hu3.mul_left_eq_zero).1 this
theorem v_id (N j : ℕ) (hj : 0 < j) :
    (((N.choose j)^2 * (N + j - 1).choose N:ℕ):ℤ) * (j:ℤ)^2 =
      (N:ℤ)^2 * ((((N - 1).choose (j - 1))^2 * (N + (j - 1)).choose (j - 1):ℕ):ℤ):=by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    rw [Nat.choose_eq_zero_of_lt hj]
    simp
  have a:=Nat.add_one_mul_choose_eq (N - 1) (j - 1)
  rw [show N - 1 + 1 = N by omega,show j - 1 + 1 = j by omega] at a
  have a':(N:ℤ) * (((N - 1).choose (j - 1):ℕ):ℤ) = ((N.choose j:ℕ):ℤ) * (j:ℤ):=by
    exact_mod_cast a
  rw [choose_shift N j hj]
  push_cast
  linear_combination (-((((N + (j - 1)).choose (j - 1) : ℕ) : ℤ)) *
    (((N.choose j:ℕ):ℤ) * (j:ℤ) + (N:ℤ) * (((N - 1).choose (j - 1):ℕ):ℤ))) * a'
theorem G0 (p s m : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hs : 1 ≤ s) (hm : 0 < m) :
    (p:ℤ)^(3 * s) ∣ ∑ j ∈ (range (m * p^s + 1)).filter (fun j => ¬ p ∣ j),
      ((((m * p^s).choose j)^2 * (m * p^s + j - 1).choose (m * p^s):ℕ):ℤ):=by
  rw [show (p:ℤ)^(3 * s) = ((p^(3 * s):ℕ):ℤ) by push_cast; rfl,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sum]
  simp only [Int.cast_natCast]
  set X:ZMod (p^(3 * s)):=∑ j ∈ (range (m * p^s + 1)).filter (fun j => ¬ p ∣ j),
      (((j : ℕ) : ZMod (p ^ (3 * s)))⁻¹) ^ 2 *
        ((((m * p ^ s - 1).choose (j - 1)) ^ 2 * (m * p ^ s + (j - 1)).choose (j - 1) : ℕ) :
          ZMod (p^(3 * s))) with hXdef
  have hX:ZMod.castHom (pow_dvd_pow p (by omega:s ≤ 3 * s)) (ZMod (p^s)) X = 0:=by
    rw [hXdef,map_sum]
    rw [← X_zero p s m hp h5 hs hm]
    apply sum_congr rfl
    intro j hj
    rw [mem_filter] at hj
    rw [map_mul,map_pow,cast_inv p (3 * s) s j hp (by omega) hj.2,map_natCast]
  obtain ⟨y,hy⟩:=ker_mul p (3 * s) s hp (by omega) X hX
  have hNz:((m * p^s:ℕ):ZMod (p^(3 * s))) = (m:ZMod (p^(3 * s))) * (p:ZMod (p^(3 * s)))^s:=by
    push_cast; ring
  have hterm:∀ j ∈ (range (m * p^s + 1)).filter (fun j => ¬ p ∣ j),
      ((((m * p^s).choose j)^2 * (m * p^s + j - 1).choose (m * p^s):ℕ):ZMod (p^(3 * s))) =
      ((m * p ^ s : ℕ) : ZMod (p ^ (3 * s))) ^ 2 * ((((j : ℕ) : ZMod (p ^ (3 * s)))⁻¹) ^ 2 *
        ((((m * p ^ s - 1).choose (j - 1)) ^ 2 * (m * p ^ s + (j - 1)).choose (j - 1) : ℕ) :
          ZMod (p^(3 * s)))):=by
    intro j hj
    rw [mem_filter] at hj
    have hj0:0 < j:=Nat.pos_of_ne_zero (fun h => hj.2 (h ▸ dvd_zero p))
    have h:=congrArg (Int.cast:ℤ → ZMod (p^(3 * s))) (v_id (m * p^s) j hj0)
    simp only [Int.cast_mul,Int.cast_pow,Int.cast_natCast] at h
    have hu:((j:ℕ):ZMod (p^(3 * s))) * ((j:ℕ):ZMod (p^(3 * s)))⁻¹ = 1 :=
      ZMod.coe_mul_inv_eq_one j (coprime_of_not_dvd hp hj.2 _)
    set T := ((((m * p ^ s).choose j) ^ 2 * (m * p ^ s + j - 1).choose (m * p ^ s) : ℕ) :
        ZMod (p^(3 * s)))
    set Kc := ((((m * p ^ s - 1).choose (j - 1)) ^ 2 * (m * p ^ s + (j - 1)).choose (j - 1) : ℕ) :
          ZMod (p^(3 * s)))
    set Nz:=((m * p^s:ℕ):ZMod (p^(3 * s)))
    set J:=((j:ℕ):ZMod (p^(3 * s)))
    linear_combination (-T * (J * J⁻¹ + 1)) * hu + (J⁻¹)^2 * h
  rw [sum_congr rfl hterm,← mul_sum,← hXdef,hy,hNz]
  have h0:(p:ZMod (p^(3 * s)))^(3 * s) = 0:=pow_self_zero p (3 * s)
  calc ((m : ZMod (p ^ (3 * s))) * (p : ZMod (p ^ (3 * s))) ^ s) ^ 2 * ((p : ZMod (p ^ (3 * s))) ^ s * y)
      = (p:ZMod (p^(3 * s)))^(3 * s) * ((m:ZMod (p^(3 * s)))^2 * y):=by ring
    _ = 0:=by rw [h0,zero_mul]
theorem seed_strong (p s m : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hs : 1 ≤ s) (hm : 0 < m) :
    (p : ℤ) ^ (3 * s) ∣
      ((∑ j ∈ range (m * p^s + 1),
          ((m * p^s).choose j)^2 * (m * p^s + j - 1).choose (m * p^s):ℕ):ℤ) -
      ((∑ j ∈ range (m * p^(s - 1) + 1),
          ((m * p^(s - 1)).choose j)^2 * (m * p^(s - 1) + j - 1).choose (m * p^(s - 1))
         :ℕ):ℤ):=by
  have hG:=G0 p s m hp h5 hs hm
  set M:=m * p^(s - 1) with hMdef
  have hM:0 < M:=Nat.mul_pos hm (pow_pos hp.pos _)
  have hN:m * p^s = p * M:=by
    rw [hMdef,mul_left_comm,← pow_succ',show s - 1 + 1 = s by omega]
  rw [hN] at hG ⊢
  rw [Nat.cast_sum,Nat.cast_sum,
    split_sum p M hp.pos (fun j => ((((p * M).choose j)^2 * (p * M + j - 1).choose (p * M):ℕ):ℤ))]
  rw [show ∀ a b c:ℤ,a + b - c = (a - c) + b by intros; ring,← sum_sub_distrib]
  refine dvd_add (dvd_sum fun k _ => ?_) hG
  exact partA p s M k hp h5 hs hM (dvd_mul_left _ _)
theorem seed_modE (p M E : ℕ) (hp : p.Prime) (hM : 0 < M) (hE : p ^ E ∣ p * M) :
    ((p ^ E : ℕ) : ℤ) ∣
      ((∑ j ∈ range (p * M + 1),((p * M).choose j)^2 * (p * M + j - 1).choose (p * M):ℕ):ℤ) -
      ((∑ j ∈ range (M + 1),(M.choose j)^2 * (M + j - 1).choose M:ℕ):ℤ):=by
  rw [Nat.cast_sum,Nat.cast_sum,
    split_sum p M hp.pos (fun j => ((((p * M).choose j)^2 * (p * M + j - 1).choose (p * M):ℕ):ℤ))]
  rw [show ∀ a b c:ℤ,a + b - c = (a - c) + b by intros; ring,← sum_sub_distrib]
  apply dvd_add
  · apply dvd_sum
    intro k _
    exact term_modE p M k E hp hM hE
  · apply dvd_sum
    intro j hj
    rw [mem_filter] at hj
    have:=term_unit p (p * M) j E hp hj.2 hE
    have h':((p^E:ℕ):ℤ) ∣ (((p * M).choose j:ℕ):ℤ):=Int.natCast_dvd_natCast.2 this
    push_cast at h' ⊢
    exact Dvd.dvd.mul_right (dvd_pow h' two_ne_zero) _
theorem tele_term (n x : ℕ) :
    ((n.choose (x + 1) * (n + 1).choose (x + 1) * (n + (x + 1) + 1).choose (x + 1) : ℕ) : ℚ) -
      ((((n + 1).choose (x + 1))^2 * (n + 1 + (x + 1) - 1).choose (n + 1):ℕ):ℚ) =
    ((((n.choose (x + 1)) ^ 2 * (n + 1 + (x + 1)).choose (x + 1)) : ℕ) : ℚ) -
      ((((n.choose x)^2 * (n + 1 + x).choose x):ℕ):ℚ):=by
  have f1:=Nat.add_one_mul_choose_eq n x
  have f2:=ch_succ_int n x
  have f3:=Nat.add_one_mul_choose_eq (n + 1 + x) x
  have f4:(n + 1 + (x + 1) - 1).choose (n + 1) = (n + 1 + x).choose x:=by
    rw [show n + 1 + (x + 1) - 1 = n + 1 + x by omega,Nat.choose_symm_add]
  rw [f4,show n + (x + 1) + 1 = n + 1 + x + 1 by ring,show n + 1 + (x + 1) = n + 1 + x + 1 by ring]
  have hx:((x:ℚ) + 1) ≠ 0:=by positivity
  have g1:(((n + 1).choose (x + 1):ℕ):ℚ) = ((n:ℚ) + 1) * ((n.choose x:ℕ):ℚ) / ((x:ℚ) + 1):=by
    rw [eq_div_iff hx]
    have:=congrArg (fun t:ℕ => (t:ℚ)) f1
    push_cast at this
    linarith
  have g2:((n.choose (x + 1):ℕ):ℚ) = ((n.choose x:ℕ):ℚ) * ((n:ℚ) - x) / ((x:ℚ) + 1):=by
    rw [eq_div_iff hx]
    have:=congrArg (fun t:ℤ => (t:ℚ)) f2
    push_cast at this
    linarith
  have g3:(((n + 1 + x + 1).choose (x + 1):ℕ):ℚ) =
      ((n:ℚ) + 1 + x + 1) * (((n + 1 + x).choose x:ℕ):ℚ) / ((x:ℚ) + 1):=by
    rw [eq_div_iff hx]
    have:=congrArg (fun t:ℕ => (t:ℚ)) f3
    push_cast at this
    linarith
  push_cast
  rw [g1,g2,g3]
  field_simp
  ring
theorem c_eq (n:ℕ):((BalaAux.crystalBall n:ℕ):ℚ) =
    ∑ j ∈ range (n + 1 + 1),((((n + 1).choose j)^2 * (n + 1 + j - 1).choose (n + 1):ℕ):ℚ):=by
  have step:∀ L:ℕ,∑ k ∈ range (L + 1),
      (((n.choose k * (n + 1).choose k * (n + k + 1).choose k : ℕ) : ℚ) -
        ((((n + 1).choose k)^2 * (n + 1 + k - 1).choose (n + 1):ℕ):ℚ)) =
      ((((n.choose L)^2 * (n + 1 + L).choose L):ℕ):ℚ):=by
    intro L
    induction L with
    | zero =>
      simp
    | succ x ih =>
      rw [sum_range_succ,ih,tele_term n x]
      ring
  have h:=step (n + 1)
  rw [Nat.choose_eq_zero_of_lt (show n < n + 1 by omega),sum_sub_distrib] at h
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul,Nat.cast_zero] at h
  rw [sub_eq_zero] at h
  rw [← h,sum_range_succ,Nat.choose_eq_zero_of_lt (show n < n + 1 by omega)]
  unfold BalaAux.crystalBall
  push_cast
  ring
theorem c_eq_int (N:ℕ) (hN:0 < N):((BalaAux.crystalBall (N - 1):ℕ):ℤ) =
    ((∑ j ∈ range (N + 1),(N.choose j)^2 * (N + j - 1).choose N:ℕ):ℤ):=by
  obtain ⟨n,rfl⟩:∃ n,N = n + 1:=⟨N - 1,by omega⟩
  rw [Nat.add_sub_cancel]
  have:=c_eq n
  exact_mod_cast this
theorem seed_full : ∀ p : ℕ, p.Prime → 3 ≤ p → ∀ m s : ℕ, 0 < m → 0 < s →
    (p : ℤ) ^ (if 7 ≤ p then 3 * s else s) ∣
      (BalaAux.crystalBall (m * p^s - 1):ℤ) - (BalaAux.crystalBall (m * p^(s - 1) - 1):ℤ):=by
  intro p hp _ m s hm hs
  have hN1:0 < m * p^s:=Nat.mul_pos hm (pow_pos hp.pos _)
  have hM:0 < m * p^(s - 1):=Nat.mul_pos hm (pow_pos hp.pos _)
  rw [c_eq_int _ hN1,c_eq_int _ hM]
  split_ifs with h7
  · exact seed_strong p s m hp (by omega) hs hm
  · have hN:m * p^s = p * (m * p^(s - 1)):=by
      rw [mul_left_comm,← pow_succ',show s - 1 + 1 = s by omega]
    have:=seed_modE p (m * p^(s - 1)) s hp hM (by rw [← hN]; exact dvd_mul_left _ _)
    rw [← hN] at this
    exact_mod_cast this
end BalaAux.Cseed
namespace BalaAux.Five
open PowerSeries Finset OMA.SisterSeed OMA.SisterRank1 OMA.SisterKappa
open scoped Nat
theorem aa_ex:∃ f:ℕ → ℤ,∀ n,f n = ((BalaAux.crystalBall (n - 1):ℕ):ℤ) :=
  ⟨fun n => ((BalaAux.crystalBall (n - 1):ℕ):ℤ),fun _ => rfl⟩
theorem aa_def (n:ℕ):(Classical.choose aa_ex) n = ((BalaAux.crystalBall (n - 1):ℕ):ℤ) :=
  Classical.choose_spec aa_ex n
theorem Ha_ex:∃ f:ℕ → ℕ → ℚ,∀ n:ℕ,f n 0 = 0 ∧ ∀ k:ℕ,f n (k + 1) = 4 * (n.choose k:ℚ)^2 * ((n + k + 1).choose k:ℚ) :=
  ⟨fun n k => match k with
    | 0 => 0
    | k + 1 => 4 * (n.choose k:ℚ)^2 * ((n + k + 1).choose k:ℚ),fun _ => ⟨rfl,fun _ => rfl⟩⟩
theorem Ha_zero (n:ℕ):Classical.choose Ha_ex n 0 = 0:=(Classical.choose_spec Ha_ex n).1
theorem Ha_succ (n k:ℕ):Classical.choose Ha_ex n (k + 1) = 4 * (n.choose k:ℚ)^2 * ((n + k + 1).choose k:ℚ) :=
  (Classical.choose_spec Ha_ex n).2 k
theorem ha_term (n k : ℕ) :
    5 * (n.choose k : ℚ) * ((n + 1).choose k : ℚ) * ((n + k + 1).choose k : ℚ)
      - 2 * ((n + 1).choose k:ℚ)^2 * ((n + 1 + k).choose k:ℚ)
      + (n.choose k:ℚ)^2 * ((n + k).choose k:ℚ)
      = (Classical.choose Ha_ex) n (k + 1) - (Classical.choose Ha_ex) n k:=by
  rcases k with _ | j
  · simp [Ha_zero,Ha_succ]; ring
  · simp only [Ha_zero, Ha_succ]
    rcases (by omega:j + 1 ≤ n ∨ j = n ∨ n + 1 ≤ j) with h | h | h
    · obtain ⟨t, ht⟩ : ∃ t, n = j + 1 + t := ⟨n - (j + 1), by omega⟩
      rw [cq (n + 1) (j + 1) (t + 1) (by omega),cq n (j + 1) t (by omega),
        cq (n + (j + 1)) (j + 1) n (by omega),cq (n + 1 + (j + 1)) (j + 1) (n + 1) (by omega),
        cq (n + (j + 1) + 1) (j + 1) (n + 1) (by omega),cq n j (t + 1) (by omega),
        cq (n + j + 1) j (n + 1) (by omega)]
      rw [f1 (n + 1) n rfl,f1 (j + 1) j rfl,f1 (t + 1) t rfl,
        f2 (n + 1 + (j + 1)) (n + j) (by omega),f2 (n + (j + 1) + 1) (n + j) (by omega),
        f1 (n + (j + 1)) (n + j) (by omega),f1 (n + j + 1) (n + j) (by omega)]
      have hq:(n:ℚ) = (j:ℚ) + 1 + (t:ℚ):=by rw [ht]; push_cast; ring
      have h1:(n !:ℚ) ≠ 0:=by positivity
      have h2:(t !:ℚ) ≠ 0:=by positivity
      have h3:(j !:ℚ) ≠ 0:=by positivity
      have h4:((n + j) !:ℚ) ≠ 0:=by positivity
      push_cast
      rw [hq]
      field_simp
      ring
    · subst h
      rw [Nat.choose_eq_zero_of_lt (by omega:j < j + 1)]
      simp only [Nat.choose_self]
      rw [cq (j + 1 + (j + 1)) (j + 1) (j + 1) (by omega),cq (j + j + 1) j (j + 1) (by omega)]
      rw [f2 (j + 1 + (j + 1)) (j + j) (by omega),f1 (j + j + 1) (j + j) (by omega),
        f1 (j + 1) j rfl]
      have h1:(j !:ℚ) ≠ 0:=by positivity
      have h4:((j + j) !:ℚ) ≠ 0:=by positivity
      push_cast
      field_simp
      ring
    · rw [Nat.choose_eq_zero_of_lt (by omega:n + 1 < j + 1),
        Nat.choose_eq_zero_of_lt (by omega:n < j + 1),
        Nat.choose_eq_zero_of_lt (by omega:n < j)]
      simp
theorem c_q (n : ℕ) :
    ((BalaAux.crystalBall n:ℕ):ℚ) = ∑ k ∈ range (n + 2),
      (n.choose k:ℚ) * ((n + 1).choose k:ℚ) * ((n + k + 1).choose k:ℚ):=by
  rw [sum_range_succ,Nat.choose_eq_zero_of_lt (by omega:n < n + 1)]
  simp only [BalaAux.crystalBall]
  push_cast
  ring
theorem five_a (n:ℕ):5 * ((BalaAux.crystalBall n:ℕ):ℤ) = 2 * (Classical.choose bb_ex) (n + 1) - (Classical.choose bb_ex) n:=by
  have hq:5 * (((BalaAux.crystalBall n:ℕ):ℤ):ℚ) - 2 * (((Classical.choose bb_ex) (n + 1):ℤ):ℚ) + (((Classical.choose bb_ex) n:ℤ):ℚ) = 0:=by
    have hs:∑ k ∈ range (n + 2),
        (5 * (n.choose k:ℚ) * ((n + 1).choose k:ℚ) * ((n + k + 1).choose k:ℚ)
        - 2 * ((n + 1).choose k:ℚ)^2 * ((n + 1 + k).choose k:ℚ)
        + (n.choose k:ℚ)^2 * ((n + k).choose k:ℚ)) = 0:=by
      rw [sum_congr rfl (fun k _ => ha_term n k),sum_range_sub]
      simp [Ha_zero,Ha_succ]
    rw [Int.cast_natCast,c_q,bb_q (n + 1) (n + 2) (by omega),bb_q n (n + 2) (by omega),← hs,mul_sum,mul_sum,
      ← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    ring
  have:((5 * ((BalaAux.crystalBall n:ℕ):ℤ) - 2 * (Classical.choose bb_ex) (n + 1) + (Classical.choose bb_ex) n:ℤ):ℚ) = 0:=by
    push_cast; push_cast at hq; linarith
  have:=(Int.cast_eq_zero).1 this
  linear_combination this
theorem two_a (n : ℕ) (hn : 1 ≤ n) :
    2 * (Classical.choose aa_ex) n = (Classical.choose bb_ex) n - (Classical.choose cc_ex) n:=by
  obtain ⟨m,rfl⟩:∃ m,n = m + 1:=⟨n - 1,by omega⟩
  have h1:=five_a m
  have h2:=five_c m
  rw [aa_def,show m + 1 - 1 = m by omega]
  omega
end BalaAux.Five
/- moment.Interior -/
section
open Finset
namespace A362728.Deform
namespace FilePrivate_moment_Interior
end FilePrivate_moment_Interior
open FilePrivate_moment_Interior
variable {R:Type*} [CommRing R]
end A362728.Deform
end
section
open Finset
namespace A362728.HeightTwo.Terminating
namespace FilePrivate_heighttwo_structural_Terminating
end FilePrivate_heighttwo_structural_Terminating
open FilePrivate_heighttwo_structural_Terminating
variable {R:Type*} [CommRing R]
end A362728.HeightTwo.Terminating
end
namespace Bala
noncomputable section
def Intg (p:ℕ) (u:ℚ):Prop :=
  ∃ a b:ℤ,¬ (p:ℤ) ∣ b ∧ (b:ℚ) * u = a
variable {p:ℕ} [Fact p.Prime] {a b c t:ℚ}
lemma pp:p.Prime:=Fact.out
lemma ppz:Prime (p:ℤ):=Nat.prime_iff_prime_int.mp pp
lemma pn:(p:ℚ) ≠ 0:=by exact_mod_cast (pp (p:=p)).ne_zero
lemma iz (n:ℤ):Intg p n:=⟨n,1,(ppz (p:=p)).not_dvd_one,by simp⟩
lemma inat (n:ℕ):Intg p n:=by exact_mod_cast (iz (p:=p) (n:ℤ))
lemma izero:Intg p 0:=by simpa using (iz (p:=p) 0)
lemma ione:Intg p 1:=by simpa using (iz (p:=p) 1)
lemma ndmul {a b : ℤ} (ha : ¬ (p : ℤ) ∣ a) (hb : ¬ (p : ℤ) ∣ b) :
    ¬ (p:ℤ) ∣ a*b:=fun h => ((ppz (p:=p)).dvd_or_dvd h).elim ha hb
lemma Intg.add (ha:Intg p a) (hb:Intg p b):Intg p (a+b):=by
  obtain ⟨A,B,h,h'⟩:=ha
  obtain ⟨C,D,k,k'⟩:=hb
  refine ⟨A*D+B*C,B*D,ndmul h k,?_⟩
  push_cast
  linear_combination D*h' + B*k'
lemma Intg.neg (ha:Intg p a):Intg p (-a):=by
  obtain ⟨A,B,h,h'⟩:=ha
  exact ⟨-A,B,h,by rw [mul_neg,h',Int.cast_neg]⟩
lemma Intg.sub (ha:Intg p a) (hb:Intg p b):Intg p (a-b) :=
  by rw [sub_eq_add_neg]; exact ha.add hb.neg
lemma Intg.mul (ha:Intg p a) (hb:Intg p b):Intg p (a*b):=by
  obtain ⟨A,B,h,h'⟩:=ha
  obtain ⟨C,D,k,k'⟩:=hb
  refine ⟨A*C,B*D,ndmul h k,?_⟩
  push_cast
  rw [← h',← k']; ring
lemma Intg.pow (ha:Intg p a) (n:ℕ):Intg p (a^n):=by
  induction n with
  | zero => rw [pow_zero]; exact ione
  | succ n ih => rw [pow_succ]; exact ih.mul ha
lemma invz {n:ℤ} (h:¬ (p:ℤ) ∣ n):Intg p (n:ℚ)⁻¹:=by
  have hn:(n:ℚ) ≠ 0:=by exact_mod_cast (show n ≠ 0 from fun e => h (e ▸ dvd_zero _))
  exact ⟨1,n,h,by simp [hn]⟩
lemma Intg.neq (ha:Intg p (a / p)):a ≠ 1:=by
  obtain ⟨A,B,h,h'⟩:=ha
  intro e; rw [e] at h'
  apply h; refine ⟨A,?_⟩
  have hh:(B:ℚ) = (p:ℚ)*A:=by field_simp [pn (p:=p)] at h'; linarith
  exact_mod_cast hh
lemma Intg.one_inv (ha:Intg p ((1-a) / p)):Intg p a⁻¹ ∧ a ≠ 0:=by
  have hn:a ≠ 0:=fun h => ha.neq (by rw [h,sub_zero])
  obtain ⟨A,B,h,h'⟩:=ha
  have hh:((B-p*A:ℤ):ℚ) = (B:ℚ)*a:=by
    push_cast
    field_simp [pn (p:=p)] at h'
    linarith
  refine ⟨⟨B,B-p*A,fun hd => h (by simpa using dvd_add hd (dvd_mul_right (p:ℤ) A)),?_⟩,hn⟩
  rw [hh]; field_simp
lemma inv_perturb (ha : Intg p a⁻¹) (han : a ≠ 0) (hb : Intg p ((a-b)/p)) :
    Intg p b⁻¹ ∧ b ≠ 0:=by
  have h:Intg p ((1-b/a)/p):=by
    convert hb.mul ha using 1
    field_simp
  have h':=h.one_inv
  refine ⟨?_,fun e => h'.2 (by simp [e])⟩
  convert h'.1.mul ha using 1
  rw [inv_div,div_eq_mul_inv]
  field_simp
abbrev FF:=ℤ → ℚ
def Disc (p:ℕ) (w:ℚ) (S:FF → Prop):Prop :=
  ∀ f,S f → ∀ i:ℤ,Intg p (f i) ∧ ∃ g,S g ∧ ∀ x:ℤ,f x = f i + w*(x-i)*g x
def Sm (p:ℕ) (w:ℚ) (f:FF):Prop :=
  ∃ S,Disc p w S ∧ S f
variable {w:ℚ} {f g:FF}
lemma Sm.iff : Sm p w f ↔ ∀ i : ℤ, Intg p (f i) ∧
    ∃ g,Sm p w g ∧ ∀ x:ℤ,f x = f i + w*(x-i)*g x:=by
  constructor
  · rintro ⟨S,h,k⟩ i
    obtain ⟨u,g,hg,e⟩:=h _ k i
    exact ⟨u,g,⟨S,h,hg⟩,e⟩
  intro h
  refine ⟨fun g => g=f ∨ Sm p w g,?_,Or.inl rfl⟩
  rintro g (rfl|⟨S,d,k⟩) i
  · obtain ⟨u,t,ht,e⟩ := h i
    exact ⟨u,t,Or.inr ht,e⟩
  obtain ⟨u,t,ht,e⟩:=d _ k i
  exact ⟨u,t,Or.inr ⟨S,d,ht⟩,e⟩
lemma Sm.ev (h:Sm p w f) (i:ℤ):Intg p (f i):=(Sm.iff.mp h i).1
lemma Sm.dx (h : Sm p w f) (i : ℤ) :
    ∃ g,Sm p w g ∧ ∀ x:ℤ,f x = f i + w*(x-i)*g x:=(Sm.iff.mp h i).2
lemma sc (h:Intg p a):Sm p w (fun _ => a):=by
  refine ⟨fun f => ∃ c,Intg p c ∧ f = fun _ => c,?_,a,h,rfl⟩
  rintro _ ⟨c,hc,rfl⟩ i
  exact ⟨hc,fun _ => 0,⟨0,izero,rfl⟩,by simp⟩
lemma Sm.add (hf:Sm p w f) (hg:Sm p w g):Sm p w (fun i => f i + g i):=by
  refine ⟨fun h => ∃ u v,Sm p w u ∧ Sm p w v ∧ h = fun i => u i + v i,?_,f,g,hf,hg,rfl⟩
  rintro _ ⟨u,v,hu,hv,rfl⟩ i
  obtain ⟨l,hl,e⟩:=hu.dx i
  obtain ⟨r,hr,d⟩:=hv.dx i
  refine ⟨(hu.ev i).add (hv.ev i),_,⟨l,r,hl,hr,rfl⟩,?_⟩
  intro x; dsimp; linear_combination e x + d x
lemma Sm.cmul (ha:Intg p a) (hf:Sm p w f):Sm p w (fun i => a * f i):=by
  refine ⟨fun h => ∃ u,Sm p w u ∧ h = fun i => a * u i,?_,f,hf,rfl⟩
  rintro _ ⟨u,hu,rfl⟩ i
  obtain ⟨l,hl,e⟩:=hu.dx i
  refine ⟨ha.mul (hu.ev i),_,⟨l,hl,rfl⟩,?_⟩
  intro x; dsimp; linear_combination a * e x
lemma Sm.neg (hf:Sm p w f):Sm p w (fun i => -f i):=by
  simpa only [neg_one_mul] using Sm.cmul (ione (p:=p)).neg hf
lemma Sm.sub (hf:Sm p w f) (hg:Sm p w g):Sm p w (fun i => f i - g i):=by
  simp only [sub_eq_add_neg]; exact hf.add hg.neg
lemma Sm.mul (hf:Sm p w f) (hg:Sm p w g):Sm p w (fun i => f i * g i):=by
  refine ⟨fun h => ∃ u z,Sm p w u ∧ Sm p w z ∧ h = fun i => z i + u i * g i,?_,
    f,fun _ => 0,hf,sc izero,by simp⟩
  rintro _ ⟨u,z,hu,hz,rfl⟩ i
  obtain ⟨l,hl,e⟩:=hu.dx i
  obtain ⟨r,hr,d⟩:=hg.dx i
  obtain ⟨s,hs,k⟩:=hz.dx i
  refine ⟨(hz.ev i).add ((hu.ev i).mul (hg.ev i)),_,
    ⟨l,_,hl,hs.add (Sm.cmul (hu.ev i) hr),rfl⟩,?_⟩
  intro x; dsimp; linear_combination k x + g x * e x + u i * d x
lemma Sm.pow (hf:Sm p w f) (k:ℕ):Sm p w (fun i => f i^k):=by
  induction k with
  | zero => simp only [pow_zero]; exact sc ione
  | succ k ih => simp only [pow_succ]; exact ih.mul hf
lemma Sm.inv (hf : Sm p w f) (h : ∀ i, Intg p (f i)⁻¹ ∧ f i ≠ 0) :
    Sm p w (fun i => (f i)⁻¹):=by
  refine ⟨fun z => ∃ u,Sm p w u ∧ z = fun i => u i * (f i)⁻¹,?_,
    fun _ => 1,sc ione,by simp⟩
  rintro _ ⟨u,hu,rfl⟩ i
  obtain ⟨l,hl,e⟩:=hu.dx i
  obtain ⟨r,hr,d⟩:=hf.dx i
  refine ⟨(hu.ev i).mul (h i).1,_,⟨_,hl.sub (Sm.cmul ((hu.ev i).mul (h i).1) hr),rfl⟩,?_⟩
  intro x; dsimp
  have hi:=(h i).2
  have hx:=(h x).2
  field_simp
  linear_combination (f i) * e x - u i * d x
lemma Sm.comp (hf : Sm p w f) (t : ℤ) (i : ℤ) :
    Sm p (w * t) (fun x => f (t*x+i)):=by
  refine ⟨fun z => ∃ u,Sm p w u ∧ z = fun x => u (t*x+i),?_,f,hf,rfl⟩
  rintro _ ⟨u,hu,rfl⟩ j
  obtain ⟨l,hl,e⟩:=hu.dx (t*j+i)
  refine ⟨hu.ev _,_,⟨l,hl,rfl⟩,?_⟩
  intro x;dsimp;rw [e (t*x+i)]; push_cast;ring
lemma Sm.weak (hf:Sm p (p:ℚ) f):Sm p 1 f:=by
  refine ⟨fun z => ∃ u a,Sm p (p:ℚ) u ∧ Intg p a ∧ z = fun x => a*u x,?_,
    f,1,hf,ione,by simp⟩
  rintro _ ⟨u,a,hu,ha,rfl⟩ j
  obtain ⟨l,hl,e⟩:=hu.dx j
  refine ⟨ha.mul (hu.ev j),_,⟨l,a*p,hl,ha.mul (inat p),rfl⟩,?_⟩
  intro x;dsimp;rw [e x];ring
lemma Sm.shift (hf:Sm p 1 f) (i:ℤ):Sm p p (fun x => f (p*x+i)):=by
  simpa only [Int.cast_natCast,one_mul] using hf.comp (p:ℤ) i
lemma svar:Sm p 1 (fun i => (i:ℚ)):=by
  refine Sm.iff.mpr fun i => ⟨iz _,fun _ => 1,sc ione,?_⟩
  intro x; dsimp; ring
lemma svar':Sm p p (fun i => (p:ℚ)*i):=by
  simpa using (svar (p:=p)).shift 0
end
end Bala
namespace Bala
noncomputable section
variable {p:ℕ} [Fact p.Prime] {a b c t u v:ℚ} {w:ℚ} {f g:FF}
lemma Intg.congr (ha:Intg p a) (e:b = a):Intg p b:=e.symm ▸ ha
lemma Sm.congr (hf:Sm p w f) (e:∀ i,g i = f i):Sm p w g:=funext e ▸ hf
lemma ip:Intg p (p:ℚ):=inat p
lemma ipow (n:ℕ):Intg p ((p:ℚ)^n):=ip.pow n
lemma shiftInt (i : ℕ) (hi : 0 < i) (hp : i < p) :
    Intg p (i:ℚ)⁻¹ ∧ (i:ℚ) ≠ 0:=by
  have hn:¬ (p:ℤ) ∣ i:=by
    exact_mod_cast (Nat.not_dvd_of_pos_of_lt hi hp)
  exact ⟨by simpa using invz hn,by positivity⟩
lemma Intg.lo {k j : ℕ} (h : Intg p (a / (p:ℚ)^k)) (le : j ≤ k) :
    Intg p (a / (p:ℚ)^j):=by
  obtain ⟨n,rfl⟩:=Nat.exists_eq_add_of_le le
  apply (h.mul (ipow n)).congr
  rw [pow_add];field_simp [pn (p:=p)]
lemma Sm.lo {k j : ℕ} (h : Sm p w (fun x => f x / (p:ℚ)^k)) (le : j ≤ k) :
    Sm p w (fun x => f x / (p:ℚ)^j):=by
  obtain ⟨n,rfl⟩:=Nat.exists_eq_add_of_le le
  apply (h.mul (sc (ipow n))).congr
  intro i;rw [pow_add];field_simp [pn (p:=p)]
lemma Sm.divide (hf : Sm p p f) (i : ℤ) (h : Intg p (f i / p)) :
    Sm p 1 (fun x => f x / p):=by
  obtain ⟨l,hl,e⟩:=hf.dx i
  apply ((sc h).add ((svar.sub (sc (iz i))).mul hl.weak)).congr
  intro j;rw [e j];field_simp [pn (p:=p)]
lemma Sm.interp (hf : Sm p p f) (xs : List ℕ)
    (hs:xs.Pairwise (· < ·)) (hp:∀ i ∈ xs,i < p)
    (h:∀ i ∈ xs,Intg p (f i / (p:ℚ)^xs.length)) :
    Sm p 1 (fun x => f x / (p:ℚ)^xs.length):=by
  induction xs generalizing f with
  | nil => simpa using hf.weak
  | cons i xs ih =>
    rw [List.pairwise_cons] at hs
    simp only [List.length_cons] at h ⊢
    obtain ⟨l,hl,e⟩:=hf.dx i
    have hl':Sm p 1 (fun x => l x / (p:ℚ)^xs.length):=by
      apply ih hl hs.2 (fun j hj => hp _ (List.mem_cons_of_mem _ hj))
      intro j hj
      have hn := shiftInt (p := p) (j-i) (Nat.sub_pos_of_lt (hs.1 j hj))
        (lt_of_le_of_lt (Nat.sub_le _ _) (hp _ (List.mem_cons_of_mem _ hj)))
      have ht:=(h j (List.mem_cons_of_mem _ hj)).sub (h i List.mem_cons_self)
      apply (ht.mul hn.1).congr
      rw [e j,Nat.cast_sub (le_of_lt (hs.1 j hj)),Int.cast_natCast,Int.cast_natCast,pow_succ]
      have hji:(j:ℚ) - i ≠ 0:=sub_ne_zero.mpr (ne_of_gt (by exact_mod_cast hs.1 j hj))
      field_simp [pn (p:=p)]; ring
    apply ((sc (h i List.mem_cons_self)).add ((svar.sub (sc (inat i))).mul hl')).congr
    intro j;rw [e j,Int.cast_natCast,pow_succ];field_simp [pn (p:=p)]
lemma Sm.first2 (h : Sm p p f)
    (h₀:Intg p (f 0 / (p:ℚ)^2)) (h₁:Intg p (f 1 / (p:ℚ)^2)) :
    Sm p 1 (fun x => f x / (p:ℚ)^2):=by
  apply h.interp [0,1] (by simp)
  · intro j hj; have := (pp (p := p)).two_le
    simp at hj;omega
  · intro j hj; simp at hj
    rcases hj with rfl|rfl <;> simpa
lemma Sm.taylor3 (h : Sm p p f) :
    ∃ a b c,∀ i:ℕ,Intg p ((f i - (a+b*i+c*(i:ℚ)^2))/(p:ℚ)^3):=by
  obtain ⟨l,hl,e⟩:=h.dx 0
  obtain ⟨m,hm,d⟩:=hl.dx 0
  obtain ⟨n,hn,k⟩:=hm.dx 0
  refine ⟨f 0,p*l 0,(p:ℚ)^2*m 0,fun i => ?_⟩
  apply ((inat i).pow 3 |>.mul (hn.ev i)).congr
  rw [e i,d i,k i,Int.cast_natCast,Int.cast_zero];field_simp [pn (p:=p)];ring
lemma Sm.delta0 (h:Sm p p f) (i:ℕ):Intg p ((f i - f 0) / p):=by
  obtain ⟨l,hl,e⟩:=h.dx 0
  apply ((inat i).mul (hl.ev i)).congr
  rw [e i,Int.cast_zero,Int.cast_natCast];field_simp [pn (p:=p)];ring
end
end Bala
namespace Bala
noncomputable section
variable {p:ℕ} [Fact p.Prime] {a b c d t u v:ℚ} {w:ℚ} {f g:FF}
lemma small (h7 : 7 ≤ p) {k : ℕ} (h₁ : 0 < k) (h₂ : k < 7) :
    Intg p (k:ℚ)⁻¹:=(shiftInt k h₁ (lt_of_lt_of_le h₂ h7)).1
lemma inv4500 (h7:7 ≤ p):Intg p (4500:ℚ)⁻¹:=by
  have h2:=small h7 (k:=2) (by decide) (by decide)
  have h3:=small h7 (k:=3) (by decide) (by decide)
  have h5:=small h7 (k:=5) (by decide) (by decide)
  apply (((h2.pow 2).mul (h3.pow 2)).mul (h5.pow 3)).congr
  norm_num
lemma Intg.ns (ha:Intg p a) (n:ℕ):Intg p ((n:ℚ) * a):=(inat n).mul ha
lemma four_sample (h7 : 7 ≤ p) (hf : Sm p p f) (hg : Sm p p g)
    (h₀:Intg p (f 0 / (p:ℚ)^3))
    (h₁:Intg p ((3*f 1 + (p:ℚ)^2*g 1) / (p:ℚ)^3))
    (h₂:Intg p ((19*f 2 + (p:ℚ)^2*12*g 2) / (p:ℚ)^3))
    (h₃:Intg p ((147*f 3 + (p:ℚ)^2*171*g 3) / (p:ℚ)^3)) :
    Sm p 1 (fun i => g i / p):=by
  obtain ⟨a,b,c,h⟩:=hf.taylor3
  have f₀:=h 0
  have f₁:=(h 1).ns 3
  have f₂:=(h 2).ns 19
  have f₃:=(h 3).ns 147
  have g₁:=hg.delta0 1
  have g₂:=(hg.delta0 2).ns 12
  have g₃:=(hg.delta0 3).ns 171
  norm_num at f₀ f₁ f₂ f₃ g₁ g₂ g₃
  have c₀:=(h₀.sub f₀).ns 16758
  have c₁:=((h₁.sub f₁).sub g₁).ns 16758
  have c₂:=((h₂.sub f₂).sub g₂).ns 2646
  have c₃:=((h₃.sub f₃).sub g₃).ns 114
  apply hg.divide 0
  apply ((((c₁.sub c₀).sub c₂).add c₃).mul (inv4500 h7)).congr
  push_cast
  field_simp [pn (p:=p)]
  ring
def base (i:ℕ):ℕ:=[1,3,19,147,1251,11253].getD i 0
lemma base_lt (h7:7 ≤ p):∃ xs:List ℕ,
    xs.Pairwise (· < ·) ∧ xs.length = 5 ∧
    ∀ i ∈ xs,i < 6 ∧ ¬ p ∣ base i:=by
  have n0:¬ p ∣ base 0:=(pp (p:=p)).not_dvd_one
  have n1:¬ p ∣ base 1:=Nat.not_dvd_of_pos_of_lt (by decide) (by change 3<p;omega)
  have nn:∀ i j,2 ≤ i → i < j → j ≤ 5 → p ∣ base i → ¬ p ∣ base j:=by
    intro i j h₂ hij h₅ hi hj
    have hu:i ≤ 4:=by omega
    have hl:3 ≤ j:=by omega
    have le:=Nat.le_of_dvd (show 0 < Nat.gcd (base i) (base j) by
      interval_cases i <;> interval_cases j <;> decide) (Nat.dvd_gcd hi hj)
    have lt:Nat.gcd (base i) (base j) < 7:=by
      interval_cases i <;> interval_cases j <;> first | decide | omega
    omega
  by_cases n2:p ∣ base 2
  · have n3 := nn 2 3 (by decide) (by decide) (by decide) n2
    have n4:=nn 2 4 (by decide) (by decide) (by decide) n2
    have n5:=nn 2 5 (by decide) (by decide) (by decide) n2
    refine ⟨[0,1,3,4,5],by simp,rfl,?_⟩
    intro i hi; simp at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl <;> exact ⟨by decide,by assumption⟩
  by_cases n3:p ∣ base 3
  · have n4 := nn 3 4 (by decide) (by decide) (by decide) n3
    have n5:=nn 3 5 (by decide) (by decide) (by decide) n3
    refine ⟨[0,1,2,4,5],by simp,rfl,?_⟩
    intro i hi; simp at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl <;> exact ⟨by decide,by assumption⟩
  by_cases n4:p ∣ base 4
  · have n5 := nn 4 5 (by decide) (by decide) (by decide) n4
    refine ⟨[0,1,2,3,5],by simp,rfl,?_⟩
    intro i hi; simp at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl <;> exact ⟨by decide,by assumption⟩
  refine ⟨[0,1,2,3,4],by simp,rfl,?_⟩
  intro i hi; simp at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl <;> exact ⟨by decide,by assumption⟩
lemma samples (h7 : 7 ≤ p) (hf : Sm p p f) (k : ℕ) (hk : k ≤ 5)
    (h:∀ i:ℕ,i < 6 → ¬ p ∣ base i → Intg p (f i / (p:ℚ)^k)) :
    Sm p 1 (fun i => f i / (p:ℚ)^k):=by
  obtain ⟨xs,hs,hl,hb⟩:=base_lt h7
  have hl':(xs.take k).length = k:=by simp [hl,hk]
  have hb':∀ i ∈ xs.take k,i < 6 ∧ ¬ p ∣ base i :=
    fun i hi => hb i (List.mem_of_mem_take hi)
  have h1 := hf.interp (xs.take k) (hs.sublist (List.take_sublist _ _))
    (fun i hi => lt_of_lt_of_le (hb' i hi).1 (by omega))
    (fun i hi => by rw [hl']; exact h i (hb' i hi).1 (hb' i hi).2)
  rw [hl'] at h1
  exact h1
end
end Bala
namespace Bala
noncomputable section
structure V where x : ℚ
                  y:ℚ
structure M where a : ℚ
                  b:ℚ
                  c:ℚ
                  d:ℚ
lemma V.extV {a b:V} (hx:a.x = b.x) (hy:a.y = b.y):a = b:=by
  cases a; cases b; simp_all
lemma M.extM {u v : M} (ha : u.a = v.a) (hb : u.b = v.b) (hc : u.c = v.c) (hd : u.d = v.d) :
    u = v:=by
  cases u; cases v; simp_all
def V.area (u v:V):ℚ:=u.x*v.y-u.y*v.x
def M.act (A:M) (u:V):V:=⟨A.a*u.x+A.b*u.y,A.c*u.x+A.d*u.y⟩
def M.det (A:M):ℚ:=A.a*A.d-A.b*A.c
def M.mul (A B:M):M :=
  ⟨A.a*B.a+A.b*B.c,A.a*B.b+A.b*B.d,A.c*B.a+A.d*B.c,A.c*B.b+A.d*B.d⟩
def M.add (A B:M):M:=⟨A.a+B.a,A.b+B.b,A.c+B.c,A.d+B.d⟩
def M.sub (A B:M):M:=⟨A.a-B.a,A.b-B.b,A.c-B.c,A.d-B.d⟩
def M.sc (q:ℚ) (A:M):M:=⟨q*A.a,q*A.b,q*A.c,q*A.d⟩
def M.div (A:M) (q:ℚ):M:=⟨A.a/q,A.b/q,A.c/q,A.d/q⟩
def mz:M:=⟨0,0,0,0⟩
def M.out (t:ℚ) (A:M):M:=⟨A.a/t^2,A.b,A.c,t^2*A.d⟩
def M.mid (t:ℚ) (A:M):M:=⟨t^2*A.a,A.b,A.c,A.d/t^2⟩
lemma M.mul_assoc (A B C:M):(A.mul B).mul C = A.mul (B.mul C):=by
  apply M.extM <;> simp only [M.mul] <;> ring
lemma M.mul_act (A B:M) (u:V):(A.mul B).act u = A.act (B.act u):=by
  apply V.extV <;> simp only [M.mul,M.act] <;> ring
lemma M.mul_det (A B:M):(A.mul B).det = A.det*B.det:=by
  simp only [M.mul,M.det];ring
lemma M.out_det {t:ℚ} (ht:t ≠ 0) (A:M):(A.out t).det = A.det:=by
  simp only [M.out,M.det];field_simp
lemma M.area (A : M) (u v : V) :
    (A.act u).area (A.act v) = A.det * u.area v:=by
  simp only [M.det,M.act,V.area];ring
lemma M.out_out (A:M) (s t:ℚ):(A.out s).out t = A.out (s*t):=by
  apply M.extM <;> simp only [M.out,div_div,mul_pow] <;> ring
lemma M.glue {s : ℚ} (hs : s ≠ 0) (A B U : M) :
    (A.mul (U.mul B)).out s = (A.out s).mul ((U.mid s).mul (B.out s)):=by
  apply M.extM <;> simp only [M.out,M.mid,M.mul] <;> field_simp <;> ring
def node (u:ℚ):M:=⟨11*u*(u+1)+3,1,1,0⟩
def wire (m:ℚ):M:=⟨(m⁻¹)^2,0,0,m^2⟩
def tangent (m n:ℚ):M:=⟨(m⁻¹)^3*(n⁻¹)^3,2*(m⁻¹)^3*n⁻¹,
    2*m⁻¹*(n⁻¹)^3,4*m⁻¹*n⁻¹⟩
def deform (m z:ℚ):M :=
  ⟨m^2/(m^4-z),2*z/(m^4-z),2*z/(m^4-z),m^2*(m^4+3*z)/(m^4-z)⟩
lemma node_det (u:ℚ):(node u).det = -1:=by simp [node,M.det]
lemma wire_det {m:ℚ} (hm:m ≠ 0):(wire m).det = 1:=by
  simp [wire,M.det,hm]
lemma wire_scale {u:ℚ} (hu:u ≠ 0) (m:ℚ):(wire (u*m)).mid u = wire m:=by
  apply M.extM <;> simp only [wire,M.mid,mul_inv] <;> field_simp
lemma tangent_scale {u : ℚ} (hu : u ≠ 0) (m n : ℚ) :
    ((tangent (u*m) (u*n)).mid u).sc (u^4) = tangent m n:=by
  apply M.extM <;> simp only [tangent,M.sc,M.mid,mul_inv] <;> field_simp <;> ring
lemma deform_scale {u : ℚ} (hu : u ≠ 0) (m z : ℚ) :
    (deform (u*m) (u^4*z)).mid u = deform m z:=by
  apply M.extM <;> simp only [deform,M.mid,mul_pow,← mul_sub] <;> field_simp <;> ring
variable {p:ℕ} [Fact p.Prime] {w q:ℚ} {f g:FF}
abbrev MF:=ℤ → M
structure MS (p:ℕ) (w:ℚ) (A:MF):Prop where
  a:Sm p w (fun i => (A i).a)
  b:Sm p w (fun i => (A i).b)
  c:Sm p w (fun i => (A i).c)
  d:Sm p w (fun i => (A i).d)
variable {A B C D:MF}
lemma MS.congr (ha:MS p w A) (e:∀ i,B i = A i):MS p w B:=funext e ▸ ha
lemma MS.weak (ha:MS p p A):MS p 1 A:=⟨ha.a.weak,ha.b.weak,ha.c.weak,ha.d.weak⟩
lemma MS.shift (ha:MS p 1 A) (i:ℤ):MS p p (fun x => A (p*x+i)) :=
  ⟨ha.a.shift i,ha.b.shift i,ha.c.shift i,ha.d.shift i⟩
lemma MS.const (ha:MS p w A) (i:ℤ) (t:ℚ):MS p t (fun _ => A i) :=
  ⟨sc (ha.a.ev i),sc (ha.b.ev i),sc (ha.c.ev i),sc (ha.d.ev i)⟩
lemma MS.add (ha:MS p w A) (hb:MS p w B):MS p w (fun i => (A i).add (B i)) :=
  ⟨ha.a.add hb.a,ha.b.add hb.b,ha.c.add hb.c,ha.d.add hb.d⟩
lemma MS.sub (ha:MS p w A) (hb:MS p w B):MS p w (fun i => (A i).sub (B i)) :=
  ⟨ha.a.sub hb.a,ha.b.sub hb.b,ha.c.sub hb.c,ha.d.sub hb.d⟩
lemma MS.scale (ha:MS p w A) (hq:Intg p q):MS p w (fun i => (A i).sc q) :=
  ⟨Sm.cmul hq ha.a,Sm.cmul hq ha.b,Sm.cmul hq ha.c,Sm.cmul hq ha.d⟩
lemma MS.mul (ha:MS p w A) (hb:MS p w B):MS p w (fun i => (A i).mul (B i)) :=
  ⟨(ha.a.mul hb.a).add (ha.b.mul hb.c),(ha.a.mul hb.b).add (ha.b.mul hb.d),
    (ha.c.mul hb.a).add (ha.d.mul hb.c),(ha.c.mul hb.b).add (ha.d.mul hb.d)⟩
lemma msz:MS p w (fun _ => mz):=⟨sc izero,sc izero,sc izero,sc izero⟩
lemma MS.refl (A:MF) (q:ℚ):MS p w (fun i => ((A i).sub (A i)).div q) :=
  msz.congr (by intro i;apply M.extM <;> simp [M.sub,M.div,mz])
lemma MS.deltaMul (ha : MS p w A) (hd : MS p w D)
    (hab:MS p w (fun i => ((A i).sub (B i)).div q))
    (hcd:MS p w (fun i => ((C i).sub (D i)).div q)) :
    MS p w (fun i => (((A i).mul (C i)).sub ((B i).mul (D i))).div q):=by
  apply ((ha.mul hcd).add (hab.mul hd)).congr
  intro i;apply M.extM <;> simp only [M.sub,M.mul,M.add,M.div] <;> ring
lemma MS.deltaAdd
    (hab:MS p w (fun i => ((A i).sub (B i)).div q))
    (hcd:MS p w (fun i => ((C i).sub (D i)).div q)) :
    MS p w (fun i => (((A i).add (C i)).sub ((B i).add (D i))).div q):=by
  apply (hab.add hcd).congr
  intro i;apply M.extM <;> simp only [M.sub,M.add,M.div] <;> ring
lemma node_sm (h:Sm p w f):MS p w (fun i => node (f i)) :=
  ⟨((((sc (inat 11)).mul h).mul (h.add (sc ione))).add (sc (inat 3))).congr
    (by intro i;norm_num [node]),sc ione,sc ione,sc izero⟩
lemma wire_sm (h : Sm p w f) (hi : Sm p w (fun i => (f i)⁻¹)) :
    MS p w (fun i => wire (f i)):=⟨hi.pow 2,sc izero,sc izero,h.pow 2⟩
lemma tangent_sm (hf : Sm p w (fun i => (f i)⁻¹)) (hg : Sm p w (fun i => (g i)⁻¹)) :
    MS p w (fun i => tangent (f i) (g i)):=by
  have t:Sm p w (fun _ => 2):=sc (by simpa using (inat (p:=p) 2))
  have s:Sm p w (fun _ => 4):=sc (by simpa using (inat (p:=p) 4))
  exact ⟨(hf.pow 3).mul (hg.pow 3),(t.mul (hf.pow 3)).mul hg,
    (t.mul hf).mul (hg.pow 3),(s.mul hf).mul hg⟩
end
end Bala
namespace Bala
noncomputable section
structure H where
  l:M
  r:M
  k:M
  z:M
lemma H.extH {u v : H} (hl : u.l = v.l) (hr : u.r = v.r) (hk : u.k = v.k) (hz : u.z = v.z) :
    u = v:=by
  cases u; cases v; simp_all
def H.mul (A B:H):H:=⟨A.l.mul B.l,A.r.mul B.r,
  (A.l.mul B.k).add (A.k.mul B.r),A.z.mul B.z⟩
def H.phase (e:ℚ) (A:H):H:=⟨A.l,A.r,A.k.sc e,A.z⟩
def H.out (s:ℚ) (A:H):H:=⟨A.l.out s,A.r.out s,
  (A.k.out s).sc (s^4),A.z.out s⟩
def H.mid (s:ℚ) (A:H):H:=⟨A.l.mid s,A.r.mid s,
  (A.k.mid s).sc (s^4),A.z.mid s⟩
def leaf (x y:ℚ):H:=⟨node x,node y,mz,node x⟩
def link (x y a e:ℚ):H :=
  ⟨wire x,wire y,(tangent x y).sc e,deform x a⟩
lemma H.mul_assoc (A B C:H):(A.mul B).mul C = A.mul (B.mul C):=by
  apply H.extH
  · exact M.mul_assoc _ _ _
  · exact M.mul_assoc _ _ _
  · apply M.extM <;> simp only [H.mul,M.mul,M.add] <;> ring
  exact M.mul_assoc _ _ _
lemma H.phase_mul (A B:H) (e:ℚ):(A.mul B).phase e =
    (A.phase e).mul (B.phase e):=by
  apply H.extH <;> try rfl
  apply M.extM <;> simp only [H.mul,H.phase,M.mul,M.add,M.sc] <;> ring
lemma H.phase_one (A:H):A.phase 1 = A:=by
  apply H.extH <;> apply M.extM <;> simp [H.phase,M.sc]
lemma H.phase_out (A : H) (e s : ℚ) :
    (A.phase e).out s = (A.out s).phase e:=by
  apply H.extH <;> apply M.extM <;> simp only [H.out,H.phase,M.out,M.sc] <;> ring
lemma H.out_one (A:H):A.out 1 = A:=by
  apply H.extH <;> apply M.extM <;> simp [H.out,M.out,M.sc]
lemma H.out_out (A : H) (s t : ℚ) :
    (A.out s).out t = A.out (s*t):=by
  apply H.extH
  · exact M.out_out _ _ _
  · exact M.out_out _ _ _
  · apply M.extM <;> simp only [H.out,M.out,M.sc,div_eq_mul_inv,mul_inv] <;> ring
  exact M.out_out _ _ _
set_option maxHeartbeats 800000 in
lemma H.glue {s : ℚ} (hs : s ≠ 0) (A B U : H) :
    (A.mul (U.mul B)).out s = (A.out s).mul ((U.mid s).mul (B.out s)):=by
  apply H.extH
  · exact M.glue hs _ _ _
  · exact M.glue hs _ _ _
  · apply M.extM <;> simp only [H.out,H.mid,H.mul,M.out,M.mid,M.mul,M.add,M.sc] <;>
      field_simp <;> ring
  exact M.glue hs _ _ _
lemma phase_leaf (x y e:ℚ):(leaf x y).phase e = leaf x y:=by
  apply H.extH <;> apply M.extM <;> simp [H.phase,leaf,mz,M.sc]
lemma phase_link (x y z a b : ℚ) :
    (link x y z a).phase b = link x y z (b*a):=by
  apply H.extH <;> apply M.extM <;> simp only [H.phase,link,M.sc] <;> ring
lemma mid_link {u : ℚ} (hu : u ≠ 0) (x y z e : ℚ) :
    (link (u*x) (u*y) (u^4*z) e).mid u = link x y z e:=by
  apply H.extH
  · exact wire_scale hu _
  · exact wire_scale hu _
  · change (((tangent (u*x) (u*y)).sc e).mid u).sc (u^4) = (tangent x y).sc e
    rw [← tangent_scale hu x y]
    apply M.extM <;> simp only [M.mid,M.sc] <;> ring
  exact deform_scale hu _ _
def chain (x y z e : ℚ) : ℕ → H
  | 0 => leaf x y
  | n+1 => (leaf (x+(n+1:ℕ)) (y+(n+1:ℕ))).mul
      ((link (x+(n+1:ℕ)) (y+(n+1:ℕ)) z (e^(n+1))).mul (chain x y z e n))
lemma chain_append (x y z e : ℚ) (a b : ℕ) :
    chain x y z e (a+1+b) =
      ((chain (x+(a+1:ℕ)) (y+(a+1:ℕ)) z e b).phase (e^(a+1))).mul
        ((link (x+(a+1:ℕ)) (y+(a+1:ℕ)) z (e^(a+1))).mul (chain x y z e a)):=by
  induction b with
  | zero => rw [Nat.add_zero,chain,chain,phase_leaf]
  | succ b ih =>
    rw [Nat.add_succ,chain,chain,ih,H.phase_mul,phase_leaf,H.phase_mul,
      phase_link,← pow_add]
    simp only [Nat.cast_add,add_assoc,Nat.add_assoc,H.mul_assoc]
def pack (N:ℕ) (x y z e:ℚ):H :=
  (chain (N*x) (N*y) ((N:ℚ)^4*z) e (N-1)).out N
lemma pack_one (x y z e:ℚ):pack 1 x y z e = leaf x y:=by
  simp [pack,chain,H.out_one]
def run (N : ℕ) (x y z e : ℚ) : ℕ → H
  | 0 => pack N x y z e
  | i+1 => ((pack N (x+(i+1:ℕ)) (y+(i+1:ℕ)) z e).phase (e^(i+1))).mul
      ((link (x+(i+1:ℕ)) (y+(i+1:ℕ)) z (e^(i+1))).mul (run N x y z e i))
lemma run_eq {N : ℕ} (hN : 0 < N) (x y z e : ℚ) (he : e^N = e) (j : ℕ) :
    run N x y z e j =
      (chain (N*x) (N*y) ((N:ℚ)^4*z) e (N*(j+1)-1)).out N:=by
  induction j with
  | zero => simp [run,pack]
  | succ j ih =>
    have hn:(N:ℚ) ≠ 0:=by positivity
    have h:N*(j+1)-1+1 = N*(j+1):=Nat.sub_add_cancel (Nat.mul_pos hN (Nat.succ_pos j))
    have h':N*(j+1+1)-1 = N*(j+1)-1+1+(N-1):=by
      rw [h,Nat.mul_succ N (j+1)];omega
    rw [run,ih,h',chain_append,H.glue hn,H.phase_out,h,pow_mul,he]
    simp only [Nat.cast_mul,← mul_add,mid_link hn,pack]
lemma pack_comp {N : ℕ} (hN : 0 < N) (p : ℕ) (hp : 0 < p) (x y z e : ℚ)
    (he:e^N = e) :
    pack (N*p) x y z e =
      (run N (p*x) (p*y) ((p:ℚ)^4*z) e (p-1)).out p:=by
  rw [run_eq hN _ _ _ _ he,H.out_out,Nat.sub_add_cancel hp]
  simp only [pack,Nat.cast_mul,mul_pow,mul_assoc]
end
end Bala
namespace Bala
noncomputable section
open OMA.SisterRank1 BalaAux.Five BalaAux.Cseed OMA.SisterSeed
def B (n:ℕ):ℚ:=((Classical.choose bb_ex n:ℤ):ℚ)
def C (n:ℕ):ℚ:=(BalaAux.crystalBall (n-1):ℚ)
def D (n:ℕ):ℚ:=((Classical.choose cc_ex n:ℤ):ℚ)
lemma B0:B 0 = 1:=by simp [B,bb_zero]
lemma B1:B 1 = 3:=by simp [B,bb_one]
lemma Brecur (n : ℕ) :
    ((n:ℚ)+1)^2 * B (n+1) =
      (11*(n:ℚ)*(n+1)+3)*B n + (n:ℚ)^2*B (n-1):=by
  cases n with
  | zero => norm_num [B0,B1]
  | succ n =>
    have h:=congrArg (Int.cast:ℤ → ℚ) (OMA.SisterRank1.apery_rec n)
    push_cast at h ⊢
    unfold B
    linear_combination h
lemma Bsmall (i:ℕ) (hi:i < 6):B i = base i:=by
  have h2:=Brecur 1
  have h3:=Brecur 2
  have h4:=Brecur 3
  have h5:=Brecur 4
  norm_num [B0,B1] at h2 h3 h4 h5
  interval_cases i <;> norm_num [base,List.getD,B0,B1] <;> linarith
lemma fiveC {n:ℕ} (hn:0 < n):5 * C n = 2 * B n - B (n-1):=by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h:=congrArg (Int.cast:ℤ → ℚ) (five_a k)
  push_cast at h
  exact h
lemma twoC {n:ℕ} (hn:0 < n):2 * C n = B n - D n:=by
  have h:=congrArg (Int.cast:ℤ → ℚ) (two_a n hn)
  rw [aa_def] at h
  push_cast at h
  exact h
lemma fiveD {n:ℕ} (hn:0 < n):5 * D n = B n + 2 * B (n-1):=by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h:=congrArg (Int.cast:ℤ → ℚ) (five_c k)
  push_cast at h
  exact h
variable {p:ℕ} [Fact p.Prime]
def q (p r:ℕ):ℚ:=(p:ℚ)^(3*r)
lemma q0:q p 0 = 1:=by simp [q]
lemma qsucc (r:ℕ):q p (r+1) = q p r * (p:ℚ)^3:=by
  rw [q,q,Nat.mul_add,Nat.mul_one,pow_add]
lemma qnz (r:ℕ):q p r ≠ 0:=pow_ne_zero _ pn
lemma iq (r:ℕ):Intg p (q p r):=ipow _
lemma iB (n:ℕ):Intg p (B n):=iz _
lemma seedCD (h7 : 7 ≤ p) (m r : ℕ) (hm : 0 < m) :
    ∃ a b : ℤ, C (m*p^(r+1)) - C (m*p^r) = q p (r+1) * a ∧
               D (m*p^(r+1)) - D (m*p^r) = q p (r+1) * b:=by
  have hp:=pp (p:=p)
  have hc:=BalaAux.Cseed.seed_full p hp (by omega) m (r+1) hm (by omega)
  rw [if_pos h7,Nat.add_sub_cancel] at hc
  have hd:=OMA.SisterSeed.seed_strong p (r+1) m hp (by omega) (by omega) hm
  rw [Nat.add_sub_cancel,← cc_def,← cc_def] at hd
  obtain ⟨a,ha⟩:=hc
  obtain ⟨b,hb⟩:=hd
  exact ⟨a,b,by unfold C q; exact_mod_cast ha,by unfold D q;exact_mod_cast hb⟩
lemma seedB (h7 : 7 ≤ p) (m r : ℕ) :
    Intg p ((B (m*p^(r+1)) - B (m*p^r)) / q p (r+1)) ∧
    Intg p ((B (m*p^(r+1)-1) - B (m*p^r-1)) / q p (r+1)):=by
  by_cases hm:m = 0
  · simp only [hm,zero_mul,sub_self,zero_div];exact ⟨izero,izero⟩
  have hp:=(pp (p:=p)).pos
  have hm':=Nat.pos_of_ne_zero hm
  have hn:0 < m*p^(r+1):=by positivity
  have hn':0 < m*p^r:=by positivity
  obtain ⟨a,b,ha,hb⟩:=seedCD h7 m r hm'
  have eq:B (m*p^(r+1)) - B (m*p^r) = q p (r+1)*(2*a + (b:ℚ)):=by
    linear_combination -twoC hn + twoC hn' + 2 * ha + hb
  refine ⟨(iz (2*a+b)).congr ?_,(iz (2*b-a)).congr ?_⟩
  · rw [eq];push_cast;field_simp [qnz (p:=p)]
  · push_cast
    apply (div_eq_iff (qnz _)).mpr
    linear_combination fiveC hn - fiveC hn' + 2 * eq - 5 * ha
lemma seedRed (h7 : 7 ≤ p) (m r : ℕ) :
    Intg p ((B (m*p^r) - B m) / p) ∧
    Intg p ((B (m*p^r-1) - B (m-1)) / p):=by
  induction r with
  | zero => simp only [pow_zero,mul_one,sub_self,zero_div];exact ⟨izero,izero⟩
  | succ r ih =>
    obtain ⟨ha,hb⟩:=seedB h7 m r
    unfold q at ha hb
    have ha':=ha.lo (j:=1) (by omega)
    have hb':=hb.lo (j:=1) (by omega)
    rw [pow_one] at ha' hb'
    exact ⟨(ha'.add ih.1).congr (by ring),(hb'.add ih.2).congr (by ring)⟩
lemma unitBn (h7 : 7 ≤ p) (r i : ℕ) (hi : i < 6) (hu : ¬ p ∣ base i) :
    Intg p (B (i*p^r))⁻¹ ∧ B (i*p^r) ≠ 0:=by
  have h:=(seedRed h7 i r).1.neg
  rw [Bsmall _ hi,← neg_div,neg_sub] at h
  have hi':¬ (p:ℤ) ∣ (base i:ℤ):=by exact_mod_cast hu
  apply inv_perturb _ _ h
  · simpa using invz hi'
  exact_mod_cast (show base i ≠ 0 from fun e => hu (e ▸ dvd_zero _))
end
end Bala
namespace Bala
noncomputable section
def trans (N:ℕ) (x:ℤ):=(pack N x x 0 1).l
lemma chain_l (x y z e a b c : ℚ) (n : ℕ) :
    (chain x y z e n).l = (chain x a b c n).l:=by
  induction n with
  | zero => rfl
  | succ n ih => simp only [chain,leaf,H.mul,link,ih]
lemma chain_r (x y z e a b c : ℚ) (n : ℕ) :
    (chain x y z e n).r = (chain y a b c n).l:=by
  induction n with
  | zero => rfl
  | succ n ih => simp only [chain,leaf,H.mul,link,ih]
lemma pack_l (N : ℕ) (x : ℤ) (y z e : ℚ) :
    (pack N x y z e).l = trans N x:=by
  simp only [pack,trans,H.out];exact congrArg (M.out N) (chain_l ..)
lemma pack_r (N : ℕ) (x : ℚ) (y : ℤ) (z e : ℚ) :
    (pack N x y z e).r = trans N y:=by
  simp only [pack,trans,H.out];exact congrArg (M.out N) (chain_r ..)
lemma trans1 (x:ℤ):trans 1 x = node x:=by rw [trans,pack_one];rfl
lemma nzLink (N i : ℕ) (hi : 0 < i) (hi' : i < N) (x : ℤ) :
    (N:ℚ)*x+i ≠ 0:=by
  suffices (N:ℤ)*x+i ≠ 0 by exact_mod_cast this
  by_cases hx:0 ≤ x
  · have := mul_nonneg (Int.natCast_nonneg N) hx
    omega
  have hh:(N:ℤ)*x ≤ (N:ℤ)*(-1):=mul_le_mul_of_nonneg_left (by omega) (by omega)
  omega
lemma chain_det (N : ℕ) (x : ℤ) (y z e : ℚ) (n : ℕ) (hn : n < N) :
    (chain ((N:ℚ)*x) y z e n).l.det = (-1:ℚ)^(n+1):=by
  induction n with
  | zero => simp [chain,leaf,node_det]
  | succ n ih =>
    simp only [chain,H.mul,M.mul_det,leaf,link,node_det,wire_det (nzLink N _ (by omega) hn x),
      ih (by omega)]
    rw [pow_succ _ (n+1)];ring
lemma trans_det {N : ℕ} (hN : 0 < N) (ho : Odd N) (x : ℤ) :
    (trans N x).det = -1:=by
  simp only [trans,pack,H.out]
  rw [M.out_det (by positivity),chain_det N x _ _ _ _ (by omega),
    Nat.sub_add_cancel hN,ho.neg_one_pow]
def vin (N i:ℕ):V:=⟨B (i*N),(i:ℚ)^2*B (i*N-1)⟩
def vout (N i:ℕ):V:=⟨((i:ℚ)+1)^2*B ((i+1)*N),B ((i+1)*N-1)⟩
def U (m:ℕ):V:=⟨B m,(m:ℚ)^2*B (m-1)⟩
def Z (m:ℕ):V:=⟨(m:ℚ)^2*B m,B (m-1)⟩
lemma node_U (m:ℕ):(node m).act (U m) = Z (m+1):=by
  apply V.extV <;> simp [M.act,U,Z,node,Brecur]
lemma wire_Z (m:ℕ) (hm:0 < m):(wire m).act (Z m) = U m:=by
  have hn:(m:ℚ) ≠ 0:=by positivity
  apply V.extV <;> simp [M.act,U,Z,wire] <;> field_simp
lemma chain_U (m : ℕ) (y z e : ℚ) (n : ℕ) :
    (chain m y z e n).l.act (U m) = Z (m+(n+1)):=by
  induction n with
  | zero => exact node_U m
  | succ n ih =>
    simp only [chain,H.mul,M.mul_act,leaf,link,ih]
    rw [← Nat.cast_add,wire_Z _ (by omega),node_U]
    simp only [Nat.succ_eq_add_one,Nat.add_assoc]
lemma M.act_out {N : ℕ} (hN : 0 < N) (A : M) (u v : V)
    (h:A.act ⟨u.x,(N:ℚ)^2*u.y⟩ = ⟨(N:ℚ)^2*v.x,v.y⟩) :
    (A.out N).act u = v:=by
  have h₁:=congrArg V.x h
  have h₂:=congrArg V.y h
  simp only [M.act] at h₁ h₂
  apply V.extV <;> simp only [M.out,M.act]
  · field_simp;linear_combination h₁
  linear_combination h₂
lemma trans_vin {N : ℕ} (hN : 0 < N) (i : ℕ) :
    (trans N i).act (vin N i) = vout N i:=by
  simp only [trans,pack,H.out,Int.cast_natCast]
  apply M.act_out hN
  have hh:=chain_U (i*N) ((N:ℚ)*i) ((N:ℚ)^4*0) 1 (N-1)
  rw [Nat.sub_add_cancel hN,← Nat.succ_mul] at hh
  have e:(↑(i*N):ℚ) = N*(i:ℚ):=by push_cast; ring
  rw [e] at hh
  convert hh using 2
  · apply V.extV <;> simp only [vin,U,Nat.cast_mul] <;> ring
  all_goals simp only [vout,Z,Nat.succ_eq_add_one,Nat.cast_mul,Nat.cast_add,Nat.cast_one] <;> ring
end
end Bala
namespace Bala
noncomputable section
def size (p r:ℕ):MF:=trans (p^r)
def diff (p r:ℕ):MF:=fun i =>
  ((size p (r+1) i).sub (size p r i)).div (q p (r+1))
def gap (p r:ℕ):MF:=fun i =>
  (((size p (r+1) i).sub (size p r i)).mid p).div (q p r)
variable {p r:ℕ} [Fact p.Prime]
lemma spos (r:ℕ):0 < p^r:=pow_pos (pp (p:=p)).pos _
lemma sodd (h7:7 ≤ p) (r:ℕ):Odd (p^r) :=
  ((pp (p:=p)).odd_of_ne_two (by omega)).pow
lemma size_det (h7:7 ≤ p) (r:ℕ) (i:ℤ):(size p r i).det = -1 :=
  trans_det (spos _) (sodd h7 _) i
lemma size_act (p r : ℕ) [Fact p.Prime] (i : ℕ) :
    (size p r i).act (vin (p^r) i) = vout (p^r) i:=trans_vin (spos _) _
lemma input_diffs (h7 : 7 ≤ p) (r i : ℕ) :
    Intg p (((vin (p^(r+1)) i).x - (vin (p^r) i).x)/q p (r+1)) ∧
    Intg p (((vin (p^(r+1)) i).y - (vin (p^r) i).y)/q p (r+1)) ∧
    Intg p (((vout (p^(r+1)) i).x - (vout (p^r) i).x)/q p (r+1)) ∧
    Intg p (((vout (p^(r+1)) i).y - (vout (p^r) i).y)/q p (r+1)):=by
  obtain ⟨a,b⟩:=seedB h7 i r
  obtain ⟨c,d⟩:=seedB h7 (i+1) r
  refine ⟨a,?_,?_,d⟩
  · apply (b.mul ((inat i).pow 2)).congr;dsimp [vin];ring
  apply (c.mul (((inat i).add ione).pow 2)).congr;dsimp [vout];ring
lemma testcols (h7 : 7 ≤ p) (h : MS p 1 (size p r)) (i : ℕ) :
    Intg p (((gap p r i).a * B (i*p^(r+1)) + (p:ℚ)^2*(gap p r i).b *
       i^2 * B (i*p^(r+1)-1))/(p:ℚ)^5) ∧
    Intg p (((gap p r i).c * B (i*p^(r+1)) + (p:ℚ)^2*(gap p r i).d *
       i^2 * B (i*p^(r+1)-1))/(p:ℚ)^3):=by
  obtain ⟨a,b,c,d⟩:=input_diffs h7 r i
  have t:=size_act p (r+1) i
  have u:=size_act p r i
  have ha:=(c.sub ((h.a.ev i).mul a)).sub ((h.b.ev i).mul b)
  have hc:=(d.sub ((h.c.ev i).mul a)).sub ((h.d.ev i).mul b)
  simp only [←t,←u,M.act,vin] at ha hc
  change Intg p _ ∧ Intg p _
  constructor
  · apply ha.congr
    simp only [gap,M.mid,M.sub,M.div,qsucc]; field_simp [pn (p:=p),qnz (p:=p)];ring
  apply hc.congr
  simp only [gap,M.mid,M.sub,M.div,qsucc];field_simp [pn (p:=p),qnz (p:=p)];ring
lemma extract_one {f g x y : ℚ} {k : ℕ}
    (h:Intg p ((f*x+(p:ℚ)^2*g*y)/(p:ℚ)^k))
    (ix:Intg p x⁻¹) (xn:x ≠ 0)
    (ig:Intg p (((p:ℚ)^2*g)/(p:ℚ)^k)) (iy:Intg p y) :
    Intg p (f/(p:ℚ)^k):=by
  apply ((h.sub (ig.mul iy)).mul ix).congr
  field_simp [pn (p:=p)];ring
lemma gap_first (h7 : 7 ≤ p) (h : MS p 1 (size p r))
    (s:MS p p (gap p r)) :
    Sm p 1 (fun i => (gap p r i).a/(p:ℚ)^2) ∧
    Sm p 1 (fun i => (gap p r i).c/(p:ℚ)^2):=by
  have lead (i : ℕ) (hi : i < 6) (hu : ¬ p ∣ base i) :
      Intg p ((gap p r i).a/(p:ℚ)^2) ∧ Intg p ((gap p r i).c/(p:ℚ)^2):=by
    obtain ⟨ix,xn⟩:=unitBn h7 (r+1) i hi hu
    obtain ⟨ha,hc⟩:=testcols h7 h i
    have iy:=((inat (p:=p) i).pow 2).mul (iB (i*p^(r+1)-1))
    rw [mul_assoc ((p:ℚ)^2*_)] at ha hc
    exact ⟨extract_one (ha.lo (j:=2) (by decide)) ix xn
      ((s.b.ev i).congr (by field_simp [pn (p:=p)])) iy,
      extract_one (hc.lo (j:=2) (by decide)) ix xn
      ((s.d.ev i).congr (by field_simp [pn (p:=p)])) iy⟩
  have h₀:=lead 0 (by decide) (pp (p:=p)).not_dvd_one
  have h₁ := lead 1 (by decide)
    (Nat.not_dvd_of_pos_of_lt (by decide) (by change 3<p;omega))
  norm_num only [Nat.cast_zero,Nat.cast_one] at h₀ h₁
  exact ⟨s.a.first2 h₀.1 h₁.1,s.c.first2 h₀.2 h₁.2⟩
lemma lower_fix (h7 : 7 ≤ p) (h : MS p 1 (size p r))
    (s:MS p p (gap p r)) (sc:Sm p 1 (fun i => (gap p r i).c/(p:ℚ)^2)) :
    Sm p 1 (fun i => (gap p r i).d/p):=by
  have step (i : ℕ) :
      Intg p (((gap p r i).c * B i + (p:ℚ)^2*(gap p r i).d *
        i^2 * B (i-1))/(p:ℚ)^3):=by
    have hh:=(testcols h7 h i).2
    obtain ⟨t,u⟩:=seedRed h7 i (r+1)
    apply ((hh.sub ((sc.ev i).mul t)).sub
        (((s.d.ev i).mul ((inat i).pow 2)).mul u)).congr
    field_simp [pn (p:=p)];ring
  have h₀:=step 0
  have h₁:=step 1
  have h₂:=step 2
  have h₃:=step 3
  have b2:B 2 = 19:=by rw [Bsmall _ (by decide)]; norm_num [base,List.getD]
  have b3:B 3 = 147:=by rw [Bsmall _ (by decide)]; norm_num [base,List.getD]
  norm_num [B0,B1,b2,b3] at h₀ h₁ h₂ h₃
  apply four_sample h7 s.c s.d h₀
  · apply h₁.congr;ring
  · apply h₂.congr;ring
  apply h₃.congr;ring
end
end Bala
namespace Bala
noncomputable section
variable {p r:ℕ} [Fact p.Prime]
lemma lower_div (h7 : 7 ≤ p) (h : MS p 1 (size p r))
    (s:MS p p (gap p r)) (sd:Sm p 1 (fun i => (gap p r i).d/p)) :
    Sm p 1 (fun i => (gap p r i).c/(p:ℚ)^3):=by
  apply samples h7 s.c 3 (by decide)
  intro i hi hu
  obtain ⟨ix,xn⟩:=unitBn h7 (r+1) i hi hu
  have hc:=(testcols h7 h i).2
  rw [mul_assoc ((p:ℚ)^2*_)] at hc
  apply extract_one hc ix xn _ (((inat i).pow 2).mul (iB _))
  apply (sd.ev i).congr
  field_simp [pn (p:=p)]
structure Regular (p r:ℕ):Prop where
  sm:MS p 1 (size p r)
  d:Sm p 1 (fun i => (size p r i).d/(p:ℚ)^3)
  c:Sm p 1 (fun i => (1-(size p r i).c)/p)
lemma reg0:Regular p 0:=by
  have h:size p 0 = fun x:ℤ => node (x:ℚ):=by funext x; simp [size,trans1]
  constructor <;> rw [h]
  · exact node_sm svar
  · simp only [node,zero_div];exact sc izero
  simp only [node,sub_self,zero_div];exact sc izero
lemma Regular.succ (s : Regular p r) (d : MS p 1 (diff p r)) :
    Regular p (r+1):=by
  constructor
  · apply (s.sm.add (d.scale (iq (r+1)))).congr
    intro i;apply M.extM <;> simp only [M.add,M.sc,diff,M.div,M.sub] <;> field_simp [qnz (p:=p)] <;> ring
  · apply (s.d.add (Sm.cmul (iq r) d.d)).congr
    intro i;simp only [diff,M.div,M.sub,qsucc]; field_simp [pn (p:=p),qnz (p:=p)];ring
  apply (s.c.sub (Sm.cmul ((iq r).mul (ipow 2)) d.c)).congr
  intro i;simp only [diff,M.div,M.sub,qsucc];field_simp [pn (p:=p),qnz (p:=p)];ring
lemma upper_fix (h7 : 7 ≤ p) (s : Regular p r)
    (sa:Sm p 1 (fun i => (gap p r i).a/(p:ℚ)^2))
    (sd:Sm p 1 (fun i => (gap p r i).d/p))
    (sc:Sm p 1 (fun i => (gap p r i).c/(p:ℚ)^3)) :
    Sm p 1 (fun i => (gap p r i).b/(p:ℚ)^3):=by
  have a:Sm p 1 (fun i => (size p (r+1) i).a):=by
    apply (s.sm.a.add (Sm.cmul (iq r) sa)).congr
    intro i;simp only [gap,M.mid,M.div,M.sub];field_simp [pn (p:=p),qnz (p:=p)];ring
  have c:Sm p 1 (fun i => (size p (r+1) i).c):=by
    apply (s.sm.c.add (Sm.cmul (iq (r+1)) sc)).congr
    intro i;simp only [gap,M.mid,M.div,M.sub,qsucc];field_simp [pn (p:=p),qnz (p:=p)];ring
  have inv (i:ℤ):Intg p ((size p (r+1) i).c)⁻¹ ∧ (size p (r+1) i).c ≠ 0:=by
    apply Intg.one_inv
    apply ((s.c.ev i).sub (((iq r).mul (ipow 2)).mul (sc.ev i))).congr
    simp only [gap,M.mid,M.div,M.sub];field_simp [pn (p:=p),qnz (p:=p)];ring
  apply ((((sa.mul s.d).add (a.mul sd)).sub (s.sm.b.mul sc)).mul (c.inv inv)).congr
  intro i
  have e:=(size_det h7 (r+1) i).trans (size_det h7 r i).symm
  unfold M.det at e
  simp only [gap,M.mid,M.div,M.sub]
  field_simp [pn (p:=p),qnz (p:=p),(inv i).2]
  linear_combination -e
lemma upper_div (h7 : 7 ≤ p) (h : MS p 1 (size p r))
    (s:MS p p (gap p r)) (sb:Sm p 1 (fun i => (gap p r i).b/(p:ℚ)^3)) :
    Sm p 1 (fun i => (gap p r i).a/(p:ℚ)^5):=by
  apply samples h7 s.a 5 (by decide)
  intro i hi hu
  obtain ⟨ix,xn⟩:=unitBn h7 (r+1) i hi hu
  have ha:=(testcols h7 h i).1
  rw [mul_assoc ((p:ℚ)^2*_)] at ha
  apply extract_one ha ix xn _ (((inat i).pow 2).mul (iB _))
  apply (sb.ev i).congr
  field_simp [pn (p:=p)]
lemma lift_gap (h7 : 7 ≤ p) (s : Regular p r) (t : MS p p (gap p r)) :
    MS p 1 (diff p r):=by
  obtain ⟨sa,sc⟩:=gap_first h7 s.sm t
  have d:=lower_fix h7 s.sm t sc
  have c:=lower_div h7 s.sm t d
  have b:=upper_fix h7 s sa d c
  have a:=upper_div h7 s.sm t b
  constructor
  · apply a.congr
    intro i;simp only [gap,diff,M.mid,M.div,M.sub,qsucc];field_simp [pn (p:=p)]
  · apply b.congr
    intro i;simp only [gap,diff,M.mid,M.div,M.sub,qsucc];ring
  · apply c.congr
    intro i;simp only [gap,diff,M.mid,M.div,M.sub,qsucc];ring
  apply d.congr
  intro i;simp only [gap,diff,M.mid,M.div,M.sub,qsucc];ring
end
end Bala
namespace Bala
noncomputable section
variable {p r:ℕ} [Fact p.Prime]
def pos (p j:ℕ) (x:ℤ):=(p:ℤ)*x+j
def pt (p j:ℕ) (x:ℤ):ℚ:=(p:ℚ)*x+j
lemma cast_pos (p j:ℕ) (x:ℤ):(pos p j x:ℚ) = pt p j x:=by
  simp [pos,pt]
lemma pt_int (p j:ℕ) [Fact p.Prime]:Sm p p (pt p j) :=
  svar'.add (sc (inat _))
lemma pt_unit {j : ℕ} (hj : 0 < j) (hj' : j < p) (x : ℤ) :
    Intg p (pt p j x)⁻¹ ∧ pt p j x ≠ 0:=by
  obtain ⟨hi,hn⟩:=shiftInt _ hj hj'
  apply inv_perturb hi hn
  apply (iz (p:=p) x).neg.congr
  unfold pt
  field_simp [pn (p:=p)];ring
lemma sWire {j : ℕ} (hj : 0 < j) (hj' : j < p) :
    MS p p (fun x => wire (pt p j x)) :=
  wire_sm (pt_int p j) ((pt_int p j).inv (pt_unit hj hj'))
def slab (p r j:ℕ):MF :=
  fun x => (run (p^r) ((p:ℚ)*x) 0 0 1 j).l
lemma slab0 (p r:ℕ) (x:ℤ):slab p r 0 x = size p r (pos p 0 x):=by
  rw [slab,run,size,← pack_l _ _ 0 0 1,cast_pos]
  simp [pt]
lemma slabS (p r j : ℕ) (x : ℤ) :
    slab p r (j+1) x = (size p r (pos p (j+1) x)).mul
      ((wire (pt p (j+1) x)).mul (slab p r j x)):=by
  simp only [slab,run,H.mul,H.phase,link]
  rw [show (p:ℚ)*x+(↑(j+1:ℕ):ℚ) = (pos p (j+1) x:ℚ) from (cast_pos ..).symm,pack_l,cast_pos];rfl
lemma run_l (N : ℕ) (x y z e a b c : ℚ) (j : ℕ) :
    (run N x y z e j).l = (run N x a b c j).l:=by
  induction j with
  | zero =>
    simp only [run,pack,H.out]
    exact congrArg (M.out N) (chain_l ..)
  | succ j ih =>
    simp only [run,H.mul,H.phase,link,ih]
    congr 1
    simp only [pack,H.out];exact congrArg (M.out N) (chain_l ..)
lemma slab_end (p r : ℕ) [Fact p.Prime] (x : ℤ) :
    (slab p r (p-1) x).out p = size p (r+1) x:=by
  rw [size,trans,pow_succ,pack_comp (spos _) p (pp (p:=p)).pos _ _ _ _ (one_pow _)]
  exact congrArg (M.out p) (run_l ..)
lemma slab_sm (s : MS p 1 (size p r)) (j : ℕ) (hj : j < p) :
    MS p p (slab p r j):=by
  induction j with
  | zero => exact (s.shift (0:ℕ)).congr (slab0 p r)
  | succ j ih =>
    exact ((s.shift (j+1:ℕ)).mul ((sWire (by omega) hj).mul
      (ih (by omega)))).congr (slabS p r j)
lemma slab_diff (s : Regular p r) (s' : Regular p (r+1)) (h : MS p 1 (diff p r))
    (j:ℕ) (hj:j < p) :
    MS p p (fun i => ((slab p (r+1) j i).sub (slab p r j i)).div (q p (r+1))):=by
  induction j with
  | zero =>
    simp only [slab0,diff] at *
    exact h.shift (0:ℕ)
  | succ j ih =>
    simp only [slabS]
    exact MS.deltaMul (s'.sm.shift (j+1:ℕ))
      ((sWire (by omega) hj).mul (slab_sm s.sm _ (by omega)))
      (h.shift (j+1:ℕ)) (MS.deltaMul (sWire (by omega) hj)
        (slab_sm s.sm _ (by omega)) (MS.refl _ _) (ih (by omega)))
lemma gap0:MS p p (gap p 0):=by
  have st:MS p p (fun x => (size p 0 x).mid p):=by
    have H:Sm p p (fun x:ℤ => (p:ℚ)^2*(11*(x:ℚ)*(x+1)+3)):=by
      apply ((((sc (inat 11)).mul svar').mul (svar'.add (sc ip))).add
        (sc ((ipow 2).mul (inat 3)))).congr
      intro i;push_cast;ring
    constructor
    · simpa [size,trans1,node,M.mid] using H
    · simp [size,trans1,node,M.mid];exact sc ione
    · simp [size,trans1,node,M.mid];exact sc ione
    simp [size,trans1,node,M.mid];exact sc izero
  apply ((slab_sm reg0.sm (p-1) (Nat.sub_lt (pp (p:=p)).pos (by decide))).sub st).congr
  intro i
  rw [gap,← slab_end p 0,q0]
  apply M.extM <;> simp only [M.mid,M.sub,M.div,M.out] <;> field_simp [pn (p:=p)]
lemma gapS (s : Regular p r) (s' : Regular p (r+1)) (h : MS p 1 (diff p r)) :
    MS p p (gap p (r+1)):=by
  apply (slab_diff s s' h (p-1) (Nat.sub_lt (pp (p:=p)).pos (by decide))).congr
  intro i;rw [gap,← slab_end p r,← slab_end p (r+1)]
  apply M.extM <;> simp only [M.mid,M.sub,M.div,M.out] <;>
    field_simp [pn (p:=p),qnz (p:=p)] <;> ring
theorem analytic (h7:7 ≤ p) (r:ℕ):Regular p r ∧ MS p 1 (diff p r):=by
  induction r with
  | zero => exact ⟨reg0,lift_gap h7 reg0 gap0⟩
  | succ r ih =>
    have s:=ih.1.succ ih.2
    exact ⟨s,lift_gap h7 s (gapS ih.1 s ih.2)⟩
end
end Bala
namespace Bala
noncomputable section
variable {p r:ℕ} [Fact p.Prime] {w s e:ℚ}
structure Stable (p:ℕ) (w s:ℚ) (A B:MF):Prop where
  l:MS p w A
  r:MS p w B
  d:MS p w (fun x => ((A x).sub (B x)).div s)
variable {A B C D:MF}
lemma Stable.mul (u : Stable p w s A B) (v : Stable p w s C D) :
    Stable p w s (fun i => (A i).mul (C i)) (fun i => (B i).mul (D i)) :=
  ⟨u.l.mul v.l,u.r.mul v.r,MS.deltaMul u.l v.r u.d v.d⟩
lemma Stable.add (u : Stable p w s A B) (v : Stable p w s C D) :
    Stable p w s (fun i => (A i).add (C i)) (fun i => (B i).add (D i)) :=
  ⟨u.l.add v.l,u.r.add v.r,MS.deltaAdd u.d v.d⟩
lemma Stable.scale (u : Stable p w s A B) (he : Intg p e) :
    Stable p w s (fun i => (A i).sc e) (fun i => (B i).sc e):=by
  refine ⟨u.l.scale he,u.r.scale he,(u.d.scale he).congr ?_⟩
  intro i;apply M.extM <;> simp only [M.div,M.sc,M.sub] <;> ring
lemma Stable.same (u:MS p w A):Stable p w s A A:=⟨u,u,MS.refl _ _⟩
lemma Stable.zero (u:MS p w A):Stable p w 1 A (fun _ => mz) :=
  ⟨u,msz,u.congr (by intro i;apply M.extM <;> simp [M.sub,M.div,mz])⟩
lemma Stable.const (u : Stable p w s A B) (i : ℤ) (t : ℚ) :
    Stable p t s (fun _ => A i) (fun _ => B i) :=
  ⟨u.l.const i t,u.r.const i t,u.d.const i t⟩
lemma Stable.shift (u : Stable p 1 s A B) (i : ℕ) :
    Stable p p s (fun x => A (pos p i x)) (fun x => B (pos p i x)) :=
  ⟨u.l.shift i,u.r.shift i,u.d.shift i⟩
lemma Stable.congr (u : Stable p w s A B) (e : ∀ i, C i = A i) (f : ∀ i, D i = B i) :
    Stable p w s C D:=by rw [funext e,funext f];exact u
lemma stable_size (h7 : 7 ≤ p) (r : ℕ) :
    Stable p 1 (q p (r+1)) (size p (r+1)) (size p r) :=
  ⟨(analytic h7 _).1.sm,(analytic h7 _).1.sm,(analytic h7 _).2⟩
abbrev FM:=ℤ → ℤ → M
abbrev FH:=ℤ → ℤ → H
structure Joint (p:ℕ) (w s:ℚ) (F G:FM):Prop where
  fst:∀ y,Stable p w s (fun x => F x y) (fun x => G x y)
  snd:∀ x,Stable p w s (F x) (G x)
variable {F G I J:FM}
lemma Joint.mul (u : Joint p w s F G) (v : Joint p w s I J) :
    Joint p w s (fun x y => (F x y).mul (I x y)) (fun x y => (G x y).mul (J x y)) :=
  ⟨fun y => (u.fst y).mul (v.fst y),fun x => (u.snd x).mul (v.snd x)⟩
lemma Joint.add (u : Joint p w s F G) (v : Joint p w s I J) :
    Joint p w s (fun x y => (F x y).add (I x y)) (fun x y => (G x y).add (J x y)) :=
  ⟨fun y => (u.fst y).add (v.fst y),fun x => (u.snd x).add (v.snd x)⟩
lemma Joint.scale (u : Joint p w s F G) (he : Intg p e) :
    Joint p w s (fun x y => (F x y).sc e) (fun x y => (G x y).sc e) :=
  ⟨fun y => (u.fst y).scale he,fun x => (u.snd x).scale he⟩
lemma Joint.congr (u : Joint p w s F G) (e : ∀ x y, I x y = F x y)
    (f:∀ x y,J x y = G x y):Joint p w s I J:=by
  rw [funext (fun x => funext (e x)),funext (fun x => funext (f x))];exact u
lemma Joint.shift (u : Joint p 1 s F G) (i : ℕ) :
    Joint p p s (fun x y => F (pos p i x) (pos p i y))
      (fun x y => G (pos p i x) (pos p i y)) :=
  ⟨fun y => (u.fst _).shift i,fun x => (u.snd _).shift i⟩
lemma Joint.left (u : Stable p w s A B) :
    Joint p w s (fun x _ => A x) (fun x _ => B x):=⟨fun _ => u,fun x => u.const x _⟩
lemma Joint.right (u : Stable p w s A B) :
    Joint p w s (fun _ y => A y) (fun _ y => B y):=⟨fun y => u.const y _,fun _ => u⟩
structure Mixed (p:ℕ) (w s:ℚ) (U V:FH):Prop where
  l:Joint p w s (fun x y => (U x y).l) (fun x y => (V x y).l)
  r:Joint p w s (fun x y => (U x y).r) (fun x y => (V x y).r)
  k:Joint p w s (fun x y => (U x y).k) (fun x y => (V x y).k)
variable {U V X Y:FH}
lemma Mixed.mul (u : Mixed p w s U V) (v : Mixed p w s X Y) :
    Mixed p w s (fun x y => (U x y).mul (X x y)) (fun x y => (V x y).mul (Y x y)) :=
  ⟨u.l.mul v.l,u.r.mul v.r,(u.l.mul v.k).add (u.k.mul v.r)⟩
lemma Mixed.phase (u : Mixed p w s U V) (he : Intg p e) :
    Mixed p w s (fun x y => (U x y).phase e) (fun x y => (V x y).phase e) :=
  ⟨u.l,u.r,u.k.scale he⟩
lemma Mixed.shift (u : Mixed p 1 s U V) (i : ℕ) :
    Mixed p p s (fun x y => U (pos p i x) (pos p i y))
      (fun x y => V (pos p i x) (pos p i y)) :=
  ⟨u.l.shift i,u.r.shift i,u.k.shift i⟩
lemma Mixed.congr (u : Mixed p w s U V) (e : ∀ x y, X x y = U x y)
    (f:∀ x y,Y x y = V x y):Mixed p w s X Y:=by
  rw [funext (fun x => funext (e x)),funext (fun x => funext (f x))];exact u
lemma link_mixed {j : ℕ} (hj : 0 < j) (hj' : j < p) (he : Intg p e) :
    Mixed p p s (fun x y => link (pt p j x) (pt p j y) 0 e)
      (fun x y => link (pt p j x) (pt p j y) 0 e):=by
  have hw:=sWire hj hj'
  have hu:=(pt_int p j).inv (pt_unit hj hj')
  refine ⟨Joint.left (Stable.same hw),Joint.right (Stable.same hw),?_⟩
  have h : Joint p p s (fun x y => tangent (pt p j x) (pt p j y))
      (fun x y => tangent (pt p j x) (pt p j y)) :=
    ⟨fun y => Stable.same (tangent_sm hu (sc (hu.ev y))),
      fun x => Stable.same (tangent_sm (sc (hu.ev x)) hu)⟩
  exact h.scale he
end
end Bala
namespace Bala
noncomputable section
def block (p r:ℕ) (e:ℚ):FH:=fun x y => pack (p^r) x y 0 e
def K (p r:ℕ) (e:ℚ):FM:=fun x y => (block p r e x y).k
def pre (p r j:ℕ) (e:ℚ):FH:=fun x y =>
    run (p^r) ((p:ℚ)*x) ((p:ℚ)*y) 0 e j
def mixedGap (p r:ℕ) (e:ℚ):FM:=fun x y =>
    ((((K p (r+1) e x y).sub (K p r e x y)).mid p).div ((p:ℚ)^4)).div (q p r)
variable {p r:ℕ} [Fact p.Prime] {e:ℚ}
lemma pre0 (p r : ℕ) (e : ℚ) (x y : ℤ) :
    pre p r 0 e x y = block p r e (pos p 0 x) (pos p 0 y):=by
  simp [pre,run,block,cast_pos,pt]
lemma preS (p r j : ℕ) (e : ℚ) (x y : ℤ) :
    pre p r (j+1) e x y =
      ((block p r e (pos p (j+1) x) (pos p (j+1) y)).phase (e^(j+1))).mul
        ((link (pt p (j+1) x) (pt p (j+1) y) 0 (e^(j+1))).mul (pre p r j e x y)):=by
  simp only [pre,run,block,cast_pos,pt]
lemma pre_end (h7 : 7 ≤ p) (he : e = 1 ∨ e = -1) (r : ℕ) (x y : ℤ) :
    (pre p r (p-1) e x y).out p = block p (r+1) e x y:=by
  have he':e^(p^r) = e:=by
    rcases he with rfl|rfl
    · exact one_pow _
    exact (sodd h7 r).neg_one_pow
  unfold pre block
  rw [pow_succ,pack_comp (spos _) p (pp (p:=p)).pos _ _ _ _ he',mul_zero]
lemma phaseInt (he:e = 1 ∨ e = -1):Intg p e:=by
  rcases he with rfl|rfl
  · exact ione
  exact ione.neg
lemma pre_mixed (he : e = 1 ∨ e = -1)
    (u:Mixed p 1 (q p r) (block p r e) (block p (r-1) e))
    (j:ℕ) (hj:j < p) :
    Mixed p p (q p r) (pre p r j e) (pre p (r-1) j e):=by
  induction j with
  | zero => exact (u.shift 0).congr (fun x y => pre0 ..) (fun x y => pre0 ..)
  | succ j ih =>
    have h:=(phaseInt (p:=p) he).pow (j+1)
    exact (((u.shift (j+1)).phase h).mul
      ((link_mixed (by omega) hj h).mul (ih (by omega)))).congr (fun x y => preS ..) (fun x y => preS ..)
lemma M.mid_out {u:ℚ} (hu:u ≠ 0) (A:M):(A.out u).mid u = A:=by
  apply M.extM <;> simp only [M.mid,M.out] <;> field_simp
lemma M.mid_sc (s u:ℚ) (A:M):(A.sc s).mid u = (A.mid u).sc s:=by
  apply M.extM <;> simp only [M.mid,M.sc] <;> ring
lemma M.mid_sub (s:ℚ) (A B:M):(A.sub B).mid s = (A.mid s).sub (B.mid s):=by
  apply M.extM <;> simp only [M.mid,M.sub] <;> ring
lemma pre_diff (h7 : 7 ≤ p) (he : e = 1 ∨ e = -1) (r : ℕ) (x y : ℤ) :
    mixedGap p r e x y =
      (((pre p r (p-1) e x y).k).sub
        (if r=0 then mz else (pre p (r-1) (p-1) e x y).k)).div (q p r):=by
  have heq (k : ℕ) :
      (K p (k+1) e x y).mid p = (pre p k (p-1) e x y).k.sc ((p:ℚ)^4):=by
    rw [K,←pre_end h7 he]
    simp only [H.out,M.mid_sc,M.mid_out (pn (p:=p))]
  rw [mixedGap,M.mid_sub,heq]
  cases r with
  | zero =>
    simp only [if_true,if_pos rfl,q0,K,pow_zero,block,pack_one,leaf]
    apply M.extM <;> simp only [M.div,M.sub,M.sc,mz,M.mid] <;> field_simp [pn (p:=p)] <;> ring
  | succ r =>
    rw [heq,if_neg (Nat.succ_ne_zero _),Nat.succ_sub_one]
    apply M.extM <;> simp only [M.div,M.sub,M.sc] <;>
      field_simp [pn (p:=p),qnz (p:=p)] <;> ring
structure Duo (p:ℕ) (w:ℚ) (F:FM):Prop where
  fst:∀ y,MS p w (fun x => F x y)
  snd:∀ x,MS p w (F x)
lemma gapK (h7 : 7 ≤ p) (he : e = 1 ∨ e = -1)
    (u:Mixed p 1 (q p r) (block p r e) (block p (r-1) e)) :
    Duo p p (mixedGap p r e):=by
  have t:=(pre_mixed he u (p-1) (Nat.sub_lt (pp (p:=p)).pos (by decide))).k
  constructor
  · intro y
    by_cases h:r=0
    · apply (t.fst y).l.congr
      intro x;rw [pre_diff h7 he,if_pos h,h,q0]
      apply M.extM <;> simp [M.sub,M.div,mz]
    apply (t.fst y).d.congr
    intro x;rw [pre_diff h7 he,if_neg h]
  intro x
  by_cases h:r=0
  · apply (t.snd x).l.congr
    intro y;rw [pre_diff h7 he,if_pos h,h,q0]
    apply M.extM <;> simp [M.sub,M.div,mz]
  apply (t.snd x).d.congr
  intro y;rw [pre_diff h7 he,if_neg h]
end
end Bala
namespace Bala
noncomputable section
def DK (p r:ℕ) (e:ℚ):FM:=fun x y =>
    ((K p (r+1) e x y).sub (K p r e x y)).div (q p (r+1))
variable {p r:ℕ} [Fact p.Prime] {e:ℚ}
lemma DK_side (h : Duo p p (mixedGap p r e)) (x y : ℤ) :
    Intg p (DK p r e x y).b ∧ Intg p (DK p r e x y).c ∧
    Intg p (DK p r e x y).d:=by
  have t:=h.fst y
  refine ⟨((t.b.ev x).mul ip).congr ?_,((t.c.ev x).mul ip).congr ?_,
    ((t.d.ev x).mul (ipow 3)).congr ?_⟩ <;>
      simp only [mixedGap,DK,M.mid,M.div,qsucc] <;> field_simp [pn (p:=p),qnz (p:=p)]
lemma DK_top (p r : ℕ) [Fact p.Prime] (e : ℚ) (x y : ℤ) :
    (DK p r e x y).a = (mixedGap p r e x y).a/p:=by
  simp only [mixedGap,DK,M.mid,M.div,qsucc]
  field_simp [pn (p:=p),qnz (p:=p)]
lemma DK_duo (h : Duo p p (mixedGap p r e)) (u v : ℤ)
    (t:Intg p (DK p r e u v).a) :
    Duo p 1 (DK p r e):=by
  rw [DK_top] at t
  have a:=(h.fst v).a.divide u t
  have b:=(h.snd u).a.divide v t
  constructor
  · intro y
    have d:=h.fst y
    refine ⟨(d.a.divide u (b.ev y)).congr (fun x => DK_top ..),
      (d.b.weak.mul (sc ip)).congr ?_,(d.c.weak.mul (sc ip)).congr ?_,
      (d.d.weak.mul (sc (ipow 3))).congr ?_⟩ <;> intro i <;>
      simp only [mixedGap,DK,M.mid,M.div,qsucc] <;> field_simp [pn (p:=p),qnz (p:=p)]
  intro x
  have d:=h.snd x
  refine ⟨(d.a.divide v (a.ev x)).congr (fun y => DK_top ..),
    (d.b.weak.mul (sc ip)).congr ?_,(d.c.weak.mul (sc ip)).congr ?_,
    (d.d.weak.mul (sc (ipow 3))).congr ?_⟩ <;> intro i <;>
    simp only [mixedGap,DK,M.mid,M.div,qsucc] <;> field_simp [pn (p:=p),qnz (p:=p)]
lemma MS.next {A B : MF} {s : ℚ} (u : MS p 1 B)
    (h:MS p 1 (fun i => ((A i).sub (B i)).div s)) (hi:Intg p s) (hn:s ≠ 0) :
    Stable p 1 s A B:=by
  refine ⟨(u.add (h.scale hi)).congr ?_,u,h⟩
  intro i;apply M.extM <;> simp only [M.div,M.add,M.sc,M.sub] <;> field_simp <;> ring
lemma mixed_next (h7 : 7 ≤ p) (e : ℚ)
    (u:Mixed p 1 (q p r) (block p r e) (block p (r-1) e))
    (h:Duo p 1 (DK p r e)) :
    Mixed p 1 (q p (r+1)) (block p (r+1) e) (block p r e):=by
  have v:=stable_size h7 r
  constructor
  · exact (Joint.left v).congr (fun x y => pack_l ..) (fun x y => pack_l ..)
  · exact (Joint.right v).congr (fun x y => pack_r ..) (fun x y => pack_r ..)
  exact ⟨fun y => MS.next (u.k.fst y).l (h.fst y) (iq _) (qnz _),
    fun x => MS.next (u.k.snd x).l (h.snd x) (iq _) (qnz _)⟩
lemma mixed_zero (p : ℕ) [Fact p.Prime] (e : ℚ) :
    Mixed p 1 (q p 0) (block p 0 e) (block p (0-1) e):=by
  have t:=Stable.same (s:=q p 0) (reg0 (p:=p)).sm
  constructor
  · exact (Joint.left t).congr (fun x y => pack_l ..) (fun x y => pack_l ..)
  · exact (Joint.right t).congr (fun x y => pack_r ..) (fun x y => pack_r ..)
  simp only [block,Nat.zero_sub,pow_zero,pack_one,leaf]
  exact ⟨fun _ => Stable.same msz,fun _ => Stable.same msz⟩
end
end Bala
namespace Bala
noncomputable section
def rem (z:ℚ) (A:H):=((A.z.sub A.l).sub (A.k.sc z)).div (z^2)
def steady (p:ℕ) (s:ℚ) (A B:M):Prop :=
  Stable p 1 s (fun _ => A) (fun _ => B)
variable {p r:ℕ} [Fact p.Prime] {s z:ℚ} {A B C D:M}
lemma steady.add (h : steady p s A B) (k : steady p s C D) :
    steady p s (A.add C) (B.add D):=Stable.add h k
lemma steady.mul (h : steady p s A B) (k : steady p s C D) :
    steady p s (A.mul C) (B.mul D):=Stable.mul h k
lemma steady.scale (h : steady p s A B) (hz : Intg p z) :
    steady p s (A.sc z) (B.sc z):=Stable.scale h hz
lemma steady.congr (h : steady p s A B) (a : C = A) (b : D = B) :
    steady p s C D:=by rw [a,b];exact h
structure Jet (p:ℕ) (s z:ℚ) (X Y:H):Prop where
  l:steady p s X.l Y.l
  k:steady p s X.k Y.k
  a:X.r = X.l
  b:Y.r = Y.l
  t:steady p s (rem z X) (rem z Y)
variable {X Y U V:H}
lemma ofrem (hz : z ≠ 0) (X : H) :
    X.z = X.l.add ((X.k.sc z).add ((rem z X).sc (z^2))):=by
  apply M.extM <;> simp only [rem,M.sub,M.sc,M.add,M.div] <;> field_simp <;> ring
lemma Jet.val (h : Jet p s z X Y) (hz : z ≠ 0) (hi : Intg p z) :
    steady p s X.z Y.z:=by
  rw [ofrem hz X,ofrem hz Y];exact h.l.add ((h.k.scale hi).add (h.t.scale (hi.pow 2)))
set_option maxHeartbeats 1000000 in
lemma rem_mul (hz : z ≠ 0) (X Y : H) (h : Y.r = Y.l) :
    rem z (X.mul Y) = ((rem z X).mul Y.z).add
      ((X.l.mul (rem z Y)).add (X.k.mul (Y.k.add ((rem z Y).sc z)))):=by
  apply M.extM <;> simp only [rem,H.mul,M.sub,M.add,M.sc,M.div,M.mul,h] <;> field_simp <;> ring
lemma Jet.mul (hz : z ≠ 0) (hi : Intg p z)
    (h:Jet p s z X Y) (k:Jet p s z U V) :
    Jet p s z (X.mul U) (Y.mul V):=by
  constructor
  · exact h.l.mul k.l
  · simp only [H.mul,k.a,k.b]
    exact (h.l.mul k.k).add (h.k.mul k.l)
  · simp only [H.mul,h.a,k.a]
  · simp only [H.mul,h.b,k.b]
  rw [rem_mul hz X U k.a,rem_mul hz Y V k.b]
  exact (h.t.mul (k.val hz hi)).add
    ((h.l.mul k.t).add (h.k.mul (k.k.add (k.t.scale hi))))
lemma wire_rem {m z : ℚ} (hm : m ≠ 0) (hz : z ≠ 0) (he : m^4-z ≠ 0) :
    rem z (link m m z 1) = (tangent m m).sc (m^4-z)⁻¹:=by
  apply M.extM <;> simp only [rem,link,wire,tangent,deform,M.sub,M.sc,M.div] <;>
    field_simp <;> ring
lemma wireJet {m z : ℚ} (im : Intg p m) (hm : m ≠ 0) (iu : Intg p m⁻¹)
    (hz:z ≠ 0) (iz:Intg p (z/p)) :
    Jet p s z (link m m z 1) (link m m z 1):=by
  have inv := inv_perturb (a:=m^4) (b:=m^4-z)
    (by simpa using iu.pow 4) (pow_ne_zero _ hm) (by simpa using iz)
  have st:steady p s (tangent m m) (tangent m m) :=
    Stable.same (tangent_sm (sc iu) (sc iu))
  refine ⟨Stable.same (wire_sm (sc im) (sc iu)),st.scale ione,rfl,rfl,?_⟩
  rw [wire_rem hm hz inv.2]
  exact st.scale inv.1
lemma chain_k (x y z a e : ℚ) (n : ℕ) :
    (chain x y z e n).k = (chain x y a e n).k:=by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [chain,leaf,H.mul,link,ih]
    rw [chain_r x y z e x a e,chain_r x y a e x a e]
lemma pack_k (N : ℕ) (x y z a e : ℚ) :
    (pack N x y z e).k = (pack N x y a e).k:=by
  simp only [pack,H.out]
  rw [chain_k _ _ _ ((N:ℚ)^4*a)]
lemma pack_diag (N : ℕ) (x z e : ℚ) :
    (pack N x x z e).r = (pack N x x z e).l:=by
  simp only [pack,H.out]
  exact congrArg (M.out N) (chain_r ..)
lemma rem_scale {s : ℚ} (hs : s ≠ 0) (z : ℚ) (A : H) :
    rem z (A.out s) = ((rem (s^4*z) A).out s).sc (s^8):=by
  by_cases hz:z = 0
  · subst z; apply M.extM <;> simp [rem,H.out,M.sc,M.div,M.out,M.sub]
  apply M.extM <;> simp only [rem,H.out,M.sc,M.div,M.out,M.sub] <;> field_simp <;> ring
end
end Bala
namespace Bala
noncomputable section
def full (p r:ℕ) (x:ℤ) (z:ℚ):H:=pack (p^r) x x z 1
def stage (p r j:ℕ) (x:ℤ) (z:ℚ):H :=
  run (p^r) ((p:ℚ)*x) ((p:ℚ)*x) z 1 j
def Jets (p r : ℕ) : Prop := ∀ x : ℤ, ∀ z : ℚ, z ≠ 0 → Intg p z →
  Jet p (q p r) z (full p r x z) (full p (r-1) x z)
variable {p r:ℕ} [Fact p.Prime] {s z:ℚ} {A B:M}
lemma stage0 (p r : ℕ) (x : ℤ) (z : ℚ) :
    stage p r 0 x z = full p r (pos p 0 x) z:=by
  simp [stage,run,full,cast_pos,pt]
lemma stageS (p r j : ℕ) (x : ℤ) (z : ℚ) :
    stage p r (j+1) x z =
      (full p r (pos p (j+1) x) z).mul
        ((link (pt p (j+1) x) (pt p (j+1) x) z 1).mul (stage p r j x z)):=by
  simp only [stage,run,full,one_pow,H.phase_one,cast_pos,pt]
lemma stage_end (p r : ℕ) [Fact p.Prime] (x : ℤ) (z : ℚ) :
    (stage p r (p-1) x ((p:ℚ)^4*z)).out p = full p (r+1) x z:=by
  rw [full,pow_succ p r,pack_comp (spos _) p (pp (p:=p)).pos _ _ _ _ (one_pow _)];rfl
lemma stage_jet (h : Jets p r) (x : ℤ) (hz : z ≠ 0) (iz : Intg p z)
    (j:ℕ) (hj:j < p) :
    Jet p (q p r) ((p:ℚ)^4*z) (stage p r j x ((p:ℚ)^4*z))
        (stage p (r-1) j x ((p:ℚ)^4*z)):=by
  have hn:=mul_ne_zero (pow_ne_zero 4 (pn (p:=p))) hz
  have ii:=(ipow 4).mul iz
  induction j with
  | zero => rw [stage0,stage0];exact h _ _ hn ii
  | succ j ih =>
    rw [stageS,stageS]
    obtain ⟨hu,hu'⟩:=pt_unit (by omega) hj x
    have hh : Intg p ((p:ℚ)^4*z/p) := ((ipow 3).mul iz).congr
      (by field_simp [pn (p:=p)])
    exact Jet.mul hn ii (h _ _ hn ii)
      (Jet.mul hn ii (wireJet ((pt_int p _).ev x) hu' hu hn hh) (ih (by omega)))
def blow (p:ℕ) (A:M):M:=(A.out p).sc ((p:ℚ)^8)
lemma blow_int (h:MS p 1 (fun _ => A)):MS p 1 (fun _ => blow p A):=by
  refine ⟨(Sm.cmul (ipow 6) h.a).congr ?_,Sm.cmul (ipow 8) h.b,Sm.cmul (ipow 8) h.c,
    Sm.cmul (ipow 8) (Sm.cmul (ipow 2) h.d)⟩
  intro i;simp only [blow,M.out,M.sc];field_simp [pn (p:=p)]
lemma blow_steady (h : steady p (q p r) A B) :
    steady p (q p (r+1)) (blow p A) (blow p B):=by
  unfold steady at h ⊢
  refine ⟨blow_int h.l,blow_int h.r,?_⟩
  refine ⟨(Sm.cmul (ipow 3) h.d.a).congr ?_,(Sm.cmul (ipow 5) h.d.b).congr ?_,
    (Sm.cmul (ipow 5) h.d.c).congr ?_,(Sm.cmul (ipow 7) h.d.d).congr ?_⟩ <;>
      intro i <;> simp only [blow,M.sc,M.out,M.div,M.sub,qsucc] <;>
      field_simp [pn (p:=p),qnz (p:=p)]
lemma full_rem (p r : ℕ) [Fact p.Prime] (x : ℤ) (z : ℚ) :
    rem z (full p (r+1) x z) =
      blow p (rem ((p:ℚ)^4*z) (stage p r (p-1) x ((p:ℚ)^4*z))):=by
  rw [←stage_end,rem_scale (pn (p:=p))];rfl
lemma rem0 (p:ℕ) (x:ℤ) (z:ℚ):rem z (full p 0 x z) = mz:=by
  apply M.extM <;> simp [rem,full,pack_one,leaf,M.div,M.sub,M.sc,mz]
lemma next_rem (h : Jets p r) (x : ℤ) (hz : z ≠ 0) (iz : Intg p z) :
    steady p (q p (r+1)) (rem z (full p (r+1) x z)) (rem z (full p r x z)):=by
  have t:=(stage_jet h x hz iz (p-1) (Nat.sub_lt (pp (p:=p)).pos (by decide))).t
  rw [full_rem]
  cases r with
  | zero =>
    rw [rem0]
    unfold steady at t
    have u:=Stable.zero t.l
    change steady p (q p 0) _ mz at u
    apply (blow_steady u).congr rfl
    apply M.extM <;> simp [blow,M.sc,M.out,mz]
  | succ r =>
    rw [full_rem]
    exact blow_steady t
lemma jets0:Jets p 0:=by
  intro x z hz iz
  simp only [Nat.zero_sub]
  have hw:steady p (q p 0) mz mz:=Stable.same msz
  refine ⟨?_,?_,pack_diag ..,pack_diag ..,?_⟩
  · rw [full,pack_l]
    exact Stable.same (reg0.sm.const x 1)
  · simp only [full,pow_zero,pack_one,leaf];exact hw
  rw [rem0];exact hw
lemma next_jets (h7 : 7 ≤ p) (h : Jets p r)
    (u:Mixed p 1 (q p (r+1)) (block p (r+1) 1) (block p r 1)) :
    Jets p (r+1):=by
  intro x z hz iz
  rw [Nat.add_sub_cancel]
  refine ⟨?_,?_,pack_diag ..,pack_diag ..,next_rem h x hz iz⟩
  · simp only [full,pack_l]
    exact (stable_size h7 r).const x 1
  simp only [full]
  rw [pack_k _ _ _ _ 0,pack_k (p^r) _ _ _ 0]
  exact (u.k.fst x).const x 1
end
end Bala
namespace Bala
noncomputable section
open A362728.HeightTwo.Terminating
def wt (N : ℕ) : ℕ → ℚ
  | 0 => 1
  | i+1 => wt N i / (((i:ℚ)+1)*(((i:ℚ)+1)^2+(N:ℚ)^2))
lemma wt_rec (N i : ℕ) :
    wt N (i+1)*((i:ℚ)+1)*(((i:ℚ)+1)^2+(N:ℚ)^2) = wt N i:=by
  rw [wt];field_simp
def mark (z:ℚ) (G:ℕ → ℚ) (i:ℕ):V :=
  ⟨(i:ℚ)^2*G i-z*((G i+2*G (i-1))/(i:ℚ)^2),G (i-1)⟩
lemma mark_act {N i : ℕ} (hi : 0 < i) (hl : i < N) (G : ℕ → ℚ) :
    (deform i ((N:ℚ)^4)).act (mark ((N:ℚ)^4) G i) =
      ⟨G i,(i:ℚ)^2*G (i-1)+(N:ℚ)^4*(2*G i+4*G (i-1))/(i:ℚ)^2⟩:=by
  have hn:(i:ℚ)^4 - (N:ℚ)^4 ≠ 0 :=
    sub_ne_zero.mpr (ne_of_lt (by exact_mod_cast Nat.pow_lt_pow_left hl (by decide:4 ≠ 0)))
  apply V.extV <;> simp only [deform,mark,M.act] <;> field_simp <;> ring
lemma mark_step {N i : ℕ} (hi : 0 < i) (hl : i+1 < N) (G : ℕ → ℚ)
    (h:adjoint ((N:ℚ)^4) G (fun j => ((j:ℚ)^2)⁻¹) i) :
    (node i).act ((deform i ((N:ℚ)^4)).act (mark ((N:ℚ)^4) G i)) =
      mark ((N:ℚ)^4) G (i+1):=by
  rw [mark_act hi (by omega)]
  apply V.extV <;> simp only [node,mark,M.act,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
  simp only [adjoint,Nat.cast_add,Nat.cast_one] at h
  field_simp at h ⊢
  linear_combination -h
  ring
lemma mark_initial {N : ℕ} (G : ℕ → ℚ) (h0 : G 0 = 1)
    (h1:G 1 = (3-2*(N:ℚ)^2)*wt N 1) :
    (node 0).act ⟨1,(N:ℚ)^2*(-5)⟩ = mark ((N:ℚ)^4) G 1:=by
  apply V.extV <;> norm_num [M.act,node,mark,h0,h1,wt]
  field_simp;ring
lemma mark_final {N : ℕ} (hn : 3 ≤ N) (G : ℕ → ℚ) (h1 : G (N-1) = 1)
    (h2:G (N-2) = -(3-5*(N:ℚ)+3*(N:ℚ)^2)*wt N 1) :
    (node (N-1:ℕ)).act ((deform (N-1:ℕ) ((N:ℚ)^4)).act (mark ((N:ℚ)^4) G (N-1))) =
      ⟨(N:ℚ)^2*(-2),1⟩:=by
  rw [mark_act (by omega) (by omega),h1,show N-1-1=N-2 by omega,h2]
  have h:(N:ℚ)-1 ≠ 0:=by
    have:1 < (N:ℚ):=by exact_mod_cast (show 1<N by omega)
    linarith
  apply V.extV <;> norm_num [node,M.act,wt,Nat.cast_sub (by omega:1 ≤ N)]
  field_simp;ring
lemma mark_chain {N : ℕ} (hn : 3 ≤ N) (ho : Odd N) :
    (chain 0 0 ((N:ℚ)^4) 1 (N-1)).z.act ⟨1,(N:ℚ)^2*(-5)⟩ =
      ⟨(N:ℚ)^2*(-2),1⟩:=by
  let G:=mirror N (wt N)
  have hu:∀ i,i < N-1 → wt N (i+1)*((i:ℚ)+1)*(((i:ℚ)+1)^2+(N:ℚ)^2) = wt N i :=
    fun i _ => wt_rec _ _
  have h1:wt N 1*(1+(N:ℚ)^2) = 1:=by simpa [wt] using wt_rec N 0
  obtain ⟨e0,e1,e2,e3⟩:=mirror_endpoints N hn ho (wt N) rfl h1
  have hd:∀ j:ℕ,0 < j → j < N → (j:ℚ)^2*((j:ℚ)^2)⁻¹=1:=by
    intro j hj _;field_simp
  have hi (n : ℕ) (hl : n+1 < N) :
      (chain 0 0 ((N:ℚ)^4) 1 n).z.act ⟨1,(N:ℚ)^2*(-5)⟩ = mark ((N:ℚ)^4) G (n+1):=by
    induction n with
    | zero => exact mark_initial G e0 e1
    | succ n ih =>
      rw [chain]
      simp only [H.mul,M.mul_act,leaf,link,zero_add,ih (by omega)]
      exact mark_step (by omega) hl G
        (mirror_adjoint N _ _ hu hd _ (by omega) hl)
  rw [show N-1=N-2+1 by omega,chain]
  simp only [H.mul,M.mul_act,leaf,link,zero_add,hi (N-2) (by omega),
    show N-2+1=N-1 by omega]
  exact mark_final hn G e3 e2
lemma mirror_value {N : ℕ} (hn : 0 < N) (ho : Odd N) :
    (pack N 0 0 1 1).z.act ⟨1,-5⟩ = ⟨-2,1⟩:=by
  by_cases h:3 ≤ N
  · simp only [pack,H.out,mul_zero,mul_one]
    apply M.act_out hn
    exact mark_chain h ho
  obtain ⟨k,hk⟩:=ho
  have:N = 1:=by omega
  rw [this,pack_one]
  apply V.extV <;> norm_num [leaf,node,M.act]
end
end Bala
namespace Bala
noncomputable section
variable {p r:ℕ} [Fact p.Prime]
def R (p r:ℕ):=rem 1 (full p r 0 1)
lemma mirror_row (h7 : 7 ≤ p) (r : ℕ) :
    (size p r 0).a + (K p r 1 0 0).a + (R p r).a -
      5*((size p r 0).b + (K p r 1 0 0).b + (R p r).b) = -2:=by
  have hh:(full p r 0 1).z.act ⟨1,-5⟩ = ⟨-2,1⟩:=by
    simpa [full] using mirror_value (spos (p:=p) r) (sodd h7 r)
  have hl:(full p r 0 1).l = size p r 0:=pack_l ..
  have hk:(full p r 0 1).k = K p r 1 0 0:=pack_k ..
  rw [ofrem (one_ne_zero:(1:ℚ) ≠ 0) (full p r 0 1),hl,hk] at hh
  have h:=congrArg V.x hh
  simp only [M.act,M.sc,M.add] at h
  unfold R
  linear_combination h
lemma pos_top (h7 : 7 ≤ p) (h : Jets p r)
    (u:Mixed p 1 (q p r) (block p r 1) (block p (r-1) 1)) :
    Intg p (DK p r 1 0 0).a:=by
  have t:=(analytic h7 r).2
  have d:=(DK_side (gapK h7 (Or.inl rfl) u) 0 0).1
  have m:steady p (q p (r+1)) (R p (r+1)) (R p r):=next_rem h 0 one_ne_zero ione
  unfold steady at m
  have tt:=(((t.b.ev 0).add d).add (m.d.b.ev 0)).ns 5
  apply ((tt.sub (t.a.ev 0)).sub (m.d.a.ev 0)).congr
  simp only [DK,diff,M.div,M.sub,Nat.cast_ofNat]
  field_simp [qnz (p:=p)]
  linear_combination mirror_row h7 (r+1) - mirror_row h7 r
theorem positive (h7 : 7 ≤ p) (r : ℕ) :
    Mixed p 1 (q p r) (block p r 1) (block p (r-1) 1) ∧ Jets p r:=by
  induction r with
  | zero => exact ⟨mixed_zero p _,jets0⟩
  | succ r ih =>
    have d:=DK_duo (gapK h7 (Or.inl rfl) ih.1) 0 0 (pos_top h7 ih.2 ih.1)
    have t:=mixed_next h7 1 ih.1 d
    exact ⟨t,next_jets h7 ih.2 t⟩
end
end Bala
namespace Bala
noncomputable section
def ur (j n:ℕ):V :=
  ⟨(-1:ℚ)^j*B (n-1),-(-1:ℚ)^j*(n:ℚ)^2*B n⟩
def zr (j n:ℕ):V :=
  ⟨(-1:ℚ)^j*(n:ℚ)^2*B (n-1),-(-1:ℚ)^j*B n⟩
lemma wire_zr (j n : ℕ) (hn : 0 < n) :
    (wire (-(n:ℚ))).act (zr j n) = ur j n:=by
  apply V.extV <;> simp only [wire,M.act,zr,ur] <;> field_simp <;> ring
lemma node_ur (j n : ℕ) (hn : 0 < n) :
    (node (-(n:ℚ))).act (ur j n) = zr (j+1) (n-1):=by
  obtain ⟨m,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hn.ne'
  apply V.extV <;> simp only [node,M.act,ur,zr,Nat.succ_sub_one,Nat.cast_succ,pow_succ _ j]
  · linear_combination -((-1:ℚ)^j) * Brecur m
  ring
lemma neg_at (t n : ℕ) (h : n ≤ t) :
    -(t:ℚ)+n = -((t-n:ℕ):ℚ):=by rw [Nat.cast_sub h];ring
lemma chain_ur (t : ℕ) (x z e : ℚ) (n : ℕ) (hn : n < t) :
    (chain (-(t:ℚ)) x z e n).l.act (ur 0 t) = zr (n+1) (t-(n+1)):=by
  induction n with
  | zero => exact node_ur _ _ hn
  | succ n ih =>
    simp only [chain,H.mul,M.mul_act,leaf,link,ih (by omega),neg_at _ _ hn.le]
    rw [wire_zr _ _ (by omega),node_ur _ _ (by omega)]
    simp only [Nat.sub_sub,Nat.succ_eq_add_one]
lemma area_add (a b c : V) :
    a.area ⟨b.x+c.x,b.y+c.y⟩ = a.area b + a.area c:=by simp only [V.area];ring
lemma M.area_add (A B : M) (u v : V) :
    u.area ((A.add B).act v) = u.area (A.act v) + u.area (B.act v):=by
  simp only [V.area,M.act,M.add];ring
lemma M.area_scale (A : M) (u v : V) (t : ℚ) :
    u.area ((A.sc t).act v) = t*u.area (A.act v):=by
  simp only [V.area,M.act,M.sc];ring
def pair (A:H) (u v:V):=(A.l.act u).area (A.k.act v)
lemma add_link (x y e : ℚ) (hx : x ≠ 0) (A : H) (u v : V) :
    pair ((leaf x y).mul ((link x y 0 e).mul A)) u v =
      -(pair A u v + e*((wire x).act (A.l.act u)).area
        ((tangent x y).act (A.r.act v))):=by
  have zero (T:M):mz.mul T = mz:=by apply M.extM <;> simp [M.mul,mz]
  have add_zero (T:M):T.add mz = T:=by apply M.extM <;> simp [M.add,mz]
  simp only [pair,H.mul,leaf,link,zero,add_zero,M.mul_act,M.area,node_det]
  rw [M.area_add,M.mul_act,M.area,wire_det hx,M.mul_act,M.area_scale]
  ring
lemma local_pair {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (j : ℕ) :
    ((wire (-(n:ℚ))).act (zr j n)).area ((tangent (-(n:ℚ)) m).act (Z m)) =
      -(-1:ℚ)^j * (25*(D m / m)*(D n / n)):=by
  rw [wire_zr _ _ hn,
      show D m = (B m+2*B (m-1))/5 from by linarith [fiveD hm],
      show D n = (B n+2*B (n-1))/5 from by linarith [fiveD hn]]
  simp only [tangent,M.act,Z,ur,V.area]
  field_simp;ring
open Finset
def summand (m t:ℕ) (e:ℚ) (j:ℕ):ℚ :=
  e^j * (D (m+j) / ((m+j:ℕ):ℚ)) * (D (t-j) / ((t-j:ℕ):ℚ))
def trace (m t:ℕ) (e:ℚ) (j:ℕ):ℚ :=
  pair (chain (-(t:ℚ)) m 0 e j) (ur 0 t) (U m)
lemma trace_step (m t : ℕ) (e : ℚ) (i : ℕ) (hi : i+1 < t) :
    trace m t e (i+1) =
      -(trace m t e i - (-1:ℚ)^(i+1)*25*summand m t e (i+1)):=by
  have hx:-(t:ℚ)+↑(i+1:ℕ) ≠ 0:=by
    rw [neg_at _ _ hi.le]; exact neg_ne_zero.mpr (by exact_mod_cast (Nat.sub_pos_of_lt hi).ne')
  unfold trace
  rw [chain,add_link _ _ _ hx,chain_ur _ _ _ _ _ (by omega),
    chain_r _ _ _ _ 0 0 0,chain_U]
  rw [neg_at _ _ hi.le,← Nat.cast_add,local_pair (by omega) (by omega)]
  unfold summand;ring
lemma trace_sum (m t : ℕ) (e : ℚ) (i : ℕ) (hi : i < t) :
    trace m t e i = (-1:ℚ)^i*25*∑ j ∈ range i,summand m t e (j+1):=by
  induction i with
  | zero => simp [trace,pair,chain,leaf,mz,M.act,V.area]
  | succ i ih =>
    rw [trace_step _ _ _ _ hi,ih (by omega),sum_range_succ,pow_succ]
    ring
end
end Bala
namespace Bala
noncomputable section
open Finset
def revIn (N b:ℕ):V :=
  ⟨B ((b+1)*N-1),-((b:ℚ)+1)^2*B ((b+1)*N)⟩
def negIdx (b:ℕ):ℤ:=-((b:ℤ)+1)
def revOut (N b:ℕ):V :=
  ⟨-(b:ℚ)^2*B (b*N-1),B (b*N)⟩
def corr (N a b:ℕ) (e:ℚ):ℚ :=
  (revOut N b).area (((pack N (negIdx b) a 0 e).k).act (vin N a))
def quad (N a b:ℕ) (e:ℚ):ℚ :=
  (N:ℚ)^2 * ∑ j ∈ range (N-1),summand (a*N) ((b+1)*N) e (j+1)
lemma pair_out {t : ℚ} (ht : t ≠ 0) (A : H) (u v : V) :
    pair (A.out t) u v =
      t^2 * pair A ⟨u.x,t^2*u.y⟩ ⟨v.x,t^2*v.y⟩:=by
  simp only [pair,H.out,M.sc,M.out,M.act,V.area]
  field_simp
lemma revIn_ur (N b : ℕ) :
    (⟨(revIn N b).x,(N:ℚ)^2*(revIn N b).y⟩:V) = ur 0 ((b+1)*N):=by
  apply V.extV <;> simp only [ur,revIn,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_zero] <;> ring
lemma corr_pair {N : ℕ} (hN : 0 < N) (ho : Odd N) (a b : ℕ) (e : ℚ) :
    corr N a b e = pair (pack N (negIdx b) a 0 e) (revIn N b) (vin N a):=by
  have eq:(pack N (negIdx b) a 0 e).l.act (revIn N b) = revOut N b:=by
    simp only [pack,H.out]
    apply M.act_out hN
    rw [revIn_ur,show (N:ℚ)*(negIdx b) = -(((b+1)*N:ℕ):ℚ) by simp [negIdx];ring]
    rw [chain_ur _ _ _ _ _ (by rw [Nat.succ_mul];omega),Nat.sub_add_cancel hN,
      show (b+1)*N-N = b*N by rw [Nat.succ_mul,Nat.add_sub_cancel]]
    apply V.extV <;> simp only [zr,revOut,ho.neg_one_pow,Nat.cast_mul] <;> ring
  unfold corr pair
  rw [eq]
lemma corr_trace {N : ℕ} (hN : 0 < N) (ho : Odd N) (a b : ℕ) (e : ℚ) :
    corr N a b e = (N:ℚ)^2 * trace (a*N) ((b+1)*N) e (N-1):=by
  rw [corr_pair hN ho,pack,pair_out (by positivity)]
  have hu:(⟨(vin N a).x,(N:ℚ)^2*(vin N a).y⟩:V) = U (a*N):=by
    apply V.extV <;> simp only [U,vin,Nat.cast_mul] <;> ring
  rw [hu,revIn_ur,trace,mul_zero,Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  rw [show (N:ℚ)*(negIdx b) = -(((b:ℚ)+1)*N) by simp [negIdx];ring,mul_comm (N:ℚ) a]
lemma corr_quad {N : ℕ} (hN : 0 < N) (ho : Odd N) (a b : ℕ) (e : ℚ) :
    corr N a b e = 25 * quad N a b e:=by
  have hn:N-1 < (b+1)*N:=by rw [Nat.succ_mul];omega
  have hev:Even (N-1):=by obtain ⟨n,h⟩:=ho; exact ⟨n,by omega⟩
  rw [corr_trace hN ho,trace_sum _ _ _ _ hn,hev.neg_one_pow,quad]
  ring
lemma skew_sum {N : ℕ} (hN : 0 < N) (ho : Odd N) :
    quad N 0 0 (-1) = 0:=by
  let f:=fun j => summand (0*N) ((0+1)*N) (-1) (j+1)
  have he (j:ℕ) (hj:j < N-1):f (N-1-1-j) = -f j:=by
    have hs:(-1:ℚ)^(N-(j+1)) = -(-1:ℚ)^(j+1):=by
      have hh:(-1:ℚ)^N = -1:=ho.neg_one_pow
      calc
        (-1:ℚ)^(N-(j+1)) = (-1:ℚ)^(N-(j+1))*((-1:ℚ)^(j+1)*(-1:ℚ)^(j+1)):=by
          rw [← mul_pow];norm_num
        _ = _:=by rw [← mul_assoc,← pow_add,Nat.sub_add_cancel (by omega),hh];ring
    dsimp [f,summand]
    simp only [zero_mul,zero_add,one_mul,show N-1-1-j+1=N-(j+1) by omega,
      show N-(N-(j+1))=j+1 by omega,hs]
    ring
  have h:(∑ j ∈ range (N-1),f j) = -(∑ j ∈ range (N-1),f j):=by
    calc
      _ = ∑ j ∈ range (N-1),f (N-1-1-j):=(sum_range_reflect f (N-1)).symm
      _ = ∑ j ∈ range (N-1),-f j:=sum_congr rfl fun j hj => he j (mem_range.mp hj)
      _ = _:=sum_neg_distrib f
  change (N:ℚ)^2 * (∑ j ∈ range (N-1),f j) = 0
  exact mul_eq_zero_of_right _ (by linarith)
lemma skew_zero {N : ℕ} (hN : 0 < N) (ho : Odd N) :
    corr N 0 0 (-1) = 0:=by rw [corr_quad hN ho,skew_sum hN ho,mul_zero]
end
end Bala
namespace Bala
noncomputable section
structure Twin (p:ℕ) (s a b:ℚ):Prop where
  l:Intg p a
  r:Intg p b
  d:Intg p ((a-b)/s)
variable {p r:ℕ} [Fact p.Prime] {s a b c d e:ℚ}
lemma Twin.congr (h:Twin p s a b) (ha:c = a) (hb:d = b):Twin p s c d:=by
  rw [ha,hb];exact h
lemma Twin.same (h:Intg p a):Twin p s a a:=⟨h,h,by rw [sub_self,zero_div];exact izero⟩
lemma Twin.add (h:Twin p s a b) (g:Twin p s c d):Twin p s (a+c) (b+d) :=
  ⟨h.l.add g.l,h.r.add g.r,(h.d.add g.d).congr (by ring)⟩
lemma Twin.sub (h:Twin p s a b) (g:Twin p s c d):Twin p s (a-c) (b-d) :=
  ⟨h.l.sub g.l,h.r.sub g.r,(h.d.sub g.d).congr (by ring)⟩
lemma Twin.neg (h:Twin p s a b):Twin p s (-a) (-b) :=
  ⟨h.l.neg,h.r.neg,h.d.neg.congr (by ring)⟩
lemma Twin.mul (h:Twin p s a b) (g:Twin p s c d):Twin p s (a*c) (b*d) :=
  ⟨h.l.mul g.l,h.r.mul g.r,((h.l.mul g.d).add (h.d.mul g.r)).congr (by ring)⟩
lemma Twin.inv (h : Twin p s a b)
    (u:Intg p a⁻¹ ∧ a ≠ 0) (v:Intg p b⁻¹ ∧ b ≠ 0) :
    Twin p s a⁻¹ b⁻¹:=by
  refine ⟨u.1,v.1,((h.d.neg.mul u.1).mul v.1).congr ?_⟩
  field_simp [u.2,v.2];ring
lemma Twin.step {r : ℕ} (u : Intg p b) (v : Intg p ((a-b)/q p r)) :
    Twin p (q p r) a b:=by
  refine ⟨(u.add (v.mul (iq r))).congr ?_,u,v⟩
  field_simp [qnz (p:=p)];ring
lemma twinB (h7 : 7 ≤ p) (r m : ℕ) :
    Twin p (q p (r+1)) (B (m*p^(r+1))) (B (m*p^r)) ∧
    Twin p (q p (r+1)) (B (m*p^(r+1)-1)) (B (m*p^r-1)):=by
  obtain ⟨u,v⟩:=seedB h7 m r
  exact ⟨⟨iB _,iB _,u⟩,⟨iB _,iB _,v⟩⟩
lemma twinXY (h7 : 7 ≤ p) (r b : ℕ) :
    Twin p (q p (r+1)) (revOut (p^(r+1)) b).x (revOut (p^r) b).x ∧
    Twin p (q p (r+1)) (revOut (p^(r+1)) b).y (revOut (p^r) b).y:=by
  obtain ⟨h,k⟩:=twinB h7 r b
  exact ⟨(Twin.same ((inat b).pow 2).neg).mul k,h⟩
lemma twinXY' (h7 : 7 ≤ p) (r a : ℕ) :
    Twin p (q p (r+1)) (vin (p^(r+1)) a).x (vin (p^r) a).x ∧
    Twin p (q p (r+1)) (vin (p^(r+1)) a).y (vin (p^r) a).y:=by
  obtain ⟨h,k⟩:=twinB h7 r a
  exact ⟨h,(Twin.same ((inat a).pow 2)).mul k⟩
lemma K_corr (p r a b : ℕ) (e : ℚ) :
    corr (p^r) a b e =
    (revOut (p^r) b).x * ((K p r e (negIdx b) a).c * (vin (p^r) a).x +
       (K p r e (negIdx b) a).d * (vin (p^r) a).y) -
    (revOut (p^r) b).y * ((K p r e (negIdx b) a).a * (vin (p^r) a).x +
       (K p r e (negIdx b) a).b * (vin (p^r) a).y):=by
  simp only [corr,K,block,M.act,V.area,Int.cast_natCast]
lemma skew_top (h7 : 7 ≤ p) (r : ℕ) :
    (K p r (-1) (negIdx 0) 0).a = 0:=by
  have h:=skew_zero (spos (p:=p) r) (sodd h7 r)
  rw [K_corr] at h
  simpa [revOut,vin,B0] using h
lemma neg_top (h7 : 7 ≤ p) (r : ℕ) :
    Intg p (DK p r (-1) (negIdx 0) 0).a:=by
  simp only [DK,M.div,M.sub,skew_top h7,sub_zero,zero_div];exact izero
theorem negative (h7 : 7 ≤ p) (r : ℕ) :
    Mixed p 1 (q p r) (block p r (-1)) (block p (r-1) (-1)):=by
  induction r with
  | zero => exact mixed_zero p _
  | succ r ih =>
    have d:=DK_duo (gapK h7 (Or.inr rfl) ih) (negIdx 0) 0 (neg_top h7 r)
    exact mixed_next h7 (-1) ih d
lemma signed_mix (h7 : 7 ≤ p) (r : ℕ) (he : e = 1 ∨ e = -1) :
    Mixed p 1 (q p (r+1)) (block p (r+1) e) (block p r e):=by
  rcases he with rfl|rfl
  · exact (positive h7 (r+1)).1
  exact negative h7 (r+1)
lemma corr_d (h7 : 7 ≤ p) (r a b : ℕ) (he : e = 1 ∨ e = -1) :
    Intg p ((corr (p^(r+1)) a b e - corr (p^r) a b e)/q p (r+1)):=by
  have t : Stable p 1 (q p (r+1)) (fun i => K p (r+1) e (negIdx b) i)
      (fun i => K p r e (negIdx b) i):=(signed_mix h7 r he).k.snd (negIdx b)
  obtain ⟨x,y⟩:=twinXY h7 r b
  obtain ⟨u,v⟩:=twinXY' h7 r a
  have ta:=Twin.step (t.r.a.ev a) (t.d.a.ev a)
  have tb:=Twin.step (t.r.b.ev a) (t.d.b.ev a)
  have tc:=Twin.step (t.r.c.ev a) (t.d.c.ev a)
  have td:=Twin.step (t.r.d.ev a) (t.d.d.ev a)
  rw [K_corr,K_corr]
  exact ((x.mul ((tc.mul u).add (td.mul v))).sub (y.mul ((ta.mul u).add (tb.mul v)))).d
lemma quad_d (h7 : 7 ≤ p) (r a b : ℕ) (he : e = 1 ∨ e = -1) :
    Intg p ((quad (p^(r+1)) a b e - quad (p^r) a b e)/q p (r+1)):=by
  have h:=corr_d h7 r a b he
  rw [corr_quad (spos _) (sodd h7 _),corr_quad (spos _) (sodd h7 _)] at h
  apply (h.mul ((small h7 (k:=5) (by decide) (by decide)).pow 2)).congr
  push_cast;ring
end
end Bala
namespace Bala
noncomputable section
open Finset
def logterm (i:ℕ):ℚ:=if i%2 = 1 then 2 * D i / i else 0
def coeff (N i:ℕ):ℚ:=N*logterm i - if N ∣ i then logterm (i/N) else 0
def cut (N a b:ℕ):ℚ :=
  ∑ j ∈ range (N-1),coeff N (a*N+(j+1)) * coeff N ((b+1)*N-(j+1))
lemma logterm_eq (i:ℕ):logterm i = (1-(-1:ℚ)^i)*(D i / i):=by
  rcases Nat.even_or_odd i with h|h
  · rw [logterm,h.neg_one_pow,Nat.even_iff.mp h]
    norm_num
  rw [logterm,h.neg_one_pow,Nat.odd_iff.mp h]
  norm_num;ring
lemma parity_mul {N : ℕ} (ho : Odd N) (a : ℕ) :
    (-1:ℚ)^(a*N) = (-1:ℚ)^a:=by rw [Nat.mul_comm,pow_mul,ho.neg_one_pow]
lemma coeff_eq {N : ℕ} (hN : 0 < N) (ho : Odd N) (a : ℕ) :
    coeff N (a*N) = (1-(-1:ℚ)^a)*((D (a*N)-D a)/a):=by
  rw [coeff,if_pos (dvd_mul_left _ _),Nat.mul_div_cancel _ hN,logterm_eq,logterm_eq,
    parity_mul ho,Nat.cast_mul]
  have hn:(N:ℚ) ≠ 0:=by positivity
  rw [div_mul_eq_div_div]
  field_simp [hn]
lemma coeff_inside {N i : ℕ} (h : ¬ N ∣ i) :
    coeff N i = N*(1-(-1:ℚ)^i)*(D i/i):=by
  rw [coeff,if_neg h,sub_zero,logterm_eq,mul_assoc]
lemma parity_sub (t i : ℕ) (h : i ≤ t) :
    (-1:ℚ)^(t-i) = (-1:ℚ)^t*(-1:ℚ)^i:=by
  rw [show t = t-i+i from (Nat.sub_add_cancel h).symm] at *
  rw [Nat.add_sub_cancel,pow_add,mul_assoc,←mul_pow]
  norm_num
lemma pair_inside {N i : ℕ} (ho : Odd N) (a b : ℕ) (hi : 0 < i) (hl : i < N) :
    coeff N (a*N+i) * coeff N ((b+1)*N-i) =
      (N:ℚ)^2*((1+(-1:ℚ)^a*(-1:ℚ)^(b+1))*summand (a*N) ((b+1)*N) 1 i -
        ((-1:ℚ)^a+(-1:ℚ)^(b+1))*summand (a*N) ((b+1)*N) (-1) i):=by
  have hh:i ≤ (b+1)*N:=by rw [Nat.succ_mul];omega
  have hx:¬ N ∣ a*N+i:=fun h =>
    Nat.not_dvd_of_pos_of_lt hi hl ((Nat.dvd_add_right (dvd_mul_left N a)).mp h)
  have hy:¬ N ∣ (b+1)*N-i:=by
    intro h
    have d:=Nat.dvd_sub (dvd_mul_left N (b+1)) h
    rw [Nat.sub_sub_self hh] at d
    exact Nat.not_dvd_of_pos_of_lt hi hl d
  have hs:((-1:ℚ)^i)^2 = 1:=by rw [←pow_mul,Nat.mul_comm,pow_mul];norm_num
  rw [coeff_inside hx,coeff_inside hy,pow_add,parity_mul ho,parity_sub _ _ hh,parity_mul ho]
  unfold summand
  rw [one_pow]
  generalize ((-1:ℚ)^i) = w at hs ⊢
  linear_combination ((N:ℚ)^2*(-1:ℚ)^a*(-1:ℚ)^(b+1)*(D (a*N+i)/((a*N+i:ℕ):ℚ))*
    (D ((b+1)*N-i)/(((b+1)*N-i:ℕ):ℚ))) * hs
lemma cut_eq {N : ℕ} (ho : Odd N) (a b : ℕ) :
    cut N a b =
      (1+(-1:ℚ)^a*(-1:ℚ)^(b+1))*quad N a b 1 -
      ((-1:ℚ)^a+(-1:ℚ)^(b+1))*quad N a b (-1):=by
  unfold cut quad
  simp only [mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  rw [pair_inside ho a b (by omega) (by omega)]
  ring
variable {p r:ℕ} [Fact p.Prime]
lemma ic (p:ℕ) [Fact p.Prime] (i:ℕ):Intg p ((-1:ℚ)^i):=ione.neg.pow _
lemma cut_diff (h7 : 7 ≤ p) (r a b : ℕ) :
    Intg p ((cut (p^(r+1)) a b - cut (p^r) a b)/q p (r+1)):=by
  rw [cut_eq (sodd h7 _),cut_eq (sodd h7 _)]
  have t:=(ione.add ((ic p a).mul (ic p (b+1)))).mul (quad_d h7 r a b (Or.inl rfl))
  have u:=((ic p a).add (ic p (b+1))).mul (quad_d h7 r a b (Or.inr rfl))
  apply (t.sub u).congr;ring
lemma div_seed (h7 : 7 ≤ p) (a r : ℕ) :
    Intg p (((D (a*p^(r+1))-D (a*p^r))/a)/q p (r+1)):=by
  induction a using Nat.strong_induction_on generalizing r with
  | h a ih =>
    by_cases ha:a = 0
    · simp [ha];exact izero
    have hap:=Nat.pos_of_ne_zero ha
    by_cases hd:p ∣ a
    · obtain ⟨b,hb⟩ := hd
      have hlt:b < a:=by
        rw [hb] at hap ⊢
        have hb0:b ≠ 0:=by intro hb0; simp [hb0] at hap
        have hb1:=Nat.pos_of_ne_zero hb0
        nlinarith
      apply ((ih b hlt (r+1)).mul (ipow 2)).congr
      rw [hb,mul_comm p b,mul_assoc b p,mul_assoc b p,←pow_succ',←pow_succ',qsucc (r+1)]
      push_cast;field_simp [pn (p:=p),qnz (p:=p)]
    obtain ⟨b,c,_,hc⟩:=seedCD h7 a r hap
    have hi:Intg p (a:ℚ)⁻¹:=by
      simpa using invz (p:=p) (n:=a) (by exact_mod_cast hd)
    apply ((iz c).mul hi).congr
    rw [hc];field_simp [qnz (p:=p)]
lemma endpoint_diff (h7 : 7 ≤ p) (r a : ℕ) :
    Intg p ((coeff (p^(r+1)) (a*p^(r+1)) - coeff (p^r) (a*p^r))/q p (r+1)):=by
  rw [coeff_eq (spos _) (sodd h7 _),coeff_eq (spos _) (sodd h7 _)]
  apply ((ione.sub (ic p a)).mul (div_seed h7 a r)).congr;ring
lemma endpoint_int (h7:7 ≤ p) (r a:ℕ):Intg p (coeff (p^r) (a*p^r)):=by
  induction r with
  | zero => simp [coeff];exact izero
  | succ r ih => exact (Twin.step ih (endpoint_diff h7 r a)).l
lemma endpoint (h7 : 7 ≤ p) (r a : ℕ) :
    Twin p (q p (r+1)) (coeff (p^(r+1)) (a*p^(r+1))) (coeff (p^r) (a*p^r)) :=
  Twin.step (endpoint_int h7 r a) (endpoint_diff h7 r a)
end
end Bala
namespace Bala
noncomputable section
open Finset
lemma sum_blocks (f : ℕ → ℚ) (j N : ℕ) :
    (∑ i ∈ range (j*N),f i) = ∑ a ∈ range j,∑ i ∈ range N,f (a*N+i):=by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ _ j]
def part (N j a:ℕ):=coeff N (a*N)*coeff N ((j-a)*N) + cut N a (j-a-1)
lemma coeff_sq (j : ℕ) {N : ℕ} (hN : 0 < N) :
    PowerSeries.coeff (N*j) ((PowerSeries.mk (coeff N))^2) =
      ∑ a ∈ range j,part N j a:=by
  rw [sq,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [PowerSeries.coeff_mk]
  have h0:coeff N 0 = 0:=by simp [coeff,logterm]
  rw [sum_range_succ,Nat.sub_self,h0,mul_zero,add_zero,Nat.mul_comm N j,sum_blocks]
  apply sum_congr rfl
  intro a ha
  have ha':=mem_range.mp ha
  rw [show (∑ i ∈ range N,coeff N (a*N+i) * coeff N (j*N-(a*N+i))) =
    (∑ i ∈ range ((N-1)+1),coeff N (a*N+i) * coeff N (j*N-(a*N+i))) by
      rw [Nat.sub_add_cancel hN]]
  rw [sum_range_succ',part,add_comm]
  simp only [Nat.add_zero,Nat.sub_mul]
  congr 1
  unfold cut
  apply sum_congr rfl
  intro i _
  rw [Nat.sub_add_eq,show j-a-1+1=j-a by omega,Nat.sub_mul]
variable {p:ℕ} [Fact p.Prime]
lemma part_diff (h7 : 7 ≤ p) (r j a : ℕ) :
    Intg p ((part (p^(r+1)) j a - part (p^r) j a)/q p (r+1)):=by
  apply (((endpoint h7 r a).mul (endpoint h7 r (j-a))).d.add
    (cut_diff h7 r a (j-a-1))).congr
  unfold part;ring
lemma intSum (f : ℕ → ℚ) (j : ℕ) (h : ∀ a, Intg p (f a)) :
    Intg p (∑ a ∈ range j,f a):=by
  induction j with
  | zero => simp;exact izero
  | succ j ih => rw [sum_range_succ];exact ih.add (h j)
theorem all_levels (h7 : 7 ≤ p) (r j : ℕ) :
    ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧
      PowerSeries.coeff (p^(r+1)*j) ((PowerSeries.mk (coeff (p^(r+1))))^2) -
      PowerSeries.coeff (p^r*j) ((PowerSeries.mk (coeff (p^r)))^2) =
        (p:ℚ)^(3*(r+1))*u/v:=by
  rw [coeff_sq _ (spos _),coeff_sq _ (spos _)]
  have h:=intSum _ j (part_diff h7 r j)
  rw [←sum_div,sum_sub_distrib] at h
  obtain ⟨u,v,hv,e⟩:=h
  refine ⟨u,v,hv,?_⟩
  have hn:(v:ℚ) ≠ 0:=by
    exact_mod_cast (show v ≠ 0 from fun eq => hv (eq ▸ dvd_zero _))
  change _ = q p (r+1)*u/v
  field_simp [qnz (p:=p)] at e ⊢
  linear_combination e
end
end Bala
theorem A727asm.d2:OMA.R_oeis_a362727_R1_H3_R1_H3_R1.H2:=by
  intro A hA p hp h7 r j hr _
  letI:Fact p.Prime:=⟨hp⟩
  have hg (i:ℕ):(if i % 2 = 1 then 2 * (A i:ℚ) / i else 0) = Bala.logterm i:=by
    unfold Bala.logterm
    split_ifs with h
    · have ha:A i = Classical.choose OMA.SisterRank1.cc_ex i:=by
        rw [hA,SisterSteps.AltA208675.alt_eq_A208675 i (by omega),OMA.SisterRank1.cc_def]
      rw [ha]; rfl
    · rfl
  simp_rw [hg]
  obtain ⟨r,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  exact Bala.all_levels h7 r j
theorem A727asm.h1:OMA.R_oeis_a362727_R1.H1:=by
  intro p hp _ m s hm hs
  rw [SisterSteps.AltA208675.alt_eq_A208675 _ (Nat.mul_pos hm (pow_pos hp.pos _)),
    SisterSteps.AltA208675.alt_eq_A208675 _ (Nat.mul_pos hm (pow_pos hp.pos _))]
  exact OMA.SisterSeed.seed_full p hp m s hm hs
theorem OMA.solution:type_of% @OMA.S_oeis_a362727.main :=
  OMA.R_oeis_a362727_R1.main A727asm.h1 A727asm.h2
    (OMA.R_oeis_a362727_R1_H3_R1.main A727asm.h1 A727asm.h2
      (OMA.R_oeis_a362727_R1_H3_R1_H3_R1.main A727asm.d1 A727asm.d2))
