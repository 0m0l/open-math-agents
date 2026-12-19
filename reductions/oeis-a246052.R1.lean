import OMAStatements.S_oeis_a246052

-- Credit: @nixhound
namespace OMA.R_oeis_a246052_R1
open OMA.S_oeis_a246052 Finset Real

-- The remaining primes in factorial range.
def H1 : Prop := ∀ n k : ℕ, 2 ≤ n → 0 < k → k < n →
  5 ≤ A240978 n → A240978 n ≤ 2*n → A240978 n ∣ T n k

-- Beyond factorial range only the Bernoulli and exponential factors contribute.
def H2 : Prop := ∀ n k : ℕ, 2 ≤ n → 0 < k → k < n → 2*n < A240978 n →
  let f (i : ℕ) := bernoulli (2*i) * ((4:ℚ)^i-2)
  padicNorm (A240978 n) (f n) <
    padicNorm (A240978 n) (f (n-k)) * padicNorm (A240978 n) (f k)



theorem bern_norm {p m : ℕ} [Fact p.Prime] (hp : p ≤ 2*m+1)
    (hd : p-1 ∣ 2*m) : padicNorm p (bernoulli (2*m)) = p := by
  let S := (range (2*m+2)).filter (fun q => q.Prime ∧ q-1 ∣ 2*m)
  have hpP := Fact.out (p := p.Prime)
  have hm' : p ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega),hpP,hd⟩
  let t := ∑ q ∈ S.erase p, (1:ℚ)/q
  have ht : padicNorm p t ≤ 1 := by
    apply padicNorm.sum_le' _ zero_le_one
    intro q hq
    have qP := (mem_filter.mp (mem_of_mem_erase hq)).2.1
    have : Fact q.Prime := ⟨qP⟩
    rw [padicNorm.div,padicNorm.one,padicNorm.padicNorm_of_prime_of_ne (ne_of_mem_erase hq).symm]
    norm_num
  obtain ⟨z,hz⟩ := Bernoulli.vonStaudt_clausen m
  have hsum : (1:ℚ)/p+t = ∑ q ∈ S, (1:ℚ)/q := add_sum_erase S (fun q => (1:ℚ)/q) hm'
  change (z:ℚ) = bernoulli (2*m) + ∑ q ∈ S, (1:ℚ)/q at hz
  have ha : padicNorm p ((z:ℚ)-t) ≤ 1 :=
    padicNorm.sub.trans (max_le (padicNorm.of_int _) ht)
  have hb : padicNorm p (-(1/(p:ℚ))) = p := by
    rw [padicNorm.neg,padicNorm.div,padicNorm.one,padicNorm.padicNorm_p_of_prime]
    simp
  have hh : padicNorm p ((z:ℚ)-t) < padicNorm p (-(1/(p:ℚ))) := by
    rw [hb]
    exact ha.trans_lt (by exact_mod_cast hpP.one_lt)
  have he : bernoulli (2*m) = ((z:ℚ)-t) + -(1/p) := by linarith
  rw [he,padicNorm.add_eq_max_of_ne hh.ne,max_eq_right hh.le,hb]

theorem norm_r {p : ℕ} [Fact p.Prime] (hp : p = 2 ∨ p = 3) {m : ℕ} (hm : 0 < m) :
    padicNorm p (r m) = (p:ℚ)/padicNorm p ((2*m).factorial : ℕ) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hb := bern_norm (p := p) (m := j+1) (by rcases hp with rfl|rfl <;> omega)
    (by rcases hp with rfl|rfl <;> simp)
  have he : r (j+1) = (-1:ℚ)^(j+1+1) * bernoulli (2*(j+1)) *
      ((2:ℚ)*4^j-1)/((2*(j+1)).factorial:ℕ) := by
    unfold r
    rw [pow_succ (4:ℚ)]
    ring
  have hnat : 1 ≤ 2*4^j := by have := Nat.pow_pos (by decide : 0 < 4) (n := j); omega
  have hunit : padicNorm p ((2:ℚ)*4^j-1) = 1 := by
    rw [show (2:ℚ)*4^j-1 = ((2*4^j-1:ℕ):ℚ) by push_cast [Nat.cast_sub hnat]; rfl]
    apply (padicNorm.nat_eq_one_iff _).mpr
    rcases hp with rfl|rfl
    · omega
    · have hpow : 4^j % 3 = 1 := by simp [Nat.pow_mod]
      omega
  have hsign (t : ℕ) : padicNorm p ((-1:ℚ)^t) = 1 := by
    induction t with
    | zero => simp
    | succ t ih => rw [pow_succ,padicNorm.mul,ih,padicNorm.neg,padicNorm.one,one_mul]
  rw [he,padicNorm.div,padicNorm.mul,padicNorm.mul,hsign,hb,hunit,one_mul,mul_one]

theorem quotient_norm {p : ℕ} [Fact p.Prime] (hp : p=2 ∨ p=3)
    {n k : ℕ} (hk : 0 < k) (hkn : k < n) :
    padicNorm p (r (n-k)*r k/r n) = p * padicNorm p (((2*n).choose (2*k) : ℕ):ℚ) := by
  have hfact := Nat.choose_mul_factorial_mul_factorial (show 2*k ≤ 2*n by omega)
  rw [show 2*n-2*k = 2*(n-k) by omega] at hfact
  have hprod : padicNorm p (((2*n).choose (2*k) : ℕ):ℚ) *
      padicNorm p ((2*k).factorial : ℕ) * padicNorm p ((2*(n-k)).factorial : ℕ) =
      padicNorm p ((2*n).factorial : ℕ) := by
    rw [← padicNorm.mul,← padicNorm.mul]
    exact congrArg (padicNorm p) (by exact_mod_cast hfact)
  have hne (m : ℕ) : padicNorm p (m.factorial:ℕ) ≠ 0 :=
    padicNorm.nonzero (by exact_mod_cast Nat.factorial_ne_zero m)
  have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast (Fact.out (p := p.Prime)).ne_zero
  rw [padicNorm.div,padicNorm.mul,norm_r hp (by omega),norm_r hp hk,norm_r hp (by omega)]
  field_simp [hne,hp0]
  linear_combination hprod.symm

theorem num_unit {p : ℕ} [Fact p.Prime] {a : ℚ} (h : p ∣ a.den) :
    padicNorm p a.num = 1 := by
  apply (padicNorm.int_eq_one_iff _).mpr
  intro hn
  have hn' : p ∣ a.num.natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hn)
  have := Nat.dvd_gcd hn' h
  rw [a.reduced.gcd_eq_one] at this
  exact (Fact.out (p := p.Prime)).not_dvd_one this

theorem dvd_den_iff {p : ℕ} [Fact p.Prime] (a : ℚ) :
    p ∣ a.den ↔ 1 < padicNorm p a := by
  have he : padicNorm p a = padicNorm p a.num / padicNorm p a.den := by
    rw [← padicNorm.div,Rat.num_div_den]
  rw [he]
  have hpos : 0 < padicNorm p a.den := lt_of_le_of_ne (padicNorm.nonneg _)
    (padicNorm.nonzero (by exact_mod_cast a.den_ne_zero)).symm
  rw [lt_div_iff₀ hpos,one_mul]
  constructor
  · intro h
    rw [num_unit h]
    exact (padicNorm.nat_lt_one_iff _).mpr h
  · intro h
    exact (padicNorm.nat_lt_one_iff _).mp (h.trans_le (padicNorm.of_int _))



theorem series {m : ℕ} (hm : 0 < m) :
    HasSum (fun j : ℕ => (-1:ℝ)^j * (1/((j:ℝ)+1)^(2*m))) (Real.pi^(2*m)*(r m : ℝ)) := by
  have hh := hasSum_one_div_nat_pow_mul_cos hm.ne' (x := (2:ℝ)⁻¹) (by constructor <;> norm_num)
  change HasSum _ (_ * bernoulliFun (2*m) _) at hh
  rw [bernoulliFun_eval_half] at hh
  have h := (hasSum_nat_add_iff' 1).mpr hh
  have hs := h.neg
  convert! hs using 1
  · funext j
    simp only [Nat.cast_add,Nat.cast_one]
    rw [show 2*π*((j:ℝ)+1)*2⁻¹ = ((j:ℝ)+1)*π by ring, ← Nat.cast_add_one,Real.cos_nat_mul_pi,
      pow_succ (-1:ℝ)]
    push_cast
    ring
  · simp [show 2*m ≠ 0 by omega,r]
    rw [mul_pow, pow_mul (2:ℝ) 2 m]
    norm_num
    field_simp
    ring

theorem eta_bounds {m : ℕ} (hm : 0 < m) :
    1-1/(2:ℝ)^(2*m) ≤ Real.pi^(2*m)*(r m:ℝ) ∧
    Real.pi^(2*m)*(r m:ℝ) ≤ 1-1/(2:ℝ)^(2*m)+1/(3:ℝ)^(2*m) := by
  let f (j : ℕ) : ℝ := 1/((j:ℝ)+1)^(2*m)
  have h := (series hm).tendsto_sum_nat
  have ha : Antitone f := by
    intro i j hij
    change 1/_ ≤ 1/_
    gcongr
  have hl := ha.alternating_series_le_tendsto h 1
  have hu := ha.tendsto_le_alternating_series h 1
  constructor
  · convert! hl using 1
    norm_num [Finset.sum_range_succ,f,sub_eq_add_neg]
  · convert! hu using 1
    norm_num [Finset.sum_range_succ,f,sub_eq_add_neg]

theorem bounds (i j : ℕ) (hi : 0 < i) (hj : 0 < j) :
    let a := r i*r j/r (i+j)
    0 < a ∧ a < 1 ∧ ((4:ℚ)^(min i j))/2 < a.den := by
  let E (m : ℕ) := Real.pi^(2*m)*(r m:ℝ)
  have bd (m : ℕ) (hm : 0 < m) :
      1-1/(4:ℝ)^m ≤ E m ∧ E m ≤ 1-1/(4:ℝ)^m+1/(9:ℝ)^m := by
    convert! eta_bounds hm using 1 <;> norm_num [E,pow_mul]
  have up (m : ℕ) (hm : 0 < m) : E m ≤ 1-1/(2*(4:ℝ)^m) := by
    have h₀ : (4:ℝ)^m * 2 ≤ 9^m := by
      calc
        (4:ℝ)^m * 2 ≤ 4^m * 2^m := by gcongr; exact le_self_pow₀ (by norm_num) hm.ne'
        _ = (8:ℝ)^m := by rw [← mul_pow]; norm_num
        _ ≤ (9:ℝ)^m := by gcongr; norm_num
    have h₁ : 1/(9:ℝ)^m ≤ 1/(2*4^m) := by gcongr; linarith
    have hp : (0:ℝ)<4^m := by positivity
    have he : 1/(4:ℝ)^m = 2*(1/(2*4^m)) := by ring
    linarith [(bd m hm).2]
  have low (m : ℕ) (hm : 0 < m) : 0 < E m := by
    have h4 : 1 < (4:ℝ)^m := one_lt_pow₀ (by norm_num) hm.ne'
    have hh := (one_div_lt_one_div_of_lt zero_lt_one h4)
    linarith [(bd m hm).1]
  have lt1 (m : ℕ) (hm : 0 < m) : E m < 1 := by
    have := up m hm
    have : 0 < 1/(2*(4:ℝ)^m) := by positivity
    linarith
  have eij := low (i+j) (by omega)
  have rel : ((r i*r j/r (i+j):ℚ):ℝ) = E i*E j/E (i+j) := by
    dsimp [E]
    push_cast
    rw [Nat.mul_add,pow_add]
    field_simp [Real.pi_ne_zero]
  have el : 0 < E i*E j/E (i+j) := by positivity [low i hi,low j hj]
  have eu : E i*E j/E (i+j) < 1 := by
    rw [div_lt_one eij]
    have h4 : 2 < (4:ℝ)^j := by
      have := le_self_pow₀ (by norm_num : (1:ℝ) ≤ 4) hj.ne'
      linarith
    have hh : 1/((4:ℝ)^i*4^j) < 1/(2*4^i) := by
      apply one_div_lt_one_div_of_lt (by positivity)
      nlinarith [mul_lt_mul_of_pos_left h4 (show 0<(4:ℝ)^i by positivity)]
    have hb := (bd (i+j) (by omega)).1
    rw [pow_add] at hb
    have hu := up i hi
    have := mul_lt_mul_of_pos_left (lt1 j hj) (low i hi)
    linarith
  have hrmin (q : ℕ) (h : min i j ≤ q) : 1/(4:ℝ)^q ≤ 1/4^(min i j) := by gcongr; norm_num
  let t : ℝ := 1/(4:ℝ)^(min i j)
  have ht : 0 < t := by dsimp [t]; positivity
  have ht₁ : t < 1 := by
    dsimp [t]
    rw [div_lt_one (by positivity)]
    exact one_lt_pow₀ (by norm_num) (by omega)
  have hi' : 1-t ≤ E i := by linarith [(bd i hi).1,hrmin i (min_le_left ..)]
  have hj' : 1-t ≤ E j := by linarith [(bd j hj).1,hrmin j (min_le_right ..)]
  have hlow : 1-2*t < E i*E j/E (i+j) := by
    have h₁ := mul_le_mul hi' hj' (by linarith) (low i hi).le
    have h₂ : E i*E j ≤ E i*E j/E (i+j) := by
      rw [le_div_iff₀ eij]
      exact mul_le_of_le_one_right (mul_pos (low i hi) (low j hj)).le (lt1 _ (by omega)).le
    nlinarith [sq_pos_of_pos ht]
  let a := r i*r j/r (i+j)
  change 0<a ∧ a<1 ∧ _
  have ea : (a:ℝ) = _ := rel
  rw [← ea] at eu el hlow
  have ha : a<1 := by exact_mod_cast eu
  have hdpos : (0:ℝ)<a.den := by exact_mod_cast a.den_pos
  have hnum : (a.num:ℝ) = (a:ℝ)*a.den := by exact_mod_cast (Rat.mul_den_eq_num a).symm
  have hnumlt : a.num < (a.den:ℤ) := by
    exact_mod_cast (show (a.num:ℝ) < a.den by nlinarith [mul_lt_mul_of_pos_right eu hdpos])
  have hgap : (a.num:ℝ)+1 ≤ a.den := by exact_mod_cast (show a.num+1 ≤ (a.den:ℤ) by omega)
  refine ⟨by exact_mod_cast el,ha,?_⟩
  have hmul := mul_lt_mul_of_pos_right hlow hdpos
  dsimp [t] at hmul
  have hlast : (4:ℝ)^(min i j)/2 < a.den := by
    field_simp at hmul
    nlinarith [mul_le_mul_of_nonneg_right hgap (show 0 ≤ (4:ℝ)^(min i j) by positivity)]
  change (4:ℚ)^(min i j)/2 < a.den
  rw [div_lt_iff₀ (by norm_num)] at hlast ⊢
  exact_mod_cast hlast

theorem small_square {p : ℕ} [Fact p.Prime] (hp : p=2 ∨ p=3)
    {n k : ℕ} (hk : 0 < k) (hkn : k < n) : ¬ p^2 ∣ T n k := by
  let a := r (n-k)*r k/r n
  intro hd
  change p^2 ∣ a.den at hd
  have hp0 : 1 < (p:ℚ) := by exact_mod_cast (Fact.out (p := p.Prime)).one_lt
  have hnum := num_unit ((dvd_pow_self p (by decide : 2 ≠ 0)).trans hd)
  have hval := quotient_norm hp hk hkn
  change padicNorm p a = _ at hval
  have hup : padicNorm p a ≤ p := by
    rw [hval]
    exact mul_le_of_le_one_right (by positivity) (padicNorm.of_nat _)
  have he : padicNorm p a = padicNorm p a.num / padicNorm p a.den := by
    rw [← padicNorm.div,Rat.num_div_den]
  rw [he,hnum,div_le_iff₀ (lt_of_le_of_ne (padicNorm.nonneg _)
    (padicNorm.nonzero (by exact_mod_cast a.den_ne_zero)).symm)] at hup
  have hh := (padicNorm.dvd_iff_norm_le (p := p) (n:=2) (z:=a.den)).mp (by exact_mod_cast hd)
  have hh' : padicNorm p a.den ≤ 1/(p:ℚ)^2 := by simpa [one_div] using hh
  rw [le_div_iff₀ (by positivity)] at hh'
  nlinarith [mul_le_mul_of_nonneg_right hup (show 0 ≤ (p:ℚ) by positivity)]

theorem large_middle {n : ℕ} (hn : 2 ≤ n) : 5 ≤ A240978 n := by
  by_cases hn' : n < 4
  · interval_cases n <;> decide +kernel
  have hm : 0 < n/2 := by omega
  have him : 0 < (n+1)/2 := by omega
  have hh := (bounds ((n+1)/2) (n/2) him hm).2.2
  rw [show (n+1)/2+n/2 = n by omega, min_eq_right (by omega)] at hh
  change (4:ℚ)^(n/2)/2 < A246053 n at hh
  have hpow : (4:ℚ)^2 ≤ 4^(n/2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h6 : 6 < A246053 n := by
    exact_mod_cast (show (6:ℚ) < A246053 n by linarith)
  by_contra! hsmall
  have hdiv : A246053 n ∣ 6 := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd ..).mpr
    intro p k hp hd
    by_cases hk : k=0
    · simp [hk]
    have hpd := (dvd_pow_self p hk).trans hd
    have mem := Nat.mem_primeFactors.mpr ⟨hp,hpd,show A246053 n ≠ 0 by omega⟩
    have hle : p ≤ A240978 n := Finset.le_sup (f := id) mem
    have h23 : p=2 ∨ p=3 := by
      have := hp.two_le
      have : p ≠ 4 := by rintro rfl; norm_num at hp
      omega
    have : Fact p.Prime := ⟨hp⟩
    have hns := small_square (p:=p) h23 hm (show n/2<n by omega)
    have hmid : T n (n/2) = A246053 n := by simp [T,A246053,show n-n/2=(n+1)/2 by omega]
    rw [hmid] at hns
    have hk1 : k=1 := by
      by_contra hh
      exact hns ((pow_dvd_pow p (by omega : 2 ≤ k)).trans hd)
    rcases h23 with rfl|rfl <;> subst k <;> decide
  have := Nat.le_of_dvd (by decide : 0 < 6) hdiv
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a246052.main := by
  intro hlow hlarge n k hn hk hkn
  let p := A240978 n
  have h5 : 5 ≤ p := large_middle hn
  by_cases hlo : p ≤ 2*n
  · exact hlow n k hn hk (by omega) h5 hlo
  have hnemp : (A246053 n).primeFactors.Nonempty := by
    by_contra! hh
    change 5 ≤ (A246053 n).primeFactors.sup id at h5
    rw [hh] at h5
    simp at h5
  have hmem : p ∈ (A246053 n).primeFactors := by
    simpa [p,A240978] using (Finset.sup_mem_of_nonempty (f := id) hnemp)
  have hpP := (Nat.mem_primeFactors.mp hmem).1
  have : Fact p.Prime := ⟨hpP⟩
  let f (i : ℕ) := bernoulli (2*i) * ((4:ℚ)^i-2)
  have he (m : ℕ) (hm : m ≤ n) : padicNorm p (r m) = padicNorm p (f m) := by
    have fac := (padicNorm.nat_eq_one_iff (p:=p) (2*m).factorial).mpr
      (fun hh => by have := hpP.dvd_factorial.mp hh; omega)
    have h2 := (padicNorm.nat_eq_one_iff (p:=p) 2).mpr
      (fun hh => by have := Nat.le_of_dvd (by decide : 0<2) hh; omega)
    have hsign (i : ℕ) : padicNorm p ((-1:ℚ)^i) = 1 := by
      induction i with
      | zero => simp
      | succ i ih => rw [pow_succ,padicNorm.mul,ih,padicNorm.neg,padicNorm.one,one_mul]
    unfold r f
    simp only [padicNorm.div,padicNorm.mul,hsign,fac,one_mul,mul_one]
    change padicNorm p 2 = 1 at h2
    rw [h2,div_one]
  have hcomp := hlarge n k hn hk (by omega) (by omega)
  change padicNorm p (f n) < padicNorm p (f (n-k))*padicNorm p (f k) at hcomp
  have hrn : r n ≠ 0 := by
    intro hr
    have h' := (eta_bounds (by omega : 0<n)).1
    rw [hr] at h'
    simp at h'
    have hpow : (1:ℝ) < 2^(2*n) := one_lt_pow₀ (by norm_num) (by omega)
    have hh := one_div_lt_one_div_of_lt zero_lt_one hpow
    exact h'.not_gt (by simpa [one_div] using hh)
  change p ∣ (r (n-k)*r k/r n).den
  rw [dvd_den_iff,padicNorm.div,padicNorm.mul,lt_div_iff₀
    (lt_of_le_of_ne (padicNorm.nonneg _) (padicNorm.nonzero hrn).symm),one_mul,
    he _ (by omega),he _ (by omega),he _ (by omega)]
  exact hcomp

end OMA.R_oeis_a246052_R1
