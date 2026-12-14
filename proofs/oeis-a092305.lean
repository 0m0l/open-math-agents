import OMAStatements.S_oeis_a092305

/-!
Benoit Cloitre's A092305. The original disproof (#53413) and its shortening
(#116840) give modulus 21. The Genocchi polynomial calculation below adapts
those arguments and the related disproofs of A090780 (#71489, #141602).
We prove that the proposed period can exceed the least period by an arbitrarily
large factor, and prove the proposed Möbius identity for every index.
https://oeis.org/A092305
-/

namespace GenocchiResidues

open OMA.S_oeis_a092305 Finset PowerSeries
noncomputable def allG (n : ℕ) : ℚ := 2*(1-2^n)*bernoulli n

private theorem allG_even (k : ℕ) : allG (2*k) = genocchi k := by
  norm_num [allG, genocchi, pow_mul]

theorem exp_sub_one_ne : (exp ℚ - 1 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have := congrArg (coeff 1) h
  simp at this

noncomputable def Gs : PowerSeries ℚ :=
  2 * bernoulliPowerSeries ℚ - 2 * rescale (2 : ℚ) (bernoulliPowerSeries ℚ)

theorem Gs_mul : Gs * (exp ℚ + 1) = 2 * X := by
  have h1 := bernoulliPowerSeries_mul_exp_sub_one ℚ
  have h2 := congrArg (rescale (2 : ℚ)) h1
  have he : rescale (2 : ℚ) (exp ℚ) = exp ℚ * exp ℚ := by
    have := exp_mul_exp_eq_exp_add (A := ℚ) 1 1
    rw [rescale_one, RingHom.id_apply] at this
    norm_num at this
    exact this.symm
  rw [map_mul, map_sub, map_one, rescale_X, he] at h2
  have h3 : (C (2 : ℚ) : PowerSeries ℚ) = 2 := map_ofNat C 2
  rw [h3] at h2
  apply mul_right_cancel₀ exp_sub_one_ne
  unfold Gs
  linear_combination (2 * (exp ℚ + 1)) * h1 - 2 * h2

theorem dvd_two_mul (k q : ℕ) (hq : q.Prime) (hd : (q - 1) ∣ 2 * k) :
    (q : ℤ) ∣ 2 * (1 - 4 ^ k) := by
  have dvd := (Int.ModEq.pow_eq_pow hq (x := 2*k+1) (y := 1)
    (by simpa using hd) (by omega) (by decide) 2).dvd
  rw [show (4:ℤ)^k = 2^k * 2^k by rw [← mul_pow]; norm_num]
  simpa [pow_succ, pow_mul, mul_sub, mul_comm] using dvd

theorem genocchi_int (k : ℕ) : ∃ g : ℤ, genocchi k = g := by
  obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen k
  set P := (range (2 * k + 2)).filter (fun p => p.Prime ∧ (p - 1) ∣ 2 * k)
  have hw : ∀ q ∈ P, (2 * (1 - 4 ^ k) : ℚ) / q = (((2 * (1 - 4 ^ k) : ℤ) / q : ℤ) : ℚ) := by
    intro q hq
    simp only [P, mem_filter] at hq
    rw [Int.cast_div (dvd_two_mul k q hq.2.1 hq.2.2)]
    · push_cast; rfl
    · exact_mod_cast hq.2.1.ne_zero
  refine ⟨2 * (1 - 4 ^ k) * z - ∑ q ∈ P, (2 * (1 - 4 ^ k) : ℤ) / q, ?_⟩
  have hb : bernoulli (2 * k) = z - ∑ q ∈ P, (1 : ℚ) / q := by rw [hz]; ring
  unfold genocchi
  rw [hb]
  push_cast
  rw [← sum_congr rfl hw, mul_sub, mul_sum]
  congr 1
  apply sum_congr rfl
  intro q _
  ring

private theorem integral (n : ℕ) : ∃ z : ℤ, allG n = z := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ho
  · rw [← two_mul, allG_even]
    exact genocchi_int k
  · by_cases hn : n = 1
    · subst n
      exact ⟨1, by norm_num [allG, bernoulli_one]⟩
    · refine ⟨0, ?_⟩
      have := ho.pos
      simp [allG, bernoulli_eq_zero_of_odd ho (by omega)]

noncomputable def g (n : ℕ) : ℤ := (integral n).choose

private theorem cast_g (n : ℕ) : (g n : ℚ) = allG n := (integral n).choose_spec.symm

private theorem coefficient (n : ℕ) : coeff n Gs = (g n : ℚ) / n.factorial := by
  rw [cast_g]
  simp only [Gs, ← map_ofNat C 2, map_sub, coeff_C_mul, coeff_rescale,
    bernoulliPowerSeries, coeff_mk, Algebra.algebraMap_self, RingHom.id_apply, allG]
  ring

/-- The integer-valued Genocchi polynomial at x. -/
noncomputable def poly (n x : ℕ) : ℤ :=
  ∑ i ∈ range (n+1), (n.choose i : ℤ)*g i*(x : ℤ)^(n-i)

private theorem translate (n x : ℕ) :
    coeff n (Gs * rescale (x : ℚ) (exp ℚ)) * n.factorial = (poly n x : ℚ) := by
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_mul]
  unfold poly
  push_cast
  apply sum_congr rfl
  intro i hi
  have hi' : i ≤ n := by simpa using hi
  rw [coefficient, coeff_rescale, coeff_exp, Nat.cast_choose ℚ hi']
  simp
  field_simp

private theorem shift (n x : ℕ) :
    poly (n+1) (x+1) + poly (n+1) x = 2*(n+1 : ℤ)*x^n := by
  have he : rescale ((x : ℚ) + 1) (exp ℚ) = rescale (x : ℚ) (exp ℚ) * exp ℚ := by
    simpa only [rescale_one, RingHom.id_apply] using (exp_mul_exp_eq_exp_add (A := ℚ) (x : ℚ) 1).symm
  have hs : Gs * rescale ((x : ℚ)+1) (exp ℚ) + Gs * rescale (x : ℚ) (exp ℚ) =
      (2 : PowerSeries ℚ)* (X * rescale (x : ℚ) (exp ℚ)) := by
    rw [he, show (2 : PowerSeries ℚ)*(X * rescale (x : ℚ) (exp ℚ)) =
      (Gs*(exp ℚ+1))*rescale (x : ℚ) (exp ℚ) by rw [Gs_mul]; ring]
    ring
  have hh := congrArg (fun F => coeff (n+1) F * ((n+1).factorial : ℚ)) hs
  change coeff (n+1) _ * _ = coeff (n+1) _ * _ at hh
  rw [map_add, add_mul, ← Nat.cast_succ, translate, translate,
    ← map_ofNat C 2, coeff_C_mul, coeff_succ_X_mul, coeff_rescale, coeff_exp,
    Nat.factorial_succ] at hh
  push_cast at hh
  have hf : (n.factorial : ℚ) ≠ 0 := by positivity
  field_simp at hh
  exact_mod_cast (show (poly (n+1) (x+1) : ℚ) + poly (n+1) x =
    2*((n : ℚ)+1)*x^n by linear_combination hh)

def alternating (m n : ℕ) : ℤ := ∑ i ∈ range m, (-1)^i*(i : ℤ)^n

private theorem telescope (n m : ℕ) :
    (-1 : ℤ)^m * poly (n+1) m =
      poly (n+1) 0 - 2*(n+1)*alternating m n := by
  induction m with
  | zero => simp [alternating]
  | succ m ih =>
    simp only [alternating, sum_range_succ, pow_succ] at *
    linear_combination ih - (-1 : ℤ)^m * shift n m

private theorem at_multiple (n m : ℕ) : (poly n m : ZMod m) = (g n : ZMod m) := by
  unfold poly
  push_cast
  rw [ZMod.natCast_self, sum_range_succ, sum_eq_zero]
  · simp
  · intro i hi
    simp [zero_pow (by have := mem_range.mp hi; omega : n-i ≠ 0)]

private theorem at_zero (n : ℕ) : poly n 0 = g n := by
  unfold poly
  rw [sum_range_succ, sum_eq_zero]
  · simp
  · intro i hi
    simp [zero_pow (by have := mem_range.mp hi; omega : n-i ≠ 0)]

private theorem residue (p n : ℕ) [Fact p.Prime] (oddp : Odd p) :
    (g (n+1) : ZMod p) = (n+1)*(alternating p n : ZMod p) := by
  have h := telescope n p
  rw [oddp.neg_one_pow, at_zero] at h
  have hc := congrArg (Int.cast : ℤ → ZMod p) h
  push_cast at hc
  rw [at_multiple] at hc
  have nz : (2 : ZMod p) ≠ 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff 2 p).not.mpr
      (fun h => (by decide : ¬ Odd 2) (((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h) ▸ oddp))
  apply mul_left_cancel₀ nz
  linear_combination -hc

/-- Both the coefficient and every power in the alternating sum repeat. -/
private theorem prime_shift {p t : ℕ} (hp : p.Prime) (ho : Odd p)
    (pt : p ∣ t) (ht : p-1 ∣ 2*t) (k : ℕ) (hk : 0 < k) :
    g (2*(k+t)) ≡ g (2*k) [ZMOD (p:ℤ)] := by
  let _ : Fact p.Prime := ⟨hp⟩
  let n := 2*k-1
  have power (i : ℕ) : (i:ZMod p)^(n+2*t) = (i:ZMod p)^n := by
    have h := Int.ModEq.pow_eq_pow hp (x:=n+2*t) (y:=n) (by simpa using ht)
      (by omega) (by dsimp [n]; omega) (i:ℤ)
    simpa using (ZMod.intCast_eq_intCast_iff _ _ p).mpr h
  have sums : (alternating p (n+2*t) : ZMod p) = alternating p n := by simp [alternating,power]
  rw [← ZMod.intCast_eq_intCast_iff, show 2*(k+t)=n+2*t+1 by dsimp [n]; omega,
    show 2*k=n+1 by dsimp [n]; omega, residue _ _ ho, residue _ _ ho, sums]
  simp [(ZMod.natCast_eq_zero_iff t p).mpr pt]


open ArithmeticFunction in
private theorem divisor_product (m : ℕ) (hm : m ≠ 0) :
    ∑ d ∈ m.divisors, (d : ℚ) * moebius d = ∏ p ∈ m.primeFactors, (1-(p : ℚ)) := by
  classical
  rw [← sum_filter_of_ne (p := Squarefree) (fun d _ hn => by
    contrapose! hn; simp [moebius_eq_zero_of_not_squarefree hn]),
    Nat.sum_divisors_filter_squarefree hm, Nat.factors_eq]
  conv_rhs => enter [2,p]; rw [sub_eq_neg_add]
  rw [prod_add]
  apply sum_congr rfl
  intro s hs
  simp only [s.prod_val, id_eq] at *
  change ((∏ p ∈ s, p : ℕ) : ℚ) * (moebius (∏ p ∈ s, p) : ℚ) = _
  rw [isMultiplicative_moebius.map_prod_of_subset_primeFactors m s (mem_powerset.mp hs)]
  push_cast
  simp only [prod_const_one, mul_one, ← prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  simp [moebius_apply_prime (Nat.prime_of_mem_primeFactors (mem_powerset.mp hs hp))]

/-- The divisor-sum half of Cloitre's conjecture holds for every index. -/
theorem divisor_formula (n : ℕ) :
    (formula n : ℚ) = (2*n+1)/(-2)^ArithmeticFunction.cardDistinctFactors (2*n+1) *
      ∑ d ∈ (2*n+1).divisors, (d : ℚ)*ArithmeticFunction.moebius d := by
  let m := 2*n+1
  rw [divisor_product _ (by omega)]
  have card : ArithmeticFunction.cardDistinctFactors m = m.primeFactors.card := by
    rw [ArithmeticFunction.cardDistinctFactors_apply, ← List.card_toFinset, Nat.toFinset_factors]
  have prodEq : ∏ p ∈ m.primeFactors, (1-(p:ℚ)) =
      (-2 : ℚ)^m.primeFactors.card * ∏ p ∈ m.primeFactors, (((p-1)/2 : ℕ) : ℚ) := by
    rw [← prod_const, ← prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    have hv := Nat.dvd_of_mem_primeFactors hp
    have pr := Nat.prime_of_mem_primeFactors hp
    have odd := pr.eq_two_or_odd
    obtain ⟨k,hk⟩ : Odd p := Nat.odd_iff.mpr <| odd.resolve_left (by rintro rfl; dsimp [m] at hv; omega)
    rw [show (p-1)/2=k by omega,hk]
    push_cast
    ring
  change ((m * ∏ p ∈ m.primeFactors, (p-1)/2 : ℕ) : ℚ) =
    (2*(n:ℚ)+1)/(-2)^ArithmeticFunction.cardDistinctFactors m * _
  rw [prodEq,card]
  push_cast
  dsimp [m]
  push_cast
  field_simp

/-- Choose q ≡ 1 modulo twice a period modulo p. Then the prime period for q
works at pq as well, whereas the conjectured value multiplies both periods. -/
theorem unbounded_factor (B : ℕ) : ∃ n, B < n ∧ B * a n < formula n := by
  obtain ⟨p, hp, hbig, hmod⟩ := Nat.exists_prime_gt_modEq_one (B+2) (by decide : 2 ≠ 0)
  let h := p/2
  have pe : p=2*h+1 := by change p%2=1%2 at hmod; dsimp [h]; omega
  have hpos : 0 < h := by omega
  let t := p*h
  have tpos : 0 < t := Nat.mul_pos hp.pos hpos
  obtain ⟨q, hq, hqp, hcong⟩ := Nat.exists_prime_gt_modEq_one p
    (show 2*t ≠ 0 by positivity)
  obtain ⟨c, hc⟩ : 2*t ∣ q-1 := (Nat.modEq_iff_dvd' (by omega : 1 ≤ q)).mp hcong.symm
  have qe : q = 2*(t*c)+1 := by rw [← mul_assoc]; omega
  let n := (p*q)/2
  have modulus : 2*n+1=p*q := by
    dsimp [n]
    have odd : Odd (p*q) := (show Odd p from ⟨h,pe⟩).mul ⟨t*c,qe⟩
    obtain ⟨k,hk⟩ := odd
    omega
  let T := q*(t*c)
  have hT : 0 < T := by dsimp [T]; exact Nat.mul_pos hq.pos (by omega)
  have cop : p.Coprime q := (Nat.coprime_primes hp hq).mpr (by omega)
  have bound : a n ≤ T := by
    apply Nat.sInf_le
    refine ⟨hT,1,fun k hk => ?_⟩
    have P := prime_shift (t:=T) hp ⟨h,pe⟩ (by dsimp [T,t]; exact ⟨q*h*c,by ring⟩)
      (by rw [show p-1=2*h by omega]; exact ⟨q*p*c,by dsimp [T,t]; ring⟩) k hk
    have Q := prime_shift (t:=T) hq ⟨t*c,qe⟩ (dvd_mul_right ..)
      (by rw [show q-1=2*(t*c) by omega]; exact ⟨q,by dsimp [T]; ring⟩) k hk
    obtain ⟨z,hz⟩ := ((Int.modEq_and_modEq_iff_modEq_mul (m:=(p:ℤ)) (n:=(q:ℤ)) cop).mp ⟨P,Q⟩).dvd
    have cast := congrArg (Int.cast : ℤ → ℚ) hz
    push_cast at cast
    rw [cast_g,cast_g,allG_even,allG_even] at cast
    rw [modulus]
    exact AddCommGroup.modEq_iff_zsmul'.mpr ⟨z,by push_cast; simpa [zsmul_eq_mul,mul_comm] using cast⟩
  have value : formula n = t*T := by
    rw [formula, modulus, Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors,
      hq.primeFactors]
    simp [show p ≠ q by omega, show (p-1)/2=h by omega,
      show (q-1)/2=t*c by omega, T, t]
    ring
  have bt : B < t := lt_of_lt_of_le (by omega : B<p) (Nat.le_mul_of_pos_right p hpos)
  have bn : B < n := by nlinarith [show 3 ≤ p by omega, show p < q from hqp]
  exact ⟨n,bn,value ▸ (Nat.mul_le_mul_left B bound).trans_lt (Nat.mul_lt_mul_of_pos_right bt hT)⟩

end GenocchiResidues

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a092305.main) := by
  intro h
  obtain ⟨n, _, hn⟩ := GenocchiResidues.unbounded_factor 1
  simp [(h n).1] at hn
