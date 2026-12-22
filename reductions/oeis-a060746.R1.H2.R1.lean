import OMAReductions.R_oeis_a060746_R1

/-!
# A060746: a denominator-square test and the fourth-power obstruction

Write X = H_n/n!. The two proposed forms ask for the numerator of X to
survive multiplication by n and by n², respectively. For the second form
the reciprocals add to (n-1)!, so their denominators agree. This makes
the conjunction exactly equivalent to n² dividing the denominator of X.
The OEIS entry gives the related harmonic quotient observation (N. Skirrow,
2026); the argument here uses no assumption that n divides the denominator
of H_n.

At n = p*k, Legendre's formula and (k/p) | (k-1)! when p divides k give
enough factorial multiplicity for valuations at most three, except at
small quotients handled below. Separating the multiples of p in p*H_n
also rules out any parent index k of nonpositive valuation. The two
remaining bounds distinguish whether p occurs once or repeatedly in n.
They are necessary as well as sufficient. In particular the uniform
fourth-power exclusion in OEIS A268112 implies both identities.

References: https://oeis.org/A060746 and https://oeis.org/A268112.
-/
namespace OMA.R_oeis_a060746_R1_H2_R1

theorem scale_num (x : ℚ) (k : ℕ) (hk : k ∣ x.den) :
    (x * (k : ℚ)).num = x.num := by
  have he := Rat.num_mul_num_eq_num_mul_gcd x (k : ℚ)
  simp only [Rat.num_natCast, Rat.den_natCast, mul_one, Int.natAbs_mul,
    Int.natAbs_natCast, Nat.gcd_mul_of_coprime_of_dvd x.reduced hk] at he
  apply mul_right_cancel₀ (by exact_mod_cast (show k ≠ 0 by
    rintro rfl; simp at hk) : (k:ℤ) ≠ 0)
  exact he.symm

theorem desc_num {u v : ℚ} {d : ℕ} (hu : 0 < u) (hv : 0 < v)
    (h : u⁻¹ = d - v⁻¹) : u.num = v.num := by
  have hd : u⁻¹.den = v⁻¹.den := by rw [h, Rat.natCast_sub_den]
  rw [Rat.den_inv_of_ne_zero hu.ne', Rat.den_inv_of_ne_zero hv.ne'] at hd
  have h := congrArg (fun x : ℕ => (x : ℤ)) hd
  simpa only [Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hu.le),
    Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hv.le)] using h

theorem transforms {n : ℕ} (hn : 1 ≤ n) :
    (harmonic n / ((n-1).factorial : ℚ)).num =
      ((harmonic n / (n.factorial:ℚ))*(n:ℚ)).num ∧
    (2 ≤ n → (harmonic n / (((n-1).factorial:ℚ)*harmonic (n-1))).num =
      ((harmonic n / (n.factorial:ℚ))*((n^2:ℕ):ℚ)).num) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  simp only [Nat.add_one_sub_one]
  let x := harmonic (k+1) / ((k+1).factorial : ℚ)
  have hkq : (0:ℚ) < (k:ℚ)+1 := by positivity
  have hfac : (0:ℚ) < (k.factorial:ℚ) := by positivity
  have h1 : harmonic (k+1) / (k.factorial : ℚ) = x*(k+1:ℕ) := by
    dsimp [x]; rw [Nat.factorial_succ]; push_cast; field_simp
  refine ⟨congrArg Rat.num h1, ?_⟩
  intro hk
  have hh := harmonic_pos (by omega : k ≠ 0)
  have hx : 0 < x := div_pos (harmonic_pos (by omega)) (by positivity)
  have hz : 0 < x * (((k+1)^2 : ℕ):ℚ) := mul_pos hx (by positivity)
  have hy : 0 < harmonic (k+1) / ((k.factorial:ℚ)*harmonic k) :=
    div_pos (harmonic_pos (by omega)) (mul_pos hfac hh)
  exact (desc_num hz hy (d := k.factorial) (by
    dsimp [x]
    rw [Nat.factorial_succ, harmonic_succ]
    push_cast
    field_simp
    ring)).symm

theorem scale_num_iff (x : ℚ) (hx : 0 < x) (k : ℕ) :
    (x*(k:ℚ)).num = x.num ↔ k ∣ x.den := by
  refine ⟨?_, scale_num x k⟩
  intro hs
  have he := Rat.num_mul_num_eq_num_mul_gcd x (k:ℚ)
  simp only [Rat.num_natCast, Rat.den_natCast, mul_one, Int.natAbs_mul,
    Int.natAbs_natCast, hs] at he
  have hh := mul_left_cancel₀ (Rat.num_pos.mpr hx).ne' he
  have hG : k = (x.num.natAbs*k).gcd x.den := by exact_mod_cast hh
  exact hG ▸ Nat.gcd_dvd_right _ _

theorem pointwise_iff {n : ℕ} (hn : 1 ≤ n) :
    ((harmonic n / (n.factorial:ℚ)).num = (harmonic n / ((n-1).factorial:ℚ)).num ∧
      (2 ≤ n → (harmonic n / (n.factorial:ℚ)).num =
        (harmonic n / (((n-1).factorial:ℚ)*harmonic (n-1))).num)) ↔
      n^2 ∣ (harmonic n / (n.factorial:ℚ)).den := by
  let x := harmonic n / (n.factorial:ℚ)
  have hx : 0 < x := div_pos (harmonic_pos (by omega)) (by positivity)
  obtain ⟨hL,hD⟩ := transforms hn
  constructor
  · intro h
    by_cases hn2 : 2 ≤ n
    · exact (scale_num_iff x hx (n^2)).mp ((h.2 hn2).trans (hD hn2)).symm
    · obtain rfl : n = 1 := by omega
      simp
  · intro h
    refine ⟨(scale_num x n ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans h)).symm.trans hL.symm, ?_⟩
    intro hn2
    exact (scale_num x _ h).symm.trans (hD hn2).symm

theorem den_of_local {x : ℚ} {n : ℕ} (hn : n ≠ 0)
    (hl : ∀ p : ℕ, p.Prime → p ∣ n → padicValRat p x ≤ -(2*(padicValNat p n : ℤ))) :
    n^2 ∣ x.den := by
  apply (Nat.factorization_prime_le_iff_dvd (pow_ne_zero 2 hn) x.den_ne_zero).mp
  intro p hp
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  by_cases h : p ∣ n
  · have H := hl p hp h
    rw [padicValRat_def] at H
    simp only [padicValInt] at H
    simp only [Nat.factorization_def _ hp]
    omega
  · simp [Nat.factorization_eq_zero_of_not_dvd h]

theorem factorial_room {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    2*padicValNat p k ≤ padicValNat p k.factorial + 1 := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases h : p ∣ k
  · obtain ⟨u,rfl⟩ := h
    have hu : 0 < u := Nat.pos_of_mul_pos_left hk
    have hul : u < p*u := lt_mul_of_one_lt_left hu hp.one_lt
    have hdu := Nat.dvd_factorial hu (show u ≤ p*u-1 by omega)
    have hv := (Nat.factorization_prime_le_iff_dvd hu.ne' (Nat.factorial_ne_zero _)).mpr hdu p hp
    have he : p*u = (p*u-1)+1 := by omega
    conv_rhs => rw [he, Nat.factorial_succ]
    rw [← he, padicValNat.mul hk.ne' (Nat.factorial_ne_zero _),
      padicValNat.mul hp.ne_zero hu.ne', padicValNat_self]
    simp only [Nat.factorization_def _ hp] at hv
    omega
  · simp [padicValNat.eq_zero_of_not_dvd h]


/-- Separate the terms of p H_n whose indices are divisible by p. -/
theorem harmonic_split (p n : ℕ) (hp : p.Prime) :
    ∃ E : ℚ, (p:ℚ)*harmonic n = harmonic (n/p)+E ∧
      (E=0 ∨ 0 < padicValRat p E) := by
  let : Fact p.Prime := ⟨hp⟩
  induction n with
  | zero => exact ⟨0,by simp,Or.inl rfl⟩
  | succ n ih =>
    obtain ⟨E,hE,hv⟩ := ih
    have hpq : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    by_cases hd : p ∣ n+1
    · refine ⟨E,?_,hv⟩
      rw [Nat.succ_div_of_dvd hd,harmonic_succ n,harmonic_succ (n/p),mul_add,hE]
      have he : p*(n/p+1)=n+1 := by
        rw [← Nat.succ_div_of_dvd hd, Nat.mul_div_cancel' hd]
      have heq : (p:ℚ)*((n/p:ℕ)+1)=(n:ℚ)+1 := by exact_mod_cast he
      push_cast
      field_simp
      linear_combination heq
    · let t : ℚ := p/(n+1:ℕ)
      have ht : 0 < padicValRat p t := by
        dsimp [t]
        rw [padicValRat.div hpq (by positivity),padicValRat.self hp.one_lt,padicValRat.of_nat,
          padicValNat.eq_zero_of_not_dvd hd]
        decide
      refine ⟨E+t, ?_, ?_⟩
      · rw [Nat.succ_div_of_not_dvd hd,harmonic_succ,mul_add,hE]
        dsimp [t]; ring
      · by_cases h : E+t=0
        · exact Or.inl h
        · right
          rcases hv with rfl | hEpos
          · simpa using ht
          · exact (lt_min hEpos ht).trans_le (padicValRat.min_le_padicValRat_add h)

theorem lower_index_unit {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0)
    (h : padicValRat p (harmonic k) ≤ 0) :
    padicValRat p (harmonic (p*k)) = padicValRat p (harmonic k)-1 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨E,he,hE⟩ := harmonic_split p (p*k) hp
  rw [Nat.mul_div_cancel_left k hp.pos] at he
  have nz : (p:ℚ)*harmonic (p*k) ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hp.ne_zero)
    (harmonic_pos (mul_ne_zero hp.ne_zero hk)).ne'
  have eq : padicValRat p ((p:ℚ)*harmonic (p*k)) = padicValRat p (harmonic k) := by
    rw [he]
    rcases hE with rfl | hE
    · simp
    · exact padicValRat.add_eq_of_lt (he ▸ nz) (harmonic_pos hk).ne'
        (fun H => by simp [H] at hE) (h.trans_lt hE)
  rw [padicValRat.mul (by exact_mod_cast hp.ne_zero) (harmonic_pos (mul_ne_zero hp.ne_zero hk)).ne',
    padicValRat.self hp.one_lt] at eq
  omega


theorem four_initial {k p : ℕ} (hk : 0 < k) (h4 : k ≤ 4) (hp : p.Prime) (hbig : 11 < p) :
    padicValRat p (harmonic k) ≤ 0 := by
  have hh : (harmonic k).num.natAbs ∣ 825 := by
    interval_cases k <;> decide +kernel
  have hnot : ¬p ∣ (harmonic k).num.natAbs := by
    intro h
    have hm := Nat.mem_primeFactors.mpr ⟨hp,h.trans hh,by decide⟩
    rw [show (825:ℕ).primeFactors = {3,5,11} by decide +kernel] at hm
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm
    omega
  simp [padicValRat_def, padicValInt, padicValNat.eq_zero_of_not_dvd hnot]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 800000 in
theorem initial_denominators : ∀ i : Fin 45, 1 ≤ i.val →
    i.val^2 ∣ (harmonic i.val / (i.val.factorial:ℚ)).den := by decide +kernel


/-- The index contains just one factor of p. -/
def H1 : Prop := ∀ p k : ℕ, p.Prime → 5 ≤ k → ¬p ∣ k →
    0 < padicValRat p (harmonic k) → 4 ≤ padicValRat p (harmonic (p*k)) →
    padicValRat p (harmonic (p*k)) ≤ (k:ℤ) + padicValNat p k.factorial - 2

/-- The index is divisible by at least two factors of p. -/
def H2 : Prop := ∀ p k : ℕ, p.Prime → 6 ≤ k → p ∣ k →
    0 < padicValRat p (harmonic k) → 4 ≤ padicValRat p (harmonic (p*k)) →
    padicValRat p (harmonic (p*k)) ≤
      (k:ℤ) + padicValNat p k.factorial - 2*(1+(padicValNat p k:ℤ))

theorem denominator_square (h1 : H1) (h2 : H2) {n : ℕ} (hn : 1 ≤ n) :
    n^2 ∣ (harmonic n / (n.factorial:ℚ)).den := by
  by_cases hsmall : n ≤ 44
  · exact initial_denominators ⟨n,by omega⟩ hn
  apply den_of_local (by omega)
  intro p hp hpn
  obtain ⟨k,rfl⟩ := hpn
  let : Fact p.Prime := ⟨hp⟩
  have hk : 0 < k := Nat.pos_of_mul_pos_left hn
  have hN : p*k ≠ 0 := mul_ne_zero hp.ne_zero hk.ne'
  have hnq : ((p*k).factorial:ℚ) ≠ 0 := by positivity
  rw [padicValRat.div (harmonic_pos hN).ne' hnq, padicValRat.of_nat,
    padicValNat_factorial_mul, padicValNat.mul hp.ne_zero hk.ne', padicValNat_self]
  simp only [Nat.cast_add, Nat.cast_one]
  by_cases hf : k ≤ 4
  · have hb : 11 < p := by
      by_contra! hs
      exact hsmall (Nat.mul_le_mul hs hf)
    have hzero := padicValNat.eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt hk (by omega : k < p))
    have he := lower_index_unit hp hk.ne' (four_initial hk hf hp hb)
    have hv := four_initial hk hf hp hb
    omega
  have h5 : 5 ≤ k := by omega
  have hprev : 4 ≤ padicValRat p (harmonic (p*k)) → 0 < padicValRat p (harmonic k) := by
    intro hv
    by_contra! h0
    have he := lower_index_unit hp hk.ne' h0
    omega
  by_cases hpk : p ∣ k
  · have h6 : 6 ≤ k := by
      by_contra! hh
      obtain rfl : k=5 := by omega
      have hpl := Nat.le_of_dvd (by decide : 0<5) hpk
      omega
    by_cases hv : 4 ≤ padicValRat p (harmonic (p*k))
    · have h := h2 p k hp h6 hpk (hprev hv) hv
      omega
    · have h := factorial_room hp hk
      omega
  · have h0 := padicValNat.eq_zero_of_not_dvd hpk
    by_cases hv : 4 ≤ padicValRat p (harmonic (p*k))
    · have h := h1 p k hp h5 hpk (hprev hv) hv
      omega
    · omega

/-- A uniform upper bound of three, the harmonic valuation conjecture,
suffices for both numerator identities. -/
theorem of_uniform_three
    (h : ∀ p n : ℕ, p.Prime → 0 < n → padicValRat p (harmonic n) ≤ 3) :
    H1 ∧ H2 := by
  constructor
  · intro p k hp hk _ _ hv
    have := h p (p*k) hp (Nat.mul_pos hp.pos (by omega))
    omega
  · intro p k hp hk _ _ hv
    have := h p (p*k) hp (Nat.mul_pos hp.pos (by omega))
    omega


/-- At primes dividing the index the local inequality is also necessary. -/
theorem necessary_local {p n : ℕ} (hp : p.Prime) (hn : 0 < n) (hd : p ∣ n)
    (h : n^2 ∣ (harmonic n / (n.factorial:ℚ)).den) :
    padicValRat p (harmonic n) ≤
      (padicValNat p n.factorial : ℤ) - 2*(padicValNat p n:ℤ) := by
  let : Fact p.Prime := ⟨hp⟩
  let x := harmonic n / (n.factorial:ℚ)
  have hh : n^2 ∣ x.den := h
  have hpden := (hd.trans (dvd_pow_self n (by decide : 2 ≠ 0))).trans hh
  have hnum : ¬p ∣ x.num.natAbs := fun H =>
    hp.not_dvd_one (x.reduced.gcd_eq_one ▸ Nat.dvd_gcd H hpden)
  have hv := (Nat.factorization_prime_le_iff_dvd (pow_ne_zero 2 hn.ne') x.den_ne_zero).mpr hh p hp
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    Nat.factorization_def _ hp,Nat.factorization_def _ hp] at hv
  have he := padicValRat_def p x
  simp only [padicValInt, padicValNat.eq_zero_of_not_dvd hnum] at he
  change padicValRat p (harmonic n / (n.factorial:ℚ)) = _ at he
  rw [padicValRat.div (harmonic_pos hn.ne').ne' (by positivity), padicValRat.of_nat] at he
  omega

theorem residual_necessary
    (h : ∀ n : ℕ, 1 ≤ n → n^2 ∣ (harmonic n / (n.factorial:ℚ)).den) : H1 ∧ H2 := by
  have local_bound (p k : ℕ) (hp : p.Prime) (hk : 0 < k) :
      padicValRat p (harmonic (p*k)) ≤
      (k:ℤ) + padicValNat p k.factorial - 2*(1+(padicValNat p k:ℤ)) := by
    let : Fact p.Prime := ⟨hp⟩
    have hpos := Nat.mul_pos hp.pos hk
    have hv := necessary_local hp hpos (dvd_mul_right p k) (h _ hpos)
    rw [padicValNat_factorial_mul, padicValNat.mul hp.ne_zero hk.ne', padicValNat_self] at hv
    omega
  constructor
  · intro p k hp hk hpk _ _
    have hv := local_bound p k hp (by omega)
    rw [padicValNat.eq_zero_of_not_dvd hpk] at hv
    omega
  · intro p k hp hk _ _ _
    exact local_bound p k hp (by omega)

/-- The fourth-power divisibility formulation used in OEIS A268112 implies
the uniform valuation bound. -/
theorem uniform_of_no_fourth
    (h : ∀ n p : ℕ, 0 < n → p.Prime → ¬(p:ℤ)^4 ∣ (harmonic n).num) :
    ∀ p n : ℕ, p.Prime → 0 < n → padicValRat p (harmonic n) ≤ 3 := by
  intro p n hp hn
  by_contra! hv
  apply h n p hn hp
  rw [padicValRat_def] at hv
  simp only [padicValInt] at hv
  have hpw : p^4 ∣ (harmonic n).num.natAbs :=
    (padicValNat_dvd_iff_le_of_ne_one hp.ne_one
      (Int.natAbs_ne_zero.mpr (Rat.num_pos.mpr (harmonic_pos hn.ne')).ne')).mpr (by omega)
  exact_mod_cast Int.natCast_dvd.mpr hpw


theorem converse (h : OMA.R_oeis_a060746_R1.H2) : H1 ∧ H2 :=
  residual_necessary (fun _ hn => (pointwise_iff hn).mp (h _ hn))

theorem main : H1 → H2 → OMA.R_oeis_a060746_R1.H2 :=
  fun h1 h2 _ hn => (pointwise_iff hn).mpr (denominator_square h1 h2 hn)

end OMA.R_oeis_a060746_R1_H2_R1

