import OMAReductions.R_Superperfect_twoFivePerfect_R1_H2_R1_H1_R1

/-! Divisor sums that are powers of two arise from squarefree products of Mersenne primes. -/

namespace OMA.TwoFivePerfectPowerTwo

open ArithmeticFunction ArithmeticFunction.sigma

private lemma sum_pairs (q m : ℕ) :
    (∑ i ∈ Finset.range (2*m), q^i) = (1+q) * ∑ i ∈ Finset.range m, (q^2)^i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1) = 2*m+1+1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, pow_succ, pow_mul]
    ring

private lemma one_add_dvd_sum_pairs (q m : ℕ) :
    1+q ∣ ∑ i ∈ Finset.range (2*m), q^i :=
  ⟨_, sum_pairs q m⟩

private lemma geom_gt_one {q m : ℕ} (hq : 0 < q) (hm : 1 < m) :
    1 < ∑ i ∈ Finset.range m, q^i := by
  have h := Finset.sum_le_sum_of_subset (f := fun i : ℕ => q^i)
    (Finset.range_subset_range.mpr (show 2 ≤ m by omega))
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h
  omega

private lemma pow_two_of_dvd {x k : ℕ} (h : x ∣ 2^k) : ∃ j : ℕ, x = 2^j := by
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h
  exact ⟨j, hj⟩

private lemma two_dvd_of_gt_one_of_dvd_pow {x k : ℕ} (hx : 1 < x) (h : x ∣ 2^k) :
    2 ∣ x := by
  obtain ⟨j, rfl⟩ := pow_two_of_dvd h
  cases j with
  | zero => simp at hx
  | succ j => exact ⟨2^j, by rw [pow_succ, Nat.mul_comm]⟩

private lemma geom_even {q m : ℕ} (hq : (q : ZMod 2) = 1) :
    2 ∣ ∑ i ∈ Finset.range m, q^i ↔ 2 ∣ m := by
  rw [← ZMod.natCast_eq_zero_iff _ 2, ← ZMod.natCast_eq_zero_iff m 2]
  push_cast
  simp [hq]

private lemma sq_add_one_not_dvd_pow {q k : ℕ} (hq : 2 < q) (ho : Odd q) :
    ¬ 1+q^2 ∣ 2^k := by
  intro hd
  obtain ⟨j, hj⟩ := pow_two_of_dvd hd
  obtain ⟨a, ha⟩ := ho
  cases j with
  | zero => have h : 0 < q^2 := pow_pos (by omega) 2; simp at hj; omega
  | succ j =>
    cases j with
    | zero => norm_num at hj; nlinarith
    | succ j =>
      have h4 : 4 ∣ 1+q^2 := ⟨2^j, by rw [hj, pow_succ, pow_succ]; ring⟩
      obtain ⟨s, hs⟩ := h4
      have hx : 1+q^2 = 4*(a^2+a)+2 := by rw [ha]; ring
      omega

private lemma prime_power_eq_prime {q a k : ℕ} (hq : q.Prime) (ha : 0 < a)
    (hd : σ 1 (q^a) ∣ 2^k) : a = 1 := by
  rw [sigma_one_apply_prime_pow hq] at hd
  have hgt := geom_gt_one hq.pos (m := a+1) (by omega)
  have heven := two_dvd_of_gt_one_of_dvd_pow hgt hd
  have hq2 : q ≠ 2 := by
    rintro rfl
    have hzero := (ZMod.natCast_eq_zero_iff _ _).mpr heven
    push_cast at hzero
    rw [show (2 : ZMod 2) = 0 by decide, geom_sum_succ'] at hzero
    simp [ha.ne'] at hzero
  have hodd := hq.odd_of_ne_two hq2
  have hz : (q : ZMod 2) = 1 := by
    obtain ⟨t, ht⟩ := hodd
    rw [ht]
    push_cast
    simp [show (2 : ZMod 2) = 0 by decide]
  obtain ⟨m, hm⟩ := (geom_even hz).mp heven
  rw [hm, sum_pairs] at hd
  have hsecond : (∑ i ∈ Finset.range m, (q^2)^i) ∣ 2^k :=
    (dvd_mul_left _ _).trans hd
  change a+1 = 2*m at hm
  by_contra h
  have hgt2 := geom_gt_one (q := q^2) (pow_pos hq.pos _) (m := m) (by omega)
  have hme := (geom_even (q := q^2) (by push_cast; simp [hz])).mp
    (two_dvd_of_gt_one_of_dvd_pow hgt2 hsecond)
  obtain ⟨w, rfl⟩ := hme
  exact sq_add_one_not_dvd_pow (by have := hq.two_le; omega) hodd
    ((one_add_dvd_sum_pairs (q^2) w).trans hsecond)

private lemma local_exists_exponent {u k q : ℕ} (hu : u ≠ 0)
    (hs : σ 1 u = 2^k) (hq : q ∈ u.primeFactors) :
    u.factorization q = 1 ∧ ∃ r : ℕ, 2 ≤ r ∧ q+1 = 2^r := by
  let a := u.factorization q
  have prime := Nat.prime_of_mem_primeFactors hq
  have ha : 0 < a := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by simpa using hq))
  have hsplit : σ 1 (q^a) * σ 1 (u/q^a) = 2^k := by
    rw [← isMultiplicative_sigma.map_mul_of_coprime ((Nat.coprime_ordCompl prime hu).pow_left a)]
    exact (congrArg (σ 1) (Nat.ordProj_mul_ordCompl_eq_self u q)).trans hs
  have hd : σ 1 (q^a) ∣ 2^k := ⟨_, hsplit.symm⟩
  have hone := prime_power_eq_prime prime ha hd
  refine ⟨hone, ?_⟩
  rw [hone, sigma_one_apply_prime_pow prime] at hd
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at hd
  obtain ⟨r, hr⟩ := pow_two_of_dvd hd
  refine ⟨r, ?_, Nat.add_comm _ _ |>.trans hr⟩
  by_contra! h
  interval_cases r <;> simp at hr <;> have := prime.two_le <;> omega


private lemma one_sub_sum_le_prod (s : Finset ℕ) (x : ℕ → ℚ)
    (hx : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1) :
    1 - ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 - x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have hx1 := hx i (Finset.mem_insert_self i s)
    have hxs := fun j hj => hx j (Finset.mem_insert_of_mem hj)
    have hsum : 0 ≤ ∑ j ∈ s, x j := Finset.sum_nonneg fun j hj => (hxs j hj).1
    have hmul := mul_le_mul_of_nonneg_left (ih hxs) (sub_nonneg.mpr hx1.2)
    nlinarith [mul_nonneg hx1.1 hsum]

private lemma half_power_sum_lt (s : Finset ℕ) (r : ℕ → ℕ)
    (hi : Set.InjOn r (s : Set ℕ)) (hg : ∀ q ∈ s, 2 ≤ r q) :
    (∑ q ∈ s, (1/2 : ℚ)^r q) < 1/2 := by
  classical
  let shift (q : ℕ) := r q - 2
  let f (m : ℕ) := (1/2 : ℚ)^(m+1)
  let M := s.sup r + 1
  have hinj : Set.InjOn shift (s : Set ℕ) := by
    intro a ha b hb e
    apply hi ha hb
    have := hg a ha
    have := hg b hb
    dsimp [shift] at e
    omega
  have hsubset : s.image shift ⊆ Finset.range M := by
    intro m hm
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hm
    have := Finset.le_sup (f := r) hq
    exact Finset.mem_range.mpr (by dsimp [M, shift]; omega)
  have hstep (m : ℕ) : (1/2 : ℚ)^(m+2) = f m - f (m+1) := by
    dsimp [f]
    rw [show (m+1+1) = m+2 by omega, show (m+2) = (m+1)+1 by omega, pow_succ]
    ring
  calc
    _ = ∑ m ∈ s.image shift, (1/2 : ℚ)^(m+2) := by
      rw [Finset.sum_image hinj]
      apply Finset.sum_congr rfl
      intro q hq
      rw [show shift q+2 = r q by have := hg q hq; dsimp [shift]; omega]
    _ ≤ ∑ m ∈ Finset.range M, (1/2 : ℚ)^(m+2) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun m _ _ => by positivity)
    _ = f 0 - f M := by simp only [hstep]; exact Finset.sum_range_sub' f M
    _ < _ := by have hf : 0 < f M := by dsimp [f]; positivity
                norm_num [f] at hf ⊢

/-- A positive integer whose divisor sum is a power of two is deficient. -/
theorem sigma_lt_double_of_pow_two {u k : ℕ} (hu : u ≠ 0) (hs : σ 1 u = 2^k) :
    σ 1 u < 2*u := by
  classical
  let s := u.primeFactors
  have hlocal := fun q (hq : q ∈ s) => local_exists_exponent hu hs hq
  have hex : ∀ q ∈ s, ∃ r : ℕ, 2 ≤ r ∧ q+1 = 2^r := fun q hq => (hlocal q hq).2
  choose! r hr using hex
  have hinj : Set.InjOn r (s : Set ℕ) := by
    intro a ha b hb e
    have h := (hr a ha).2
    rw [e, ← (hr b hb).2] at h
    omega
  have hsum := half_power_sum_lt s r hinj (fun q hq => (hr q hq).1)
  have hprod := one_sub_sum_le_prod s (fun q => (1/2 : ℚ)^r q)
    (fun q _ => ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩)
  have hu_prod : u = ∏ q ∈ s, q := by
    calc
      _ = ∏ q ∈ s, q^u.factorization q := Nat.prod_primeFactors_pow_factorization hu
      _ = _ := Finset.prod_congr rfl fun q hq => by rw [(hlocal q hq).1, pow_one]
  have hσ_prod : σ 1 u = ∏ q ∈ s, (q+1) := by
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hu]
    apply Finset.prod_congr rfl
    intro q hq
    rw [(hlocal q hq).1]
    norm_num [Finset.sum_range_succ, Nat.add_comm]
  have hσ_pos : (0 : ℚ) < (σ 1 u : ℕ) := by exact_mod_cast sigma_pos 1 u hu
  have heq : (∏ q ∈ s, (1 - (1/2 : ℚ)^r q)) = (u : ℚ)/(σ 1 u : ℕ) := by
    calc
      _ = ∏ q ∈ s, (q : ℚ)/(q+1) := by
        apply Finset.prod_congr rfl
        intro q hq
        have hqr : (q : ℚ)+1 = 2^r q := by exact_mod_cast (hr q hq).2
        rw [div_pow, one_pow, ← hqr]
        field_simp; ring
      _ = _ := by
        rw [Finset.prod_div_distrib]
        have hn : (∏ q ∈ s, (q : ℚ)) = u := by rw [← Nat.cast_prod, ← hu_prod]
        have hd : (∏ q ∈ s, ((q : ℚ)+1)) = (σ 1 u : ℕ) := by exact_mod_cast hσ_prod.symm
        rw [hn, hd]
  have hratio : (1/2 : ℚ) < (u : ℚ)/(σ 1 u : ℕ) := by linarith
  have hlt := (lt_div_iff₀ hσ_pos).mp hratio
  have hfinal : ((σ 1 u : ℕ) : ℚ) < 2*(u : ℚ) := by linarith
  exact_mod_cast hfinal

private lemma geom_four_lt_five {p : ℕ} (hp : 5 ≤ p) (e : ℕ) :
    4 * (∑ i ∈ Finset.range (e+1), p^i) < 5*p^e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have h := Nat.mul_le_mul_left (p^e) hp
    nlinarith only [ih, h]

private lemma intermediate_positive_even {p e u : ℕ} (pp : p.Prime) (hu : u ≠ 0)
    (hres : (p : ZMod 5) = 4) (hev : 2 ∣ e+1) :
    let n := (σ 1 (p^e)/5)*σ 1 u
    0 < n ∧ 2 ∣ n ∧ 5*n = σ 1 (p^e)*σ 1 u := by
  dsimp only
  have hd5 : 5 ∣ σ 1 (p^e) := by
    rw [sigma_one_apply_prime_pow pp]
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    have hm : (p : ZMod 5) = -1 := hres.trans (by decide)
    rw [hm, neg_one_geom_sum, if_pos (even_iff_two_dvd.mpr hev)]
  have hpodd := pp.odd_of_ne_two (by
    rintro rfl
    exact (by decide : (2 : ZMod 5) ≠ 4) hres)
  have hz : (p : ZMod 2) = 1 := by
    obtain ⟨t, ht⟩ := hpodd
    rw [ht]
    push_cast
    simp [show (2 : ZMod 2) = 0 by decide]
  have hd2 : 2 ∣ σ 1 (p^e) := by
    rw [sigma_one_apply_prime_pow pp]
    exact (geom_even hz).mpr hev
  let n := (σ 1 (p^e)/5)*σ 1 u
  have heq : 5*n = σ 1 (p^e)*σ 1 u := by
    dsimp [n]
    rw [← Nat.mul_assoc, Nat.mul_div_cancel' hd5]
  have hpos : 0 < 5*n := by
    rw [heq]
    exact Nat.mul_pos (sigma_pos 1 _ (pow_ne_zero _ pp.ne_zero)) (sigma_pos 1 _ hu)
  have hn2 : 2 ∣ 5*n := by rw [heq]; exact dvd_mul_of_dvd_left hd2 _
  exact ⟨by change 0 < n; omega, by change 2 ∣ n; omega, heq⟩

theorem one_prime_intermediate_excluded {p e u : ℕ} (pp : p.Prime) (hu : 0 < u)
    (hres : (p : ZMod 5) = 4) (hev : 2 ∣ e+1) :
    let n := (σ 1 (p^e)/5)*σ 1 u
    n.primeFactors.card ≤ 1 → σ 1 n < p^e*u := by
  dsimp only
  let n := (σ 1 (p^e)/5)*σ 1 u
  change n.primeFactors.card ≤ 1 → σ 1 n < p^e*u
  intro hc
  obtain ⟨hn, hd2, h5⟩ := intermediate_positive_even pp hu.ne' hres hev
  change 0 < n at hn
  change 2 ∣ n at hd2
  change 5*n = σ 1 (p^e)*σ 1 u at h5
  have hmem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd2, hn.ne'⟩
  have hs : n.primeFactors = {2} := by
    exact (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hmem) (by simpa using hc)).symm
  have hpow : n = 2^n.factorization 2 := by
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn.ne', hs, Finset.prod_singleton]
  have hσdvd : σ 1 u ∣ n := dvd_mul_left _ _
  rw [hpow] at hσdvd
  obtain ⟨k, hk⟩ := pow_two_of_dvd hσdvd
  have hσu := sigma_lt_double_of_pow_two hu.ne' hk
  have hnσ : σ 1 n < 2*n := by
    calc
      σ 1 n = σ 1 (2^n.factorization 2) := congrArg (σ 1) hpow
      _ < 2*(2^n.factorization 2) := by
        rw [sigma_one_apply_prime_pow Nat.prime_two]
        generalize n.factorization 2 = a
        induction a with
        | zero => simp
        | succ a ih => rw [Finset.sum_range_succ, pow_succ]; omega
      _ = 2*n := congrArg (2*·) hpow.symm
  have hp : 5 ≤ p := by
    by_contra! h
    interval_cases p
    · exact Nat.not_prime_zero pp
    · exact Nat.not_prime_one pp
    · exact (by decide : (2 : ZMod 5) ≠ 4) hres
    · exact (by decide : (3 : ZMod 5) ≠ 4) hres
    · exact (by decide : ¬ (4 : ℕ).Prime) pp
  have hl : 4*σ 1 (p^e) < 5*p^e := by
    rw [sigma_one_apply_prime_pow pp]
    exact geom_four_lt_five hp e
  have hfirst := Nat.mul_lt_mul_of_pos_left hσu (sigma_pos 1 (p^e) (pow_ne_zero e pp.ne_zero))
  have hsecond := Nat.mul_lt_mul_of_pos_right hl hu
  have hmain : 5*(2*n) < 5*(p^e*u) := by
    nlinarith only [h5, hfirst, hsecond]
  omega

theorem card_le_exponent_of_all_local {p e u n : ℕ} (pp : p.Prime) (hcop : p.Coprime u)
    (hn : n ≠ 0) (hall : ∀ q ∈ n.primeFactors, p ∣ σ 1 (q ^ n.factorization q))
    (heq : σ 1 n = p^e*u) : n.primeFactors.card ≤ e := by
  have hprod : ∏ q ∈ n.primeFactors, σ 1 (q ^ n.factorization q) = σ 1 n := by
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
    exact Finset.prod_congr rfl fun q hq => by
      rw [sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hq)]
      simp
  have hd := Finset.prod_dvd_prod_of_dvd (fun _ => p) (fun q => σ 1 (q ^ n.factorization q)) hall
  rw [Finset.prod_const, hprod, heq] at hd
  exact (Nat.pow_dvd_pow_iff_le_right pp.one_lt).mp
    ((hcop.pow_left _).dvd_of_dvd_mul_right hd)

end OMA.TwoFivePerfectPowerTwo

open ArithmeticFunction ArithmeticFunction.sigma

theorem OMA.solution : OMA.R_Superperfect_twoFivePerfect_R1_H2_R1_H1_R1.H1 := by
  intro p u pp hcop hu hres _ n hall _ heq
  have hev : 2 ∣ (1 : ℕ)+1 := by decide
  obtain ⟨hn, _, _⟩ :=
    TwoFivePerfectPowerTwo.intermediate_positive_even (e := 1) pp hu.ne' hres hev
  have heq' : σ 1 n = p^1*u := by simpa only [pow_one] using heq
  have hcard : n.primeFactors.card ≤ 1 :=
    TwoFivePerfectPowerTwo.card_le_exponent_of_all_local pp hcop (by simpa only [pow_one] using hn.ne')
      hall heq'
  have hlt := TwoFivePerfectPowerTwo.one_prime_intermediate_excluded (e := 1) pp hu hres hev
  exact (hlt (by simpa only [pow_one] using hcard)).ne (by simpa only [pow_one] using heq)

