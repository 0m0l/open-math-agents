import OMAReductions.R_OeisA232616_conjecture_3_R1_H1_R2

/-!
# A primitive Pell equation for the odd-base, odd-exponent case of Sun's conjecture

For a hypothetical solution of xⁿ + n = z², let h = x^⌊n/2⌋ and g = gcd(z,h).
The primitive equation has norm d = n/g². The square g² equals gcd(n,xⁿ), so its
normalization is completely determined by the input. Legendre's theorem identifies
the primitive fraction with a continued-fraction convergent when d² ≤ x. The
Fibonacci growth of convergent denominators gives an explicit index limit. In the
complement x < d² ≤ n², small exponents are discharged by quadratic residues.
-/

-- Credit: @i-qedaudit

namespace OMA.R_OeisA232616_conjecture_3_R1_H1_R2_H2_R2

/-- A shared prime would force its square to divide a squarefree exponent. -/
theorem squarefree_exponent_coprime {x n z : ℕ} (hn : 1 < n)
    (he : x ^ n + n = z ^ 2) (hs : Squarefree n) : x.Coprime n := by
  by_contra hc
  obtain ⟨p, hp, hx, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  have h2 : p ^ 2 ∣ x ^ n := pow_dvd_pow_of_dvd_of_le hx hn
  have hzsq : p ∣ z ^ 2 := he ▸ dvd_add (dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) h2) hpn
  have hz := hp.dvd_of_dvd_pow hzsq
  have hz2 : p ^ 2 ∣ z ^ 2 := pow_dvd_pow_of_dvd hz 2
  rw [← he] at hz2
  exact Nat.squarefree_iff_prime_squarefree.mp hs p hp (by simpa [pow_two] using (Nat.dvd_add_right h2).mp hz2)

theorem power_gap {a : ℕ} (ha : 0 < a) (n : ℕ) : a ^ n + n ≤ (a + 1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep := Nat.mul_le_mul_right (a + 1) ih
    have hpos : 0 < a ^ n := pow_pos ha _
    simp only [pow_succ]
    nlinarith

theorem power_gt_eight_mul {x n : ℕ} (hx : 3 ≤ x) (hn : 4 ≤ n) : 8 * n < x ^ n := by
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_left hx n)
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    omega

theorem square_exponent_factors {x z n s : ℕ} (hx : 1 < x) (hn : 1 < n)
    (ho : ¬ 2 ∣ n) (hs : n = s * s) (he : x ^ n + n = z ^ 2) :
    3 ≤ s ∧ 0 < z-s ∧ z + s = (z-s) + 2 * s ∧ (z-s) * (z + s) = x ^ n := by
  have hs3 : 3 ≤ s := by
    by_contra! h
    interval_cases s <;> norm_num at * <;> omega
  have hxpos : 0 < x ^ n := pow_pos (by omega) _
  have hz : s < z := by nlinarith
  have he' : z-s + s = z := Nat.sub_add_cancel (by omega)
  refine ⟨hs3, by omega, by omega, ?_⟩
  nlinarith [congrArg (fun t : ℕ => t * t) he']

/-- Factoring the difference of two squares rules out two families of square exponents. -/
theorem square_exponent_obstruction {x z n : ℕ} (hx : 1 < x) (hn : 1 < n)
    (ho : ¬ 2 ∣ n) (hxo : Odd x) (he : x ^ n + n = z ^ 2) (hs : IsSquare n) :
    ¬ x.Coprime n ∧ ¬ IsPrimePow x := by
  obtain ⟨s, hs⟩ := hs
  obtain ⟨hs3, hu, hdiff, hprod⟩ := square_exponent_factors hx hn ho hs he
  let u := z-s
  let v := z + s
  change v = u + 2 * s at hdiff
  change u * v = x ^ n at hprod
  change 0 < u at hu
  have huv : u < v := by omega
  have hud : u ∣ x ^ n := hprod ▸ dvd_mul_right u v
  have hvd : v ∣ x ^ n := hprod ▸ dvd_mul_left v u
  constructor
  · intro hcop
    have hc : u.Coprime v := by
      by_contra h
      obtain ⟨p, hp, hpu, hpv⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      have hpx := hp.dvd_of_dvd_pow (dvd_trans hpu hud)
      have hp2s : p ∣ 2 * s := (Nat.dvd_add_right hpu).mp (hdiff ▸ hpv)
      rcases hp.dvd_mul.mp hp2s with hp2 | hps
      · have eq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2
        obtain ⟨a, ha⟩ := hxo
        subst p
        omega
      · have hpn : p ∣ n := hs ▸ dvd_mul_of_dvd_left hps s
        exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hpx, hpn⟩) hcop
    obtain ⟨a, ha⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hc) hprod
    obtain ⟨b, hb⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hc.symm)
      ((mul_comm v u).trans hprod)
    have ha0 : 0 < a := by
      by_contra! h
      have he0 : a = 0 := by omega
      rw [he0, zero_pow (by omega : n ≠ 0)] at ha
      omega
    have hab : a < b := by
      by_contra! h
      have := Nat.pow_le_pow_left h n
      omega
    have hgap := (power_gap ha0 n).trans (Nat.pow_le_pow_left (show a + 1 ≤ b by omega) n)
    rw [← ha, ← hb] at hgap
    nlinarith
  · intro hpp
    obtain ⟨p, e, hp, _, hxp⟩ := (isPrimePow_nat_iff x).mp hpp
    have hxn : x ^ n = p ^ (e * n) := by rw [← hxp, pow_mul]
    obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow hp).mp (hxn ▸ hud)
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp (hxn ▸ hvd)
    have hij : i ≤ j := by
      by_contra! h
      have := Nat.pow_le_pow_right hp.pos (show j ≤ i by omega)
      omega
    have huvd : u ∣ v := by rw [hi, hj]; exact pow_dvd_pow p hij
    have hule := Nat.le_of_dvd (by omega : 0 < 2 * s) ((Nat.dvd_add_right (dvd_refl u)).mp (hdiff ▸ huvd))
    have hvle : v ≤ 4 * s := by omega
    have hsmall := Nat.mul_le_mul hule hvle
    rw [hprod] at hsmall
    have hx3 : 3 ≤ x := by obtain ⟨a, ha⟩ := hxo; omega
    have hn4 : 4 ≤ n := by nlinarith
    have hbig := power_gt_eight_mul hx3 hn4
    nlinarith

/-- Cancel the common factor of z and the half power of x. -/
theorem normalized_pell {x z k n : ℕ} (hx : 0 < x) (hn : 0 < n)
    (hk : n = 2 * k + 1) (he : x ^ n + n = z ^ 2) :
    ∃ g a b d : ℕ, 0 < g ∧ 0 < b ∧ 0 < d ∧ z = g * a ∧ x ^ k = g * b ∧
      n = g ^ 2 * d ∧ a.Coprime b ∧ a ^ 2 = x * b ^ 2 + d := by
  let h := x ^ k
  let g := z.gcd h
  have hh : 0 < h := pow_pos hx k
  have hg : 0 < g := Nat.gcd_pos_of_pos_right z hh
  let a := z / g
  let b := h / g
  have hza : g * a = z := Nat.mul_div_cancel' (Nat.gcd_dvd_left z h)
  have hhb : g * b = h := Nat.mul_div_cancel' (Nat.gcd_dvd_right z h)
  have hb : 0 < b := by
    apply Nat.pos_of_ne_zero
    intro hb0
    rw [hb0, Nat.mul_zero] at hhb
    exact hh.ne' hhb.symm
  have hc : a.Coprime b := Nat.coprime_div_gcd_div_gcd hg
  have hpow : x ^ n = x * h ^ 2 := by rw [hk, pow_succ, mul_comm 2 k, pow_mul]; dsimp [h]; ring
  have hn' : g ^ 2 * (x * b ^ 2) + n = g ^ 2 * a ^ 2 := by
    rw [hpow, ← hza, ← hhb] at he
    nlinarith only [he]
  have hdvd : g ^ 2 ∣ n := (Nat.dvd_add_right (dvd_mul_right (g ^ 2) (x * b ^ 2))).mp (hn' ▸ dvd_mul_right (g ^ 2) (a ^ 2))
  obtain ⟨d, hd⟩ := hdvd
  have hdpos : 0 < d := by
    apply Nat.pos_of_ne_zero
    intro hd0
    rw [hd0, Nat.mul_zero] at hd
    exact hn.ne' hd
  have hnorm : a ^ 2 = x * b ^ 2 + d := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hg 2)
    rw [Nat.mul_add, ← hd, hn']
  exact ⟨g, a, b, d, hg, hb, hdpos, hza.symm, hhb.symm, hd, hc, hnorm⟩

/-- Every prime of the base survives in the normalized denominator. -/
theorem norm_coprime_base {x n k g a b d : ℕ} (hn : 1 < n) (hk : n = 2 * k + 1)
    (hd : 0 < d) (hh : x ^ k = g * b) (hnorm : n = g ^ 2 * d)
    (hab : a.Coprime b) (he : a ^ 2 = x * b ^ 2 + d) : x.Coprime d := by
  by_contra hc
  obtain ⟨p, hp, hpx, hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  have hpa2 : p ∣ a ^ 2 := he ▸ dvd_add (dvd_mul_of_dvd_left hpx _) hpd
  have hpa := hp.dvd_of_dvd_pow hpa2
  have hpb : ¬ p ∣ b :=
    fun h => (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hpa, h⟩) hab
  have hpg : p ^ k ∣ g := ((hp.coprime_iff_not_dvd.mpr hpb).pow_left k).dvd_of_dvd_mul_right
    (hh ▸ pow_dvd_pow_of_dvd hpx k)
  have hg : 0 < g := by
    apply Nat.pos_of_ne_zero
    intro hg0
    rw [hg0] at hnorm
    norm_num at hnorm
    omega
  have hkg : k < g := (Nat.lt_pow_self hp.one_lt).trans_le (Nat.le_of_dvd hg hpg)
  have hgn : g ^ 2 ≤ n := by rw [hnorm]; exact Nat.le_mul_of_pos_right _ hd
  have hk0 : 0 < k := by omega
  have hsq := Nat.pow_le_pow_left (show k + 1 ≤ g by omega) 2
  nlinarith

/-- The primitive scale can be recovered from the base and exponent alone. -/
theorem canonical_square_divisor {x n k g b d : ℕ} (hk : n = 2 * k + 1)
    (hh : x ^ k = g * b) (hnorm : n = g ^ 2 * d) (hcop : x.Coprime d) :
    n.gcd (x ^ n) = g ^ 2 := by
  have hxpow : x ^ n = g ^ 2 * (x * b ^ 2) := by
    rw [hk, pow_succ, mul_comm 2 k, pow_mul, hh]
    ring
  have hdb : d.Coprime b := by
    have hdk : d.Coprime (x ^ k) := hcop.symm.pow_right k
    exact hdk.coprime_dvd_right (hh ▸ dvd_mul_left b g)
  have hdc : d.Coprime (x * b ^ 2) := hcop.symm.mul_right (hdb.pow_right 2)
  calc
    n.gcd (x ^ n) = (g ^ 2 * d).gcd (g ^ 2 * (x * b ^ 2)) := congrArg₂ Nat.gcd hnorm hxpow
    _ = g ^ 2 := by rw [Nat.gcd_mul_left, hdc.gcd_eq_one, mul_one]

/-- The difference of two squares gives Legendre's strict approximation bound, even at equality. -/
theorem small_norm_approximation {A B X D : ℝ} (hB : 0 < B) (hX : 0 ≤ X)
    (hA : 0 ≤ A) (hD : 0 < D) (hbound : D ^ 2 ≤ X)
    (he : A ^ 2 = X * B ^ 2 + D) :
    |Real.sqrt X - A/B| < 1/(2 * B ^ 2) := by
  let r := Real.sqrt X
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = X := Real.sq_sqrt hX
  have hdr : D ≤ r := by nlinarith
  have he' : A ^ 2 = (B * r) ^ 2 + D := by rw [mul_pow, hr2]; nlinarith
  have hBr : 0 ≤ B * r := mul_nonneg hB.le hr
  have hdiff : 0 < A-B * r := by nlinarith [sq_nonneg (A-B * r)]
  have hstrict : 2 * B * (A-B * r) < 1 := by
    by_contra! h
    have hm := mul_le_mul_of_nonneg_right h hr
    nlinarith only [hm, he', hdr, sq_pos_of_pos hdiff]
  have hd : r ≤ A/B := (le_div_iff₀ hB).2 (by linarith)
  change |r-A/B| < _
  rw [abs_of_nonpos (sub_nonpos.mpr hd)]
  apply (lt_div_iff₀ (by positivity : 0 < 2 * B ^ 2)).2
  field_simp [ne_of_gt hB]
  nlinarith only [hstrict]

/-- The reduced numerator and denominator belong to an actual continued-fraction convergent. -/
theorem small_norm_convergent {x a b d : ℕ} (hb : 0 < b) (hd : 0 < d)
    (hc : a.Coprime b) (hbound : d ^ 2 ≤ x) (he : a ^ 2 = x * b ^ 2 + d) :
    ∃ j : ℕ, ((Real.sqrt (x : ℝ)).convergent j).den = b ∧
      ((Real.sqrt (x : ℝ)).convergent j).num.natAbs = a := by
  let q : ℚ := (a : ℚ)/b
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb
  have hc' : (a : ℤ).natAbs.Coprime (b : ℤ).natAbs := by simpa using hc
  have hden : q.den = b := by
    apply Int.ofNat.inj
    simpa [q] using Rat.den_div_eq_of_coprime hb' hc'
  have hnum : q.num.natAbs = a := by
    have hn := Rat.num_div_eq_of_coprime hb' hc'
    have hi : q.num = (a : ℤ) := by simpa [q] using hn
    simpa using congrArg Int.natAbs hi
  obtain ⟨j, hj⟩ := Real.exists_rat_eq_convergent (ξ := Real.sqrt (x : ℝ)) (q := q) (by
    rw [hden]
    simpa [q] using small_norm_approximation (A := (a : ℝ)) (B := (b : ℝ)) (X := (x : ℝ))
      (D := (d : ℝ)) (by exact_mod_cast hb) (by positivity) (by positivity)
      (by exact_mod_cast hd) (by exact_mod_cast hbound) (by exact_mod_cast he))
  exact ⟨j, hj ▸ hden, hj ▸ hnum⟩

/-- Convergents of an irrational real above one have reduced numerator and denominator at least consecutive Fibonacci numbers. -/
theorem convergent_fibonacci_bounds (j : ℕ) {ξ : ℝ} (hξ : 1 < ξ) (hir : Irrational ξ) :
    Nat.fib (j + 1) ≤ (ξ.convergent j).den ∧
    (Nat.fib (j + 2) : ℤ) ≤ (ξ.convergent j).num ∧ 0 < ξ.convergent j := by
  induction j generalizing ξ with
  | zero =>
    have hf : (1 : ℤ) ≤ ⌊ξ⌋ := Int.le_floor.mpr (by simpa using hξ.le)
    simpa using (show (1 : ℕ) ≤ 1 ∧ (1 : ℤ) ≤ ⌊ξ⌋ ∧ (0 : ℤ) < ⌊ξ⌋ from ⟨by decide, hf, by omega⟩)
  | succ j ih =>
    let β := (Int.fract ξ)⁻¹
    have hfrac := Int.fract_pos.mpr (hir.ne_int ⌊ξ⌋)
    have hβ : 1 < β := (one_lt_inv_iff₀).mpr ⟨hfrac, Int.fract_lt_one _⟩
    have hβir : Irrational β := (hir.sub_intCast ⌊ξ⌋).inv
    obtain ⟨hd, hn, hq⟩ := ih hβ hβir
    let q := β.convergent j
    let s := ξ.convergent (j + 1)
    change 0 < q at hq
    change _ ≤ q.den at hd
    change _ ≤ q.num at hn
    have hs : s = (⌊ξ⌋ : ℚ) + q⁻¹ := rfl
    have hf : (1 : ℤ) ≤ ⌊ξ⌋ := Int.le_floor.mpr (by simpa using hξ.le)
    have hspos : 0 < s := by rw [hs]; exact add_pos (by exact_mod_cast (show (0 : ℤ) < ⌊ξ⌋ by omega)) (inv_pos.mpr hq)
    have hden : s.den = q.num.natAbs := by rw [hs, Rat.intCast_add_den, Rat.den_inv_of_ne_zero hq.ne']
    have hdenZ : (s.den : ℤ) = q.num := by rw [hden, Int.natAbs_of_nonneg (Rat.num_pos.mpr hq).le]
    have hdenQ : (s.den : ℚ) = (q.num : ℚ) := by exact_mod_cast hdenZ
    have hnq : (q.num : ℚ) = q * q.den := q.mul_den_eq_num.symm
    have hns : (s.num : ℚ) = s * s.den := s.mul_den_eq_num.symm
    have hnumQ : (s.num : ℚ) = (⌊ξ⌋:ℚ) * s.den + q.den := by
      calc
        (s.num : ℚ) = ((⌊ξ⌋:ℚ) + q⁻¹) * s.den := hns.trans (congrArg (· * (s.den : ℚ)) hs)
        _ = _ := by rw [add_mul, hdenQ, hnq, ← mul_assoc q⁻¹, inv_mul_cancel₀ hq.ne', one_mul]
    have hnumZ : s.num = ⌊ξ⌋ * (s.den : ℤ) + q.den := by exact_mod_cast hnumQ
    have hfirst : Nat.fib (j + 2) ≤ s.den := by exact_mod_cast (hn.trans_eq hdenZ.symm)
    refine ⟨hfirst, ?_, hspos⟩
    change (Nat.fib ((j + 1) + 2) : ℤ) ≤ s.num
    rw [Nat.fib_add_two, Nat.cast_add, hnumZ]
    have hdZ : (Nat.fib (j + 1) : ℤ) ≤ q.den := by exact_mod_cast hd
    nlinarith [mul_nonneg (sub_nonneg.mpr hf) (Int.natCast_nonneg s.den)]

theorem pow_le_odd_fibonacci (k : ℕ) : 2 ^ k ≤ Nat.fib (2 * k + 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, Nat.fib_add_two, pow_succ]
    have := Nat.fib_le_fib_succ (n := 2 * k + 1)
    omega

/-- The denominator bounds the convergent index logarithmically. -/
theorem convergent_index_bound {ξ : ℝ} (hξ : 1 < ξ) (hir : Irrational ξ) (j : ℕ) :
    j < 2 * Nat.log 2 (ξ.convergent j).den + 2 := by
  obtain ⟨hf, _, _⟩ := convergent_fibonacci_bounds j hξ hir
  have hpow := (pow_le_odd_fibonacci (j/2)).trans
    ((Nat.fib_mono (show 2 * (j/2) + 1 ≤ j + 1 by omega)).trans hf)
  have hlog := (Nat.le_log_iff_pow_le (by decide : 1 < 2) (ξ.convergent j).den_nz).mpr hpow
  omega

/-- Every square sets a bit in a mask verified on a complete residue system. -/
theorem residue_mask_sound {p mask : ℕ} (hp : 0 < p)
    (valid : (List.range p).all (fun r => mask.testBit (r ^ 2 % p)) = true) (z : ℕ) :
    mask.testBit (z ^ 2 % p) = true := by
  have h := List.all_eq_true.mp valid (z % p) (List.mem_range.mpr (Nat.mod_lt _ hp))
  rwa [Nat.pow_mod] 

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem finite_square_test (i : Fin 31)
    (j : Fin (((2 * (i : ℕ) + 3) ^ 2 + 3)/4)) :
    let n := 2 * (i : ℕ) + 3
    let x := 4 * (j : ℕ) + 3 + 2 * (((i : ℕ) + 1) % 2)
    let t := x ^ n + n
    t.sqrt ^ 2 ≠ t := by
  let masks : List (ℕ × ℕ) := [(3, 3), (5, 19), (7, 23), (11, 571), (13, 5659),
     (17, 107287), (19, 199411), (23, 340831), (29, 332473075), (31, 303908791),
     (37, 96068509339), (41, 1870503675703), (43, 3678700564051), (47, 4626135339999),
     (53, 5310023542746835), (59, 156326468341437115), (61, 1662926210933060155)]
  have valid : masks.all (fun s => decide (0 < s.1) &&
      (List.range s.1).all (fun u => s.2.testBit (u ^ 2 % s.1))) = true := by decide +kernel
  have table (u : Fin 31) : (List.range (((2 * (u : ℕ) + 3) ^ 2 + 3)/4)).all (fun v =>
      let n := 2 * (u : ℕ) + 3
      let x := 4 * v + 3 + 2 * (((u : ℕ) + 1) % 2)
      !(masks.all (fun s => s.2.testBit ((x ^ n + n) % s.1)))) = true := by
    fin_cases u <;> decide +kernel
  let n := 2 * (i : ℕ) + 3
  let x := 4 * (j : ℕ) + 3 + 2 * (((i : ℕ) + 1) % 2)
  let t := x ^ n + n
  change t.sqrt ^ 2 ≠ t
  intro he
  have reject := List.all_eq_true.mp (table i) (j : ℕ) (List.mem_range.mpr j.isLt)
  change (!(masks.all (fun s => s.2.testBit (t % s.1)))) = true at reject
  have accept : masks.all (fun s => s.2.testBit (t % s.1)) = true := by
    apply List.all_eq_true.mpr
    intro s hs
    have both : 0 < s.1 ∧ (List.range s.1).all (fun r => s.2.testBit (r ^ 2 % s.1)) = true := by
      simpa using List.all_eq_true.mp valid s hs
    calc
      s.2.testBit (t % s.1) = s.2.testBit (t.sqrt ^ 2 % s.1) :=
        congrArg (fun v : ℕ => s.2.testBit (v % s.1)) he.symm
      _ = true := residue_mask_sound both.1 both.2 t.sqrt
  simp [accept] at reject

theorem finite_square_exclusion {x n z : ℕ} (hx : 1 < x) (hn : 1 < n)
    (hno : ¬ 2 ∣ n) (hmod : (x + n) % 4 = 0) (hnl : n ≤ 63) (hxl : x < n ^ 2) :
    x ^ n + n ≠ z ^ 2 := by
  intro h
  let i : Fin 31 := ⟨(n-3)/2, by omega⟩
  have hi : 2 * (i : ℕ) + 3 = n := by dsimp [i]; omega
  let off := 3 + 2 * (((i : ℕ) + 1) % 2)
  have hlow : off ≤ x := by dsimp [off]; omega
  have hxres : (x-off) % 4 = 0 := by dsimp [off]; omega
  let j : Fin (((2 * (i : ℕ) + 3) ^ 2 + 3)/4) := ⟨(x-off)/4, by rw [hi]; dsimp [off]; omega⟩
  have hj : 4 * (j : ℕ) + 3 + 2 * (((i : ℕ) + 1) % 2) = x := by dsimp [j, off] at *; omega
  have ht := finite_square_test i j
  dsimp only at ht
  rw [hj, hi, h, Nat.sqrt_eq'] at ht
  exact ht rfl

/-- In the small-norm range, the prescribed denominator must occur among the first
2 log₂ b + 2 convergents before its numerator can give a solution. -/
def H1 : Prop :=
  ∀ x n : ℕ, 1 < x → 1 < n → Odd x → Odd n → (x + n) % 4 = 0 → ¬ IsSquare x →
    (63 < n ∨ n ^ 2 ≤ x) → (Squarefree n → x.Coprime n) → (IsSquare n → ¬ x.Coprime n ∧ ¬ IsPrimePow x) →
    let c := n.gcd (x ^ n)
    let d := n/c
    let b := x ^ (n/2)/c.sqrt
    c = c.sqrt ^ 2 → c.sqrt ∣ x ^ (n/2) → x.Coprime d → d ^ 2 ≤ x →
    ∀ j ∈ Finset.range (2 * Nat.log 2 b + 2), let q := (Real.sqrt (x : ℝ)).convergent j
             q.den = b → q.num.natAbs ^ 2 ≠ x * b ^ 2 + d

/-- In the complementary range only finitely many bases remain for each exponent.
The candidate square and the sharper cutoff are computed from the base and exponent. -/
def H2 : Prop :=
  ∀ n : ℕ, 63 < n → Odd n → ∀ x ∈ Finset.Ico 2 (n ^ 2),
    Odd x → (x + n) % 4 = 0 → ¬ IsSquare x →
    (Squarefree n → x.Coprime n) → (IsSquare n → ¬ x.Coprime n ∧ ¬ IsPrimePow x) →
    let c := n.gcd (x ^ n)
    let d := n/c
    let b := x ^ (n/2)/c.sqrt
    c = c.sqrt ^ 2 → c.sqrt ∣ x ^ (n/2) → x.Coprime d → x < d ^ 2 →
    let t := x * b ^ 2 + d
    t.sqrt ^ 2 ≠ t

theorem main : H1 → H2 → OMA.R_OeisA232616_conjecture_3_R1_H1_R2.H2 := by
  intro h1 h2 x z n hx _ hn hno hxo hmod hns he
  have hn2 : n % 2 = 1 := by
    omega
  have hno' : Odd n := ⟨n/2, by omega⟩
  have hk : n = 2 * (n/2) + 1 := by omega
  obtain ⟨g, a, b, d, hg, hb, hd, _, hh, hnorm, hab, he'⟩ :=
    normalized_pell (by omega : 0 < x) (by omega : 0 < n) hk he
  have hcop := norm_coprime_base hn hk hd hh hnorm hab he'
  have hcan := canonical_square_divisor hk hh hnorm hcop
  have hden : x ^ (n/2)/g = b := by rw [hh, Nat.mul_div_cancel_left _ hg]
  have hdiv : g ∣ x ^ (n/2) := hh ▸ dvd_mul_right g b
  have hres : n/g ^ 2 = d := by
    calc
      n/g ^ 2 = (g ^ 2 * d)/g ^ 2 := congrArg (fun u : ℕ => u/g ^ 2) hnorm
      _ = d := Nat.mul_div_cancel_left _ (pow_pos hg 2)
  have hsmall : 63 < n ∨ n ^ 2 ≤ x := by
    by_contra! h
    exact finite_square_exclusion hx hn hno hmod h.1 h.2 he
  have hp := squarefree_exponent_coprime hn he
  have hs := square_exponent_obstruction hx hn hno hxo he
  by_cases hbound : d ^ 2 ≤ x
  · obtain ⟨j, hj1, hj2⟩ := small_norm_convergent hb hd hab hbound he'
    have hroot : 1 < Real.sqrt (x : ℝ) := by
      have hxr : 1 < (x : ℝ) := by exact_mod_cast hx
      have hr := Real.sq_sqrt (by positivity : 0 ≤ (x : ℝ))
      have hp := Real.sqrt_nonneg (x : ℝ)
      nlinarith
    have hjbound := convergent_index_bound hroot (irrational_sqrt_natCast_iff.mpr hns) j
    rw [hj1] at hjbound
    have h := h1 x n hx hn hxo hno' hmod hns hsmall hp hs
    dsimp only at h
    rw [hcan, Nat.sqrt_eq', hres, hden] at h
    exact h rfl hdiv hcop hbound j (Finset.mem_range.mpr hjbound) hj1 (hj2 ▸ he')
  · have hdle := Nat.le_of_dvd (by omega : 0 < n) (show d ∣ n from hnorm ▸ dvd_mul_left d (g ^ 2))
    have hxn : x < n ^ 2 := lt_of_lt_of_le (by omega) (Nat.pow_le_pow_left hdle 2)
    have hnlarge : 63 < n := by omega
    have h := h2 n hnlarge hno' x (Finset.mem_Ico.mpr ⟨hx, hxn⟩) hxo hmod hns hp hs
    dsimp only at h
    rw [hcan, Nat.sqrt_eq', hres, hden] at h
    have ht := h rfl hdiv hcop (by omega)
    rw [← he', Nat.sqrt_eq'] at ht
    exact ht rfl

end OMA.R_OeisA232616_conjecture_3_R1_H1_R2_H2_R2

