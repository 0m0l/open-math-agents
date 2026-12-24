import OMAReductions.R_mo_497324_R1

/-! # Periods of shifted exponential gcds and coprime orders -/
-- Credit: @kumagi

namespace OMA.R_mo_497324_R1_H1_R1

/- Let d(n) = gcd(2^n-1,3^(n+1)-1) as in MathOverflow 497324.
The finite-prime alternative gives an explicit period on all positive
indices. Conversely every positive shift fails on a whole progression
if the primes in the question are unbounded. Index zero is excluded.
-/

/-- Uniform control of each prime power, valid for any two bases.
Proved below by prime_power_bound. -/
def H1 : Prop :=
  ∀ a b n p e : ℕ, 1 < a → 1 < b → 0 < n → p.Prime → 0 < e →
    p^e ∣ Nat.gcd (a^n-1) (b^(n+1)-1) →
    (p^e ∣ a^(p-1)-1 ∨ p^e ∣ b^(p-1)-1)

/-- The remaining question uses just natural numbers and shifted gcds.
For every proposed period it suffices to find a single discrepancy. -/
def H2 : Prop :=
  ∀ P : ℕ, 0 < P → ∃ n : ℕ, 0 < n ∧
    Nat.gcd (2^n-1) (3^(n+1)-1) ≠ Nat.gcd (2^(n+P)-1) (3^(n+P+1)-1)

lemma order_dvd_iff (a n d : ℕ) (ha : 1 < a) :
    orderOf (a : ZMod d) ∣ n ↔ d ∣ a^n-1 := by
  have hpos : 1 ≤ a^n := Nat.one_le_pow n a (by omega)
  rw [orderOf_dvd_iff_pow_eq_one, ← Nat.cast_pow,
    ← Nat.cast_one (R := ZMod d), ZMod.natCast_eq_natCast_iff,
    Nat.ModEq.comm, Nat.modEq_iff_dvd' hpos]

lemma base_unit {a n p e : ℕ} (ha : 1 < a) (hn : 0 < n)
    (hp : p.Prime) (he : 0 < e) (h : p^e ∣ a^n-1) : a.Coprime (p^e) := by
  have hd : p ∣ a^n-1 := (dvd_pow_self p he.ne').trans h
  have hnd : ¬p ∣ a := by
    intro hpa
    have ht := dvd_pow hpa hn.ne'
    have hpos : 1 ≤ a^n := Nat.one_le_pow n a (by omega)
    apply hp.not_dvd_one
    apply (Nat.dvd_add_iff_right hd).mpr
    rwa [Nat.sub_add_cancel hpos]
  exact (hp.coprime_iff_not_dvd.mpr hnd).symm.pow_right e

lemma lift_bound (p e a n : ℕ) (hp : p.Prime) (he : 0 < e) (ha : 1 < a)
    (hn : ¬ p ∣ n) (hd : p^e ∣ a^n-1) : p^e ∣ a^(p-1)-1 := by
  have hn' : 0 < n := Nat.pos_of_ne_zero (by intro h; exact hn (h ▸ dvd_zero _))
  have hu := base_unit ha hn' hp he hd
  have hd' := (order_dvd_iff a n (p^e) ha).mpr hd
  have ht : orderOf (a : ZMod (p^e)) ∣ Nat.totient (p^e) := by
    apply orderOf_dvd_of_pow_eq_one
    rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod (p^e)), ZMod.natCast_eq_natCast_iff]
    exact Nat.ModEq.pow_totient hu
  rw [Nat.totient_prime_pow hp he] at ht
  have hcop := Nat.Coprime.of_dvd_left hd'
    ((hp.coprime_iff_not_dvd.mpr hn).symm.pow_right (e-1))
  exact (order_dvd_iff a (p-1) (p^e) ha).mp (hcop.dvd_of_dvd_mul_left ht)

lemma prime_power_bound : H1 := by
  intro a b n p e ha hb hn hp he hd
  obtain ⟨ha',hb'⟩ := Nat.dvd_gcd_iff.mp hd
  by_cases h : p ∣ n
  · have hn' : ¬p ∣ n+1 := fun h' => hp.not_dvd_one ((Nat.dvd_add_iff_right h).mpr h')
    exact Or.inr (lift_bound p e b (n+1) hp he hb hn' hb')
  · exact Or.inl (lift_bound p e a n hp he ha h ha')

lemma small_power {a b n p e N : ℕ} (h1 : H1)
    (ha : 1 < a) (hb : 1 < b) (hn : 0 < n) (hp : p.Prime) (he : 0 < e)
    (hN : p ≤ N) (hd : p^e ∣ Nat.gcd (a^n-1) (b^(n+1)-1)) :
    p^e ≤ (max a b)^N := by
  have hpos : p-1 ≠ 0 := by have := hp.two_le; omega
  rcases h1 a b n p e ha hb hn hp he hd with h|h
  · exact (Nat.le_of_dvd (Nat.sub_pos_of_lt (Nat.one_lt_pow hpos ha)) h).trans
      ((Nat.sub_le _ _).trans ((Nat.pow_le_pow_left (le_max_left a b) _).trans (Nat.pow_le_pow_right (by omega) (by omega))))
  · exact (Nat.le_of_dvd (Nat.sub_pos_of_lt (Nat.one_lt_pow hpos hb)) h).trans
      ((Nat.sub_le _ _).trans ((Nat.pow_le_pow_left (le_max_right a b) _).trans (Nat.pow_le_pow_right (by omega) (by omega))))

lemma power_shift {a p e n P : ℕ} (ha : 1 < a) (hn : 0 < n)
    (hp : p.Prime) (he : 0 < e) (hP : Nat.totient (p^e) ∣ P) :
    p^e ∣ a^n-1 ↔ p^e ∣ a^(n+P)-1 := by
  by_cases hu : a.Coprime (p^e)
  · have ht : orderOf (a : ZMod (p^e)) ∣ Nat.totient (p^e) := by
      apply orderOf_dvd_of_pow_eq_one
      rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod (p^e)), ZMod.natCast_eq_natCast_iff]
      exact Nat.ModEq.pow_totient hu
    rw [← order_dvd_iff a n _ ha,← order_dvd_iff a (n+P) _ ha]
    exact Nat.dvd_add_iff_left (ht.trans hP)
  exact iff_of_false (fun h => hu (base_unit ha hn hp he h))
    (fun h => hu (base_unit ha (by omega) hp he h))

lemma shift_test {a b n d : ℕ} (ha : 1 < a) (hb : 1 < b)
    (hd : d ∣ Nat.gcd (a^n-1) (b^(n+1)-1)) (P : ℕ) :
    d ∣ Nat.gcd (a^(n+P)-1) (b^(n+P+1)-1) ↔ d ∣ Nat.gcd (a^P-1) (b^P-1) := by
  rw [Nat.dvd_gcd_iff,← order_dvd_iff a n d ha,← order_dvd_iff b (n+1) d hb] at hd
  rw [show n+P+1 = n+1+P by omega,Nat.dvd_gcd_iff,Nat.dvd_gcd_iff,
    ← order_dvd_iff a (n+P) d ha, ← order_dvd_iff b (n+1+P) d hb,
    ← order_dvd_iff a P d ha, ← order_dvd_iff b P d hb,
    ← Nat.dvd_add_iff_right hd.1, ← Nat.dvd_add_iff_right hd.2]

/-- If the prime support is bounded by N, the same period works at
every positive index, with no exceptional initial segment. -/
lemma uniform_period {a b : ℕ} (ha : 1 < a) (hb : 1 < b) (N : ℕ)
    (hpr : ∀ n : ℕ, 0 < n → ∀ p : ℕ, p.Prime →
      p ∣ Nat.gcd (a^n-1) (b^(n+1)-1) → p ≤ N)
    (h1 : H1) :
    let P := Nat.factorial ((max a b)^N)
    ∀ n : ℕ, 0 < n →
      Nat.gcd (a^n-1) (b^(n+1)-1) = Nat.gcd (a^(n+P)-1) (b^(n+P+1)-1) := by
  intro P n hn
  let D (k : ℕ) := Nat.gcd (a^k-1) (b^(k+1)-1)
  have period (p e : ℕ) (hp : p.Prime) (he : 0 < e)
      (k : ℕ) (hk : 0 < k) (hd : p^e ∣ D k) : Nat.totient (p^e) ∣ P := by
    have hN := hpr k hk p hp ((dvd_pow_self p he.ne').trans hd)
    exact Nat.dvd_factorial (Nat.totient_pos.mpr (pow_pos hp.pos _))
      ((Nat.totient_le _).trans (small_power h1 ha hb hk hp he hN hd))
  have aux (p e : ℕ) (hp : p.Prime) (he : 0 < e)
      (hP : Nat.totient (p^e) ∣ P) : p^e ∣ D n ↔ p^e ∣ D (n+P) := by
    dsimp only [D]
    rw [show n+P+1 = n+1+P by omega,Nat.dvd_gcd_iff,Nat.dvd_gcd_iff,
      power_shift ha hn hp he hP,power_shift hb (by omega : 0 < n+1) hp he hP]
  apply Nat.dvd_antisymm
  · apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro p e hp hd
    by_cases he : e = 0
    · simp [he]
    have he' : 0 < e := Nat.pos_of_ne_zero he
    exact (aux p e hp he' (period p e hp he' n hn hd)).mp hd
  · apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro p e hp hd
    by_cases he : e = 0
    · simp [he]
    have he' : 0 < e := Nat.pos_of_ne_zero he
    exact (aux p e hp he' (period p e hp he' (n+P) (by omega) hd)).mpr hd

lemma qualifying {p n : ℕ} (hp : p.Prime) (hn : 0 < n)
    (hd : p ∣ Nat.gcd (2^n-1) (3^(n+1)-1)) :
    5 ≤ p ∧ Nat.Coprime (orderOf (2 : ZMod p)) (orderOf (3 : ZMod p)) := by
  obtain ⟨ha,hb⟩ := Nat.dvd_gcd_iff.mp hd
  have h2 : (2:ℕ).Coprime p := by
    simpa using base_unit (by decide : 1 < 2) hn hp (by decide : 0 < 1) (by simpa using ha)
  have h3 : (3:ℕ).Coprime p := by
    simpa using base_unit (by decide : 1 < 3) (by omega : 0 < n+1) hp (by decide : 0 < 1)
      (by simpa using hb)
  have ha' := (order_dvd_iff 2 n p (by decide)).mpr ha
  have hb' := (order_dvd_iff 3 (n+1) p (by decide)).mpr hb
  norm_num only [Nat.cast_ofNat] at ha' hb'
  refine ⟨?_,Nat.Coprime.of_dvd ha' hb' (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n))⟩
  have hv := hp.two_le
  have hne2 : p ≠ 2 := by rintro rfl; exact (by decide : ¬Nat.Coprime 2 2) h2
  have hne3 : p ≠ 3 := by rintro rfl; exact (by decide : ¬Nat.Coprime 3 3) h3
  have hne4 : p ≠ 4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) hp
  omega

-- The private quadratic reciprocity lemmas of the parent reduction are
-- included here to recover all the side conditions on its witnesses.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-497324.R1.lean#L58-L190
-- Credit: @jagraj28

private lemma two_ne_zero_zmod {q : ℕ} (hq5 : 5 ≤ q) : (2 : ZMod q) ≠ 0 := by
  intro h0
  have hcast : ((2 : ℕ) : ZMod q) = 0 := by simpa using h0
  have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp hcast
  have hle : q ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

private lemma three_ne_zero_zmod {q : ℕ} (hq5 : 5 ≤ q) : (3 : ZMod q) ≠ 0 := by
  intro h0
  have hcast : ((3 : ℕ) : ZMod q) = 0 := by simpa using h0
  have hdvd : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).mp hcast
  have hle : q ≤ 3 := Nat.le_of_dvd (by decide) hdvd
  omega

private lemma isSquare_of_odd_orderOf_aux {q : ℕ} [Fact q.Prime] (hq : q.Prime) (hq5 : 5 ≤ q)
    {a : ZMod q} (ha : a ≠ 0) (hodd : Odd (orderOf a)) :
    IsSquare a := by
  have hnot2 : ¬ (2 ∣ q) := fun hdvd => by
    rcases hq.eq_one_or_self_of_dvd 2 hdvd with h | h <;> omega
  have hsub : q - 1 = 2 * (q / 2) := by omega
  have hdvd_sub : orderOf a ∣ q - 1 := ZMod.orderOf_dvd_card_sub_one ha
  rw [hsub] at hdvd_sub
  have hcop2 : Nat.Coprime (orderOf a) 2 := by
    refine ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2)).mpr ?_).symm
    rcases hodd with ⟨k, hk⟩
    omega
  have hdvd_half : orderOf a ∣ q / 2 := hcop2.dvd_of_dvd_mul_left hdvd_sub
  rcases hdvd_half with ⟨m, hm⟩
  have hpow : a ^ (q / 2) = 1 := by
    rw [hm, pow_mul, pow_orderOf_eq_one, one_pow]
  exact (ZMod.euler_criterion q ha).mpr hpow

private lemma isSquare_of_odd_orderOf {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q)
    {a : ZMod q} (ha : a ≠ 0) (hodd : Odd (orderOf a)) :
    IsSquare a :=
  @isSquare_of_odd_orderOf_aux q (Fact.mk hq) hq hq5 a ha hodd

private lemma odd_orderOf_two_or_three {q : ℕ}
    (hcop : Nat.Coprime (orderOf (2 : ZMod q)) (orderOf (3 : ZMod q))) :
    Odd (orderOf (2 : ZMod q)) ∨ Odd (orderOf (3 : ZMod q)) := by
  rcases Nat.even_or_odd (orderOf (2 : ZMod q)) with he2 | ho2
  · rcases Nat.even_or_odd (orderOf (3 : ZMod q)) with he3 | ho3
    · exfalso
      have hd2 : 2 ∣ orderOf (2 : ZMod q) := by
        rcases he2 with ⟨r, hr⟩
        exact ⟨r, by omega⟩
      have hd3 : 2 ∣ orderOf (3 : ZMod q) := by
        rcases he3 with ⟨r, hr⟩
        exact ⟨r, by omega⟩
      have hdg : 2 ∣ Nat.gcd (orderOf (2 : ZMod q)) (orderOf (3 : ZMod q)) :=
        Nat.dvd_gcd hd2 hd3
      rw [hcop.gcd_eq_one] at hdg
      omega
    · exact Or.inr ho3
  · exact Or.inl ho2

private lemma isSquare_two_or_three {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q)
    (hcop : Nat.Coprime (orderOf (2 : ZMod q)) (orderOf (3 : ZMod q))) :
    IsSquare (2 : ZMod q) ∨ IsSquare (3 : ZMod q) := by
  rcases odd_orderOf_two_or_three hcop with ho2 | ho3
  · exact Or.inl (isSquare_of_odd_orderOf hq hq5 (two_ne_zero_zmod hq5) ho2)
  · exact Or.inr (isSquare_of_odd_orderOf hq hq5 (three_ne_zero_zmod hq5) ho3)

private lemma isSquare_two_iff_aux {q : ℕ} [Fact q.Prime] (hq5 : 5 ≤ q) :
    IsSquare (2 : ZMod q) ↔ q % 8 = 1 ∨ q % 8 = 7 :=
  ZMod.exists_sq_eq_two_iff (by omega : q ≠ 2)

private lemma isSquare_two_iff {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) :
    IsSquare (2 : ZMod q) ↔ q % 8 = 1 ∨ q % 8 = 7 :=
  @isSquare_two_iff_aux q (Fact.mk hq) hq5

private lemma isSquare_one_zmod3 : IsSquare ((1 : ℕ) : ZMod 3) := ⟨1, by decide⟩

private lemma not_isSquare_two_zmod3 : ¬ IsSquare ((2 : ℕ) : ZMod 3) := by
  change ¬ IsSquare (2 : ZMod 3)
  rw [@ZMod.euler_criterion 3 (Fact.mk (by decide : Nat.Prime 3)) 2 (by decide)]
  decide

private lemma isSquare_three_iff_aux {q : ℕ} [Fact q.Prime] [Fact (Nat.Prime 3)]
    (hq : q.Prime) (hq5 : 5 ≤ q) :
    IsSquare (3 : ZMod q) ↔ q % 12 = 1 ∨ q % 12 = 11 := by
  have hnot2 : ¬ (2 ∣ q) := fun hdvd => by
    rcases hq.eq_one_or_self_of_dvd 2 hdvd with h | h <;> omega
  have hnot3 : ¬ (3 ∣ q) := fun hdvd => by
    rcases hq.eq_one_or_self_of_dvd 3 hdvd with h | h <;> omega
  have hmod4 : q % 4 = 1 ∨ q % 4 = 3 := by omega
  have hmod3 : q % 3 = 1 ∨ q % 3 = 2 := by omega
  have hcast : ((3 : ℕ) : ZMod q) = (3 : ZMod q) := Nat.cast_ofNat
  rcases hmod4 with hq4 | hq4
  · rw [← hcast, ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hq4 (by decide : (3 : ℕ) ≠ 2),
      ← ZMod.natCast_mod q 3]
    rcases hmod3 with hq3 | hq3
    · rw [hq3]
      exact ⟨fun _ => Or.inl (by omega), fun _ => isSquare_one_zmod3⟩
    · rw [hq3]
      exact ⟨fun h => absurd h not_isSquare_two_zmod3, fun h => by omega⟩
  · rw [← hcast,
      ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three hq4 (by decide : (3 : ℕ) % 4 = 3)
        (by omega : q ≠ 3),
      ← ZMod.natCast_mod q 3]
    rcases hmod3 with hq3 | hq3
    · rw [hq3]
      exact ⟨fun h => absurd isSquare_one_zmod3 h, fun h => by omega⟩
    · rw [hq3]
      exact ⟨fun _ => Or.inr (by omega), fun _ => not_isSquare_two_zmod3⟩

private lemma isSquare_three_iff {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) :
    IsSquare (3 : ZMod q) ↔ q % 12 = 1 ∨ q % 12 = 11 :=
  @isSquare_three_iff_aux q (Fact.mk hq) (Fact.mk (by decide : Nat.Prime 3)) hq hq5

private lemma isSquare_two_or_three_iff_mod_24 {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) :
    (IsSquare (2 : ZMod q) ∨ IsSquare (3 : ZMod q)) ↔ (q % 24 ≠ 5 ∧ q % 24 ≠ 19) := by
  have hnot2 : ¬ (2 ∣ q) := fun hdvd => by
    rcases hq.eq_one_or_self_of_dvd 2 hdvd with h | h <;> omega
  have hnot3 : ¬ (3 ∣ q) := fun hdvd => by
    rcases hq.eq_one_or_self_of_dvd 3 hdvd with h | h <;> omega
  rw [isSquare_two_iff hq hq5, isSquare_three_iff hq hq5]
  set r := q % 24
  have hr_lt : r < 24 := Nat.mod_lt q (by decide)
  have hq_eq : q = 24 * (q / 24) + r := (Nat.div_add_mod q 24).symm
  have hr2 : r % 2 = 1 := by omega
  have hr3 : r % 3 ≠ 0 := by omega
  have hm8 : q % 8 = r % 8 := by omega
  have hm12 : q % 12 = r % 12 := by omega
  rw [hm8, hm12]
  interval_cases r <;> omega

private lemma mod_24_obstruction {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q)
    (hcop : Nat.Coprime (orderOf (2 : ZMod q)) (orderOf (3 : ZMod q))) :
    (q % 24 ≠ 5 ∧ q % 24 ≠ 19) ∧ (IsSquare (2 : ZMod q) ∨ IsSquare (3 : ZMod q)) := by
  have hsq := isSquare_two_or_three hq hq5 hcop
  exact ⟨(isSquare_two_or_three_iff_mod_24 hq hq5).mp hsq, hsq⟩

/-- An explicit CRT representative below p-1, followed by a whole
progression of indices giving the same prime divisor. -/
lemma first_hit {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hc : Nat.Coprime (orderOf (2 : ZMod p)) (orderOf (3 : ZMod p))) :
    ∃ n : ℕ, 0 < n ∧ n < p-1 ∧ ∀ t : ℕ,
      p ∣ Nat.gcd (2^(n+t*(p-1))-1) (3^(n+t*(p-1)+1)-1) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let a := orderOf (2 : ZMod p)
  let b := orderOf (3 : ZMod p)
  have ha : a ∣ p-1 := ZMod.orderOf_dvd_card_sub_one (two_ne_zero_zmod hp5)
  have hb : b ∣ p-1 := ZMod.orderOf_dvd_card_sub_one (three_ne_zero_zmod hp5)
  have ha' : 0 < a := Nat.pos_of_dvd_of_pos ha (by omega)
  have hb' : 0 < b := Nat.pos_of_dvd_of_pos hb (by omega)
  have hb1 : b ≠ 1 := by
    intro he
    have hd : p ∣ 3^1-1 := (order_dvd_iff 3 1 p (by decide)).mp (by
      norm_num only [Nat.cast_ofNat]
      exact he.dvd)
    norm_num at hd
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  let x := Nat.chineseRemainder hc 0 (b-1)
  have hx : a ∣ x.val := Nat.modEq_zero_iff_dvd.mp x.property.1
  have hy : b ∣ x.val+1 := by
    have h : x.val+1 ≡ b [MOD b] := by
      have h' : x.val+1 ≡ b-1+1 [MOD b] := x.property.2.add_right 1
      rwa [Nat.sub_add_cancel hb'] at h'
    exact Nat.modEq_zero_iff_dvd.mp (h.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
  have hx0 : 0 < x.val := by
    by_contra! h
    have h1 : b ∣ 1 := by simpa [show x.val = 0 by omega] using hy
    exact hb1 (Nat.eq_one_of_dvd_one h1)
  have hxlt : x.val < a*b := Nat.chineseRemainder_lt_mul hc _ _ ha'.ne' hb'.ne'
  have hab : a*b ≤ p-1 := Nat.le_of_dvd (by omega) (hc.mul_dvd_of_dvd_of_dvd ha hb)
  refine ⟨x.val,hx0,hxlt.trans_le hab,?_⟩
  intro t
  rw [Nat.dvd_gcd_iff,← order_dvd_iff 2 _ _ (by decide),← order_dvd_iff 3 _ _ (by decide)]
  norm_num only [Nat.cast_ofNat]
  rw [show x.val + t*(p-1)+1 = x.val+1+t*(p-1) by omega]
  exact ⟨dvd_add hx (dvd_mul_of_dvd_right ha _),dvd_add hy (dvd_mul_of_dvd_right hb _)⟩

/-- A prime separating the two gcds recurs in an entire arithmetic progression. -/
theorem progression (h : OMA.R_mo_497324_R1.H1) (P M : ℕ) (hP : 0 < P) :
    ∃ p : ℕ, M < p ∧ p.Prime ∧ ∃ n : ℕ, 0 < n ∧ n < p-1 ∧ ∀ t : ℕ,
      let k := n+t*(p-1)
      p ∣ Nat.gcd (2^k-1) (3^(k+1)-1) ∧
      ¬p ∣ Nat.gcd (2^(k+P)-1) (3^(k+P+1)-1) := by
  let L := M+2^P
  obtain ⟨p,hp,hprime,hp5,_,_,_,hc⟩ := h (L+L) ⟨L,rfl⟩
  obtain ⟨n,hn,hlt,hh⟩ := first_hit hprime hp5 hc
  have hM : M < p := lt_of_le_of_lt ((Nat.le_add_right M (2^P)).trans (Nat.le_add_right L L)) hp
  dsimp [L] at hp
  refine ⟨p,hM,hprime,n,hn,hlt,?_⟩
  intro t k
  refine ⟨hh t,?_⟩
  intro hd
  have hq := (shift_test (by decide : 1 < 2) (by decide : 1 < 3) (hh t) P).mp hd
  have hu := Nat.le_of_dvd (Nat.sub_pos_of_lt (Nat.one_lt_pow hP.ne' (by decide : 1 < 2)))
    (Nat.dvd_gcd_iff.mp hq).1
  omega

theorem converse : OMA.R_mo_497324_R1.H1 → H2 := by
  intro h P hP
  obtain ⟨p,_,_,n,hn,_,hh⟩ := progression h P 0 hP
  have hx := hh 0
  simp only [zero_mul,add_zero] at hx
  exact ⟨n,hn,fun heq => hx.2 (heq ▸ hx.1)⟩

theorem main : H1 → H2 → OMA.R_mo_497324_R1.H1 := by
  intro h1 h2 N _
  by_contra hno
  have hpr : ∀ n : ℕ, 0 < n → ∀ p : ℕ, p.Prime →
      p ∣ Nat.gcd (2^n-1) (3^(n+1)-1) → p ≤ N := by
    intro n hn p hp hd
    by_contra! hlt
    obtain ⟨hp5,hc⟩ := qualifying hp hn hd
    obtain ⟨⟨hm5,hm19⟩,hsq⟩ := mod_24_obstruction hp hp5 hc
    exact hno ⟨p,hlt,hp,hp5,hm5,hm19,hsq,hc⟩
  obtain ⟨n,hn,hneq⟩ := h2 _ (Nat.factorial_pos ((max 2 3)^N))
  exact hneq (uniform_period (by decide : 1 < 2) (by decide : 1 < 3) N hpr h1 n hn)

/-- Lifting an exponent from p to p^e costs at most a power of p. -/
lemma lift_order {a p n : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (ha : 1 < a)
    (hn : 0 < n) (hd : p ∣ a^n-1) (e : ℕ) :
    orderOf (a : ZMod (p^e)) ∣ n*p^e := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hlt := Nat.one_lt_pow hn.ne' ha
  have hnd : ¬p ∣ a^n := by
    intro ht
    apply hp.not_dvd_one
    apply (Nat.dvd_add_iff_right hd).mpr
    rwa [Nat.sub_add_cancel hlt.le]
  have he := pow_pos hp.pos e
  have hv := padicValNat.pow_sub_pow (hp.odd_of_ne_two (by omega)) hlt hd hnd he.ne'
  rw [one_pow,← Nat.factorization_def _ hp,← Nat.factorization_def _ hp,
    ← Nat.factorization_def _ hp,Nat.factorization_pow_self hp] at hv
  rw [order_dvd_iff _ _ _ ha,pow_mul,hp.pow_dvd_iff_le_factorization
    (Nat.sub_pos_of_lt (Nat.one_lt_pow he.ne' hlt)).ne']
  omega

lemma simultaneous {a b : ℕ} (hc : a.Coprime b) (ha : 0 < a) (hb : 0 < b) :
    ∃ n : ℕ, 0 < n ∧ a ∣ n ∧ b ∣ n+1 := by
  let x := Nat.chineseRemainder hc 0 (b-1)
  have hx : a ∣ x.val := Nat.modEq_zero_iff_dvd.mp x.property.1
  have hy : b ∣ x.val+1 := by
    have h : x.val+1 ≡ b [MOD b] := by
      have h' : x.val+1 ≡ b-1+1 [MOD b] := x.property.2.add_right 1
      rwa [Nat.sub_add_cancel hb] at h'
    exact Nat.modEq_zero_iff_dvd.mp (h.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
  refine ⟨x.val + a*b, by positivity, dvd_add hx (dvd_mul_right _ _), ?_⟩
  rw [show x.val+a*b+1 = x.val+1+a*b by omega]
  exact dvd_add hy (dvd_mul_left _ _)

/-- The upper bound in H1 is sharp, prime by prime. For a qualifying prime
the largest attainable exponent is the larger of the two Fermat valuations. -/
theorem exact_power {p e : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (he : 0 < e) :
    (∃ n : ℕ, 0 < n ∧ p^e ∣ Nat.gcd (2^n-1) (3^(n+1)-1)) ↔
      Nat.Coprime (orderOf (2 : ZMod p)) (orderOf (3 : ZMod p)) ∧
      (p^e ∣ 2^(p-1)-1 ∨ p^e ∣ 3^(p-1)-1) := by
  constructor
  · rintro ⟨n,hn,hd⟩
    exact ⟨(qualifying hp hn ((dvd_pow_self p he.ne').trans hd)).2,
      prime_power_bound 2 3 n p e (by decide) (by decide) hn hp he hd⟩
  rintro ⟨hc,hpow⟩
  obtain ⟨n,hn,_,hh⟩ := first_hit hp hp5 hc
  have hhit := hh 0
  simp only [zero_mul,add_zero,Nat.dvd_gcd_iff] at hhit
  let a := orderOf ((2:ℕ) : ZMod (p^e))
  let b := orderOf ((3:ℕ) : ZMod (p^e))
  have ha : a ∣ n*p^e := lift_order hp hp5 (by decide) hn hhit.1 e
  have hb : b ∣ (n+1)*p^e := lift_order hp hp5 (by decide) (by omega : 0 < n+1) hhit.2 e
  have ht : (p-1).Coprime (p^e) :=
    ((Nat.coprime_self_sub_right (by omega : 1 ≤ p)).mpr (Nat.coprime_one_right p)).symm.pow_right e
  have hs : n.Coprime (n+1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n)
  have hab : a.Coprime b := by
    rcases hpow with h|h
    · have hat : a ∣ p-1 := (order_dvd_iff 2 _ _ (by decide)).mpr h
      have hu := Nat.Coprime.of_dvd_left hat ht
      have han := hu.dvd_of_dvd_mul_right ha
      exact Nat.Coprime.of_dvd_right hb ((Nat.Coprime.of_dvd_left han hs).mul_right hu)
    · have hbt : b ∣ p-1 := (order_dvd_iff 3 _ _ (by decide)).mpr h
      have hu := Nat.Coprime.of_dvd_left hbt ht
      have hbn := hu.dvd_of_dvd_mul_right hb
      exact Nat.Coprime.of_dvd_left ha ((Nat.Coprime.of_dvd_right hbn hs).mul_left hu.symm)
  have hp' := pow_pos hp.pos e
  obtain ⟨k,hk,hka,hkb⟩ := simultaneous hab (Nat.pos_of_dvd_of_pos ha (by positivity))
    (Nat.pos_of_dvd_of_pos hb (by positivity))
  exact ⟨k,hk,Nat.dvd_gcd ((order_dvd_iff 2 _ _ (by decide)).mp hka)
    ((order_dvd_iff 3 _ _ (by decide)).mp hkb)⟩

end OMA.R_mo_497324_R1_H1_R1
