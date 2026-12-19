import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R1_H2_R2

/-!
A reduction of the odd-exponent Fermat-anchored branch using quotients modulo 3.
-/

open scoped BigOperators

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R1_H2_R2_H2_R1

private theorem odd_right_of_odd_product {a m k : ℕ}
    (h : a = m * k) (ha : Odd a) : Odd k := by
  rcases Nat.even_or_odd k with hk | hk
  · obtain ⟨j, hj⟩ := hk
    have h2 : 2 ∣ a := by
      refine ⟨m * j, ?_⟩
      rw [h, hj]
      ring
    obtain ⟨i, hi⟩ := ha
    omega
  · exact hk

private theorem odd_quotient (x : ℕ) {n : ℕ} (hx : 1 ≤ x) (hn : Odd n) :
    ∃ Q : ℕ, x ^ n + 1 = (x + 1) * Q ∧
      ∀ t : ℕ, t ∣ x + 1 → (Q : ZMod t) = (n : ZMod t) := by
  obtain ⟨j, hj⟩ := hn
  rw [show n = 2 * j + 1 by omega]
  clear hj
  induction j with
  | zero =>
      exact ⟨1, by simp, fun _ _ => by simp⟩
  | succ j ih =>
      obtain ⟨Q, hQ, hQc⟩ := ih
      refine ⟨Q + x ^ (2 * j + 1) * (x - 1), ?_, ?_⟩
      · have hx2 : x ^ 2 = 1 + (x + 1) * (x - 1) := calc
          x ^ 2 = (x - 1 + 1) ^ 2 := by rw [Nat.sub_add_cancel hx]
          _ = 1 + ((x - 1 + 1) + 1) * (x - 1) := by ring
          _ = _ := by rw [Nat.sub_add_cancel hx]
        calc
          x ^ (2 * (j + 1) + 1) + 1 =
              (x ^ (2 * j + 1) + 1) +
                (x + 1) * (x ^ (2 * j + 1) * (x - 1)) := by
            rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega,
              pow_add, hx2]
            ring
          _ = _ := by rw [hQ]; ring
      · intro t ht
        have hz := (ZMod.natCast_eq_zero_iff (x + 1) t).mpr ht
        have hxZ : (x : ZMod t) = -1 := by
          push_cast at hz
          linear_combination hz
        have hdZ : ((x - 1 : ℕ) : ZMod t) = -2 := by
          rw [Nat.cast_sub hx, hxZ]
          push_cast <;> ring
        have hpZ : (x : ZMod t) ^ (2 * j + 1) = -1 := by
          rw [hxZ, pow_add, pow_mul]
          simp
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, hpZ, hdZ, hQc t ht]
        push_cast <;> ring

private theorem lift_fermat_root {a d t : ℕ}
    (ha : Odd a) (hd : d ∣ a) (ht : t ∣ 2 ^ d + 1) :
    t ∣ 2 ^ a + 1 := by
  obtain ⟨k, hk⟩ := hd
  have hx : 0 < (2 : ℕ) ^ d := by positivity
  obtain ⟨Q, hQ, _⟩ := odd_quotient (2 ^ d) (by omega) (odd_right_of_odd_product hk ha)
  rw [hk, pow_mul, hQ]
  exact dvd_mul_of_dvd_left ht Q

private theorem three_power_dvd (k t : ℕ) (ht : Odd t) :
    3 ^ (k + 1) ∣ (2 : ℕ) ^ (3 ^ k * t) + 1 := by
  induction k with
  | zero =>
      obtain ⟨Q, hQ, _⟩ := odd_quotient 2 (by decide) ht
      simpa using (show 3 ∣ (2 : ℕ) ^ t + 1 from ⟨Q, hQ⟩)
  | succ k ih =>
      let x : ℕ := 2 ^ (3 ^ k * t)
      change 3 ^ (k + 1) ∣ x + 1 at ih
      have h3 : 3 ∣ x + 1 := by
        apply dvd_trans _ ih
        rw [pow_succ]
        exact dvd_mul_left 3 (3 ^ k)
      have hx : 0 < x := by dsimp [x]; positivity
      obtain ⟨Q, hQ, hQc⟩ :=
        odd_quotient x (by omega) (show Odd (3 : ℕ) from ⟨1, by decide⟩)
      have h3Q : 3 ∣ Q := (ZMod.natCast_eq_zero_iff Q 3).mp
        ((hQc 3 h3).trans ((ZMod.natCast_eq_zero_iff 3 3).mpr (dvd_refl 3)))
      obtain ⟨m, hm⟩ := ih
      obtain ⟨z, hz⟩ := h3Q
      have he : 3 ^ (k + 1) * t = (3 ^ k * t) * 3 := by
        rw [pow_succ]
        ring
      rw [he, pow_mul]
      change 3 ^ (k + 1 + 1) ∣ x ^ 3 + 1
      refine ⟨m * z, ?_⟩
      rw [show (3 : ℕ) ^ (k + 1 + 1) = 3 ^ (k + 1) * 3 from pow_succ _ _,
        hQ, hm, hz]
      ring

private theorem exponent_three_lower_bound {a : ℕ} (ha : Odd a) :
    a.factorization 3 + 1 ≤ (2 ^ a + 1).factorization 3 := by
  obtain ⟨t, ht⟩ := Nat.ordProj_dvd a 3
  have h := three_power_dvd (a.factorization 3) t (odd_right_of_odd_product ht ha)
  rw [← ht] at h
  exact (Nat.Prime.pow_dvd_iff_le_factorization
    (by decide : Nat.Prime 3) (by positivity)).mp h

private theorem three_not_dvd_of_factorization_zero {n : ℕ}
    (hn : n ≠ 0) (h : n.factorization 3 = 0) : ¬ 3 ∣ n := by
  intro hd
  have hd' : (3 : ℕ) ^ 1 ∣ n := by simpa only [pow_one] using hd
  have hh := (Nat.Prime.pow_dvd_iff_le_factorization
    (by decide : Nat.Prime 3) hn).mp hd'
  omega

private theorem three_balance {c a : ℕ} {S : Finset ℕ} (hc : c ≠ 0)
    (hS : ∀ p ∈ S, p.Prime)
    (heq : (2 ^ a + 1) * (1 + c) * (∏ p ∈ S, (1 + p)) =
      (2 * (2 ^ a * c)) * ∏ p ∈ S, p) :
    (2 ^ a + 1).factorization 3 + (1 + c).factorization 3 +
        (∑ p ∈ S, (1 + p).factorization 3) =
      c.factorization 3 + (if 3 ∈ S then 1 else 0) := by
  have hzero (p : ℕ) (hp : p ∈ S) (hne : p ≠ 3) : p.factorization 3 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    rcases (Nat.dvd_prime (hS p hp)).mp hd with h | h
    · omega
    · exact hne h.symm
  have hprod : (∏ p ∈ S, p).factorization 3 = if 3 ∈ S then 1 else 0 := by
    rw [Nat.factorization_prod (fun p hp => (hS p hp).ne_zero),
      Finsupp.finsetSum_apply]
    by_cases h3 : 3 ∈ S
    · rw [if_pos h3]
      calc
        (∑ p ∈ S, p.factorization 3) = (3 : ℕ).factorization 3 :=
          Finset.sum_eq_single 3 hzero (fun hn => (hn h3).elim)
        _ = 1 := Nat.Prime.factorization_self (by decide : Nat.Prime 3)
    · rw [if_neg h3]
      refine Finset.sum_eq_zero fun p hp => hzero p hp ?_
      rintro rfl
      exact h3 hp
  have hp0 : (∏ p ∈ S, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => (hS p hp).ne_zero
  have hp1 : (∏ p ∈ S, (1 + p)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
  have hf0 : 2 ^ a + 1 ≠ 0 := by positivity
  have hc1 : 1 + c ≠ 0 := by positivity
  have hpow0 : (2 : ℕ) ^ (a + 1) ≠ 0 := by positivity
  have hpow3 : ((2 : ℕ) ^ (a + 1)).factorization 3 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    exact (by decide : ¬ (3 : ℕ) ∣ 2)
      ((by decide : Nat.Prime 3).dvd_of_dvd_pow hd)
  have hb : 2 * (2 ^ a * c) = 2 ^ (a + 1) * c := by
    rw [pow_succ', mul_assoc]
  calc
    _ = ((2 ^ a + 1) * (1 + c) * ∏ p ∈ S, (1 + p)).factorization 3 := by
      rw [Nat.factorization_mul (mul_ne_zero hf0 hc1) hp1, Finsupp.add_apply,
        Nat.factorization_mul hf0 hc1, Finsupp.add_apply,
        Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply]
    _ = ((2 * (2 ^ a * c)) * ∏ p ∈ S, p).factorization 3 :=
      congrArg (fun n : ℕ => n.factorization 3) heq
    _ = _ := by
      rw [hb, Nat.factorization_mul (mul_ne_zero hpow0 hc) hp0, Finsupp.add_apply,
        Nat.factorization_mul hpow0 hc, Finsupp.add_apply, hpow3, zero_add, hprod]

private theorem residue_card_le_sum (S : Finset ℕ) :
    (S.filter fun p => p % 3 = 2).card ≤ ∑ p ∈ S, (1 + p).factorization 3 := by
  calc
    _ = ∑ p ∈ S.filter (fun p => p % 3 = 2), (1 : ℕ) := by simp
    _ ≤ ∑ p ∈ S.filter (fun p => p % 3 = 2), (1 + p).factorization 3 := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hm := (Finset.mem_filter.mp hp).2
      apply (Nat.Prime.pow_dvd_iff_le_factorization
        (by decide : Nat.Prime 3) (by positivity)).mp
      rw [pow_one]
      omega
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)

private theorem prime_divisor_mod_three_two {n : ℕ} (hn : n % 3 = 2) :
    ∃ t : ℕ, t.Prime ∧ t % 3 = 2 ∧ t ∣ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      let t := n.minFac
      have ht : t.Prime := Nat.minFac_prime (by omega)
      by_cases ht2 : t % 3 = 2
      · exact ⟨t, ht, ht2, Nat.minFac_dvd n⟩
      obtain ⟨m, hm⟩ := Nat.minFac_dvd n
      have hmpos : 0 < m := by
        by_cases h0 : m = 0
        · simp [h0] at hm
          omega
        · omega
      have hlt : m < n := calc
        m < 2 * m := by omega
        _ ≤ t * m := Nat.mul_le_mul_right m ht.two_le
        _ = n := hm.symm
      have hmod : n % 3 = (t % 3 * (m % 3)) % 3 := calc
        n % 3 = (t * m) % 3 := congrArg (fun z : ℕ => z % 3) hm
        _ = _ := Nat.mul_mod _ _ _
      have htm : t % 3 = 0 ∨ t % 3 = 1 := by omega
      have hm2 : m % 3 = 2 := by
        rcases htm with h0 | h1
        · simp [h0] at hmod
          omega
        · simpa [h1] using hmod.symm.trans hn
      obtain ⟨r, hr, hr2, hrm⟩ := ih m hlt hm2
      refine ⟨r, hr, hr2, ?_⟩
      rw [hm]
      exact dvd_mul_of_dvd_right hrm t

private theorem quotient_root {m d : ℕ} (hm : Odd m) (hd : Odd d) (hd3 : d % 3 = 2) :
    ∃ Q t : ℕ, (∀ s : ℕ, s ∣ 2 ^ m + 1 → (Q : ZMod s) = (d : ZMod s)) ∧
      t.Prime ∧ t % 3 = 2 ∧ t ∣ Q ∧ t ∣ 2 ^ (m * d) + 1 := by
  have h3 : 3 ∣ (2 : ℕ) ^ m + 1 := by
    obtain ⟨Q, hQ, _⟩ := odd_quotient 2 (by decide) hm
    exact ⟨Q, hQ⟩
  have hx : 0 < (2 : ℕ) ^ m := by positivity
  obtain ⟨Q, hQ, hQc⟩ := odd_quotient (2 ^ m) (by omega) hd
  have hmod : Q % 3 = d % 3 := by
    have hz := hQc 3 h3
    simpa only [ZMod.val_natCast] using congrArg (fun z : ZMod 3 => z.val) hz
  obtain ⟨t, ht, htmod, htQ⟩ := prime_divisor_mod_three_two (hmod.trans hd3)
  refine ⟨Q, t, hQc, ht, htmod, htQ, ?_⟩
  rw [pow_mul, hQ]
  exact dvd_mul_of_dvd_right htQ _

private theorem mem_of_prime_dvd_product {t : ℕ} (ht : t.Prime)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (hd : t ∣ ∏ p ∈ S, p) :
    t ∈ S := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      simp [ht.ne_one] at hd
  | @insert p S hp ih =>
      rw [Finset.prod_insert hp] at hd
      rcases ht.dvd_mul.mp hd with h | h
      · have hpp := hS p (Finset.mem_insert_self p S)
        have htp := ((Nat.dvd_prime hpp).mp h).resolve_left ht.ne_one
        exact Finset.mem_insert.mpr (Or.inl htp)
      · exact Finset.mem_insert.mpr
          (Or.inr (ih (fun r hr => hS r (Finset.mem_insert_of_mem hr)) h))

private theorem fermat_root_supply {c a t : ℕ} {S : Finset ℕ}
    (hc : c ≠ 0) (ha : 5 ≤ a) (hS : ∀ p ∈ S, p.Prime)
    (heq : (2 ^ a + 1) * (1 + c) * (∏ p ∈ S, (1 + p)) =
      (2 * (2 ^ a * c)) * ∏ p ∈ S, p)
    (ht : t.Prime) (hroot : t ∣ 2 ^ a + 1) :
    t ∈ S ∨ t ∈ c.primeFactors := by
  have ht2 : ¬ t ∣ 2 := by
    intro h
    have he := ((Nat.dvd_prime Nat.prime_two).mp h).resolve_left ht.ne_one
    subst t
    have h2a : 2 ∣ (2 : ℕ) ^ a := by
      rw [show a = (a - 1) + 1 by omega, pow_succ']
      exact dvd_mul_right 2 _
    omega
  have hR : t ∣ (2 * (2 ^ a * c)) * ∏ p ∈ S, p := by
    rw [← heq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hroot _) _
  rcases ht.dvd_mul.mp hR with h | h
  · have hb := (ht.dvd_mul.mp h).resolve_left ht2
    have htc := (ht.dvd_mul.mp hb).resolve_left
      (fun hd => ht2 (ht.dvd_of_dvd_pow hd))
    exact Or.inr (Nat.mem_primeFactors.mpr ⟨ht, htc, hc⟩)
  · exact Or.inl (mem_of_prime_dvd_product ht S hS h)

private theorem root_order {d t : ℕ} (hd : d.Prime) (ht : t.Prime)
    (ht3 : t ≠ 3) (hroot : t ∣ 2 ^ d + 1) :
    orderOf (4 : ZMod t) = d := by
  have hz := (ZMod.natCast_eq_zero_iff (2 ^ d + 1) t).mpr hroot
  have h2 : (2 : ZMod t) ^ d = -1 := by
    push_cast at hz
    linear_combination hz
  have h4 : (4 : ZMod t) ^ d = 1 := calc
    _ = ((2 : ZMod t) ^ 2) ^ d := by norm_num
    _ = ((2 : ZMod t) ^ d) ^ 2 := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm 2 d]
    _ = 1 := by rw [h2]; norm_num
  rcases (Nat.dvd_prime hd).mp (orderOf_dvd_of_pow_eq_one h4) with ho | ho
  · have he : (4 : ZMod t) = 1 := by
      simpa only [ho, pow_one] using pow_orderOf_eq_one (4 : ZMod t)
    have hz3 : ((3 : ℕ) : ZMod t) = 0 := by
      change (3 : ZMod t) = 0
      linear_combination he
    have ht_dvd := (ZMod.natCast_eq_zero_iff 3 t).mp hz3
    have ht_eq : t = 1 ∨ t = 3 :=
      (Nat.dvd_prime (by decide : Nat.Prime 3)).mp ht_dvd
    exact (ht3 (ht_eq.resolve_left ht.ne_one)).elim
  · exact ho

private theorem prime_self_not_root {d : ℕ} (hd : d.Prime) (hd3 : d ≠ 3) :
    ¬ d ∣ 2 ^ d + 1 := by
  letI : Fact d.Prime := ⟨hd⟩
  intro h
  have hF : (2 : ZMod d) ^ d = 2 := by
    simpa only [ZMod.card] using (FiniteField.pow_card (2 : ZMod d))
  have hz := (ZMod.natCast_eq_zero_iff (2 ^ d + 1) d).mpr h
  push_cast at hz
  rw [hF] at hz
  have hz3 : ((3 : ℕ) : ZMod d) = 0 := by
    change (3 : ZMod d) = 0
    linear_combination hz
  exact hd3 (((Nat.dvd_prime (by decide : Nat.Prime 3)).mp
    ((ZMod.natCast_eq_zero_iff 3 d).mp hz3)).resolve_left hd.ne_one)

private theorem count_orders {D T : Finset ℕ}
    (h : ∀ d ∈ D, ∃ t ∈ T, orderOf (4 : ZMod t) = d) :
    D.card ≤ T.card := by
  classical
  let f (d : ℕ) := if hd : d ∈ D then Classical.choose (h d hd) else 0
  have hf (d : ℕ) (hd : d ∈ D) : f d ∈ T ∧ orderOf (4 : ZMod (f d)) = d := by
    have he : f d = Classical.choose (h d hd) := by
      simp only [f, dif_pos hd]
    exact Eq.mpr
      (congrArg (fun t : ℕ => t ∈ T ∧ orderOf (4 : ZMod t) = d) he)
      (Classical.choose_spec (h d hd))
  refine Finset.card_le_card_of_injOn f (fun d hd => (hf d hd).1) ?_
  intro d hd e he hde
  have hord := (hf d hd).2
  rw [hde] at hord
  exact hord.symm.trans (hf e he).2

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    c.primeFactors.card = 1 → c ≠ 9 → 25 ≤ c → 3 ∣ c →
    ∃ V : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      5 ≤ a → Odd a → 4 ≤ S.card →
      S ⊆ Finset.Icc 3 ((2 ^ a + 1) * (1 + c)) →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) →
      (2 ^ a + 1) * (1 + c) * (∏ p ∈ S, (1 + p)) =
        (2 * (2 ^ a * c)) * ∏ p ∈ S, p →
      a.factorization 3 + 1 + (S.filter fun p => p % 3 = 2).card ≤ c.factorization 3 →
      (a.primeFactors.filter fun d => d % 6 = 5).card ≤
        (S.filter fun p => p % 3 = 2).card →
      ∀ p ∈ S, p % 4 = 3 →
        (∃ r ∈ S, p < r ∧ 2 * p ∣ r + 1 ∧ r ∣ 2 ^ a + 1) →
        (1 + p).factorization 2 ≤ V

def H2 : Prop :=
  ∀ c q : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    c.primeFactors = {q} → c ≠ 9 → 25 ≤ c → ¬ 3 ∣ c → c % 3 = 1 →
    ∃ V : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      5 ≤ a → Odd a → 4 ≤ S.card →
      S ⊆ Finset.Icc 3 ((2 ^ a + 1) * (1 + c)) →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) →
      (2 ^ a + 1) * (1 + c) * (∏ p ∈ S, (1 + p)) =
        (2 * (2 ^ a * c)) * ∏ p ∈ S, p →
      3 ∈ S → (∀ t ∈ S, t ≠ 3 → t % 3 = 1) →
      (∀ k ∈ a.primeFactors, k % 6 = 1) →
      ∀ p ∈ S, p % 4 = 3 →
        (∃ r ∈ S, p < r ∧ 2 * p ∣ r + 1 ∧ r ∣ 2 ^ a + 1) →
        (1 + p).factorization 2 ≤ V

def H3 : Prop :=
  ∀ c q d : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    c.primeFactors = {q} → c ≠ 9 → 25 ≤ c → ¬ 3 ∣ c → c % 3 = 1 →
    q % 3 = 2 → d.Prime → d % 6 = 5 → orderOf (4 : ZMod q) = d →
    ∃ V : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      5 ≤ a → Odd a → 4 ≤ S.card →
      S ⊆ Finset.Icc 3 ((2 ^ a + 1) * (1 + c)) →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) →
      (2 ^ a + 1) * (1 + c) * (∏ p ∈ S, (1 + p)) =
        (2 * (2 ^ a * c)) * ∏ p ∈ S, p →
      3 ∈ S → (∀ t ∈ S, t ≠ 3 → t % 3 = 1) →
      d ∈ a.primeFactors → ¬ d ^ 2 ∣ a → d < a →
      (∀ k ∈ a.primeFactors, k ≠ d → k % 6 = 1) →
      ∀ p ∈ S, p % 4 = 3 →
        (∃ r ∈ S, p < r ∧ 2 * p ∣ r + 1 ∧ r ∣ 2 ^ a + 1) →
        (1 + p).factorization 2 ≤ V

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R1_H2_R2.H2 := by
  intro h1 h2 h3 c hcOdd hcPow hcCard hc9 hc25
  have hc0 : c ≠ 0 := by omega
  obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hcCard
  have onlyCore {t : ℕ} (ht : t ∈ c.primeFactors) : t = q := by
    simpa only [hq, Finset.mem_singleton] using ht
  have hu (a : ℕ) (ha : 5 ≤ a) :
      (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) =
        (2 ^ a + 1) * (1 + c) := by
    have h :=
      OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R1.u_eq_mul_of_single_pow
        hcOdd hcCard ha
    dsimp only at h
    simpa only [Nat.add_comm 1 (2 ^ a)] using h
  by_cases hc3 : 3 ∣ c
  · obtain ⟨V, hV⟩ := h1 c hcOdd hcPow hcCard hc9 hc25 hc3
    refine ⟨V, fun a S => ?_⟩
    dsimp only
    intro ha5 haOdd hS4 hsub hS heq _ p hp hp4 _ hsucc
    rw [hu a ha5] at hsub heq
    have hSp (t : ℕ) (ht : t ∈ S) := (hS t ht).1
    have h3S : 3 ∉ S := fun h => (hS 3 h).2 (dvd_mul_of_dvd_right hc3 _)
    have hbal := three_balance hc0 hSp heq
    rw [if_neg h3S] at hbal
    have ha3 := exponent_three_lower_bound haOdd
    have hSc := residue_card_le_sum S
    have hbudget :
        a.factorization 3 + 1 + (S.filter fun t => t % 3 = 2).card ≤
          c.factorization 3 := by omega
    have hq3 : q = 3 :=
      (onlyCore (Nat.mem_primeFactors.mpr ⟨by decide, hc3, hc0⟩)).symm
    have hcount : (a.primeFactors.filter fun d => d % 6 = 5).card ≤
        (S.filter fun t => t % 3 = 2).card := by
      apply count_orders
      intro d hd
      obtain ⟨hd, hd5⟩ := Finset.mem_filter.mp hd
      have hdp := (Nat.mem_primeFactors.mp hd).1
      have hdOdd : Odd d := ⟨d / 2, by omega⟩
      obtain ⟨Q, t, _, ht, htmod, _, htd⟩ :=
        quotient_root (m := 1) (d := d) ⟨0, by decide⟩ hdOdd (by omega)
      simp only [one_mul] at htd
      have hta := lift_fermat_root haOdd (Nat.dvd_of_mem_primeFactors hd) htd
      rcases fermat_root_supply hc0 ha5 hSp heq ht hta with htS | htC
      · exact ⟨t, Finset.mem_filter.mpr ⟨htS, htmod⟩, root_order hdp ht (by omega) htd⟩
      · have ht3 := (onlyCore htC).trans hq3
        omega
    exact hV a S ha5 haOdd hS4 hsub hS heq hbudget hcount p hp hp4 hsucc
  · have hcz : c.factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd hc3
    have restrictions (a : ℕ) (S : Finset ℕ) (ha5 : 5 ≤ a) (haOdd : Odd a)
        (hSp : ∀ t ∈ S, t.Prime)
        (heq : (2 ^ a + 1) * (1 + c) * (∏ t ∈ S, (1 + t)) =
          (2 * (2 ^ a * c)) * ∏ t ∈ S, t) :
        c % 3 = 1 ∧ 3 ∈ S ∧ ¬ 3 ∣ a ∧ (∀ t ∈ S, t ≠ 3 → t % 3 = 1) := by
      have hbal := three_balance hc0 hSp heq
      have ha3 := exponent_three_lower_bound haOdd
      have h3S : 3 ∈ S := by
        by_contra hn
        rw [hcz, if_neg hn] at hbal
        omega
      rw [hcz, if_pos h3S] at hbal
      have hcore : (1 + c).factorization 3 = 0 := by omega
      have hncore := three_not_dvd_of_factorization_zero (by positivity) hcore
      have haz : a.factorization 3 = 0 := by omega
      refine ⟨by omega, h3S, three_not_dvd_of_factorization_zero (by omega) haz, ?_⟩
      intro t ht ht3
      have hn0 : ¬ 3 ∣ t := by
        intro h
        rcases (Nat.dvd_prime (hSp t ht)).mp h with h | h
        · omega
        · exact ht3 h.symm
      have hn2 : t % 3 ≠ 2 := by
        intro hm
        have hpos := Finset.card_pos.mpr
          (show (S.filter fun u => u % 3 = 2).Nonempty from
            ⟨t, Finset.mem_filter.mpr ⟨ht, hm⟩⟩)
        have hSc := residue_card_le_sum S
        omega
      omega
    by_cases hcmod : c % 3 = 1
    · classical
      obtain ⟨V2, hV2⟩ := h2 c q hcOdd hcPow hq hc9 hc25 hc3 hcmod
      let d := orderOf (4 : ZMod q)
      let V3 := if hd : q % 3 = 2 ∧ d.Prime ∧ d % 6 = 5 then
        Classical.choose
          (h3 c q d hcOdd hcPow hq hc9 hc25 hc3 hcmod hd.1 hd.2.1 hd.2.2 rfl)
        else 0
      refine ⟨max V2 (max (d + 1) V3), fun a S => ?_⟩
      dsimp only
      intro ha5 haOdd hS4 hsub hS heq hbal2 p hp hp4 _ hsucc
      rw [hu a ha5] at hsub heq
      have hSp (t : ℕ) (ht : t ∈ S) := (hS t ht).1
      obtain ⟨_, h3S, ha3, hSpmod⟩ := restrictions a S ha5 haOdd hSp heq
      have place {m t : ℕ} (hm : m ∣ a) (ht : t.Prime) (htmod : t % 3 = 2)
          (hroot : t ∣ 2 ^ m + 1) : t = q := by
        rcases fermat_root_supply hc0 ha5 hSp heq ht
          (lift_fermat_root haOdd hm hroot) with htS | htC
        · have hmod := hSpmod t htS (by omega)
          omega
        · exact onlyCore htC
      have hdrestrict (k : ℕ) (hk : k ∈ a.primeFactors) (hk5 : k % 6 = 5) :
          q % 3 = 2 ∧ orderOf (4 : ZMod q) = k ∧ ¬ k ^ 2 ∣ a := by
        have hkp := (Nat.mem_primeFactors.mp hk).1
        have hkOdd : Odd k := ⟨k / 2, by omega⟩
        have hkmod : k % 3 = 2 := by omega
        obtain ⟨Q, t, _, ht, htmod, _, htk⟩ :=
          quotient_root (m := 1) (d := k) ⟨0, by decide⟩ hkOdd hkmod
        simp only [one_mul] at htk
        have htq := place (Nat.dvd_of_mem_primeFactors hk) ht htmod htk
        subst t
        refine ⟨htmod, root_order hkp ht (by omega) htk, ?_⟩
        intro hk2
        obtain ⟨Q', t', hQc', ht', htmod', htQ', htk'⟩ :=
          quotient_root (m := k) (d := k) hkOdd hkOdd hkmod
        have htq' := place (show k * k ∣ a by simpa only [pow_two] using hk2)
          ht' htmod' htk'
        subst t'
        have hzQ := (ZMod.natCast_eq_zero_iff Q' q).mpr htQ'
        have hzk : (k : ZMod q) = 0 := (hQc' q htk).symm.trans hzQ
        have hqk := (ZMod.natCast_eq_zero_iff k q).mp hzk
        have hqeq := ((Nat.dvd_prime hkp).mp hqk).resolve_left ht.ne_one
        exact prime_self_not_root hkp (by omega) (by simpa only [hqeq] using htk)
      have hres (k : ℕ) (hk : k ∈ a.primeFactors) : k % 6 = 1 ∨ k % 6 = 5 := by
        have hka := Nat.dvd_of_mem_primeFactors hk
        have hk2 : ¬ 2 ∣ k := by
          intro hk2
          have ha2 := dvd_trans hk2 hka
          obtain ⟨i, hi⟩ := haOdd
          omega
        have hk3 : ¬ 3 ∣ k := fun hk3 => ha3 (dvd_trans hk3 hka)
        omega
      by_cases hex : ∃ k ∈ a.primeFactors, k % 6 = 5
      · obtain ⟨k, hk, hk5⟩ := hex
        obtain ⟨hq2, horder, hkPow⟩ := hdrestrict k hk hk5
        have hdk : d = k := horder
        have hd : q % 3 = 2 ∧ d.Prime ∧ d % 6 = 5 := by
          rw [hdk]
          exact ⟨hq2, (Nat.mem_primeFactors.mp hk).1, hk5⟩
        have hdm : d ∈ a.primeFactors := by rw [hdk]; exact hk
        have hdPow : ¬ d ^ 2 ∣ a := by rw [hdk]; exact hkPow
        have hothers (j : ℕ) (hj : j ∈ a.primeFactors) (hne : j ≠ d) : j % 6 = 1 := by
          refine (hres j hj).resolve_right fun hj5 => ?_
          have hjd : d = j := (hdrestrict j hj hj5).2.1
          exact hne hjd.symm
        by_cases hlt : d < a
        · have hv : (1 + p).factorization 2 ≤ V3 := by
            simp only [V3, dif_pos hd]
            exact (Classical.choose_spec
              (h3 c q d hcOdd hcPow hq hc9 hc25 hc3 hcmod hd.1 hd.2.1 hd.2.2 rfl))
              a S ha5 haOdd hS4 hsub hS heq h3S hSpmod hdm hdPow hlt hothers
              p hp hp4 hsucc
          exact hv.trans ((le_max_right _ _).trans (le_max_right _ _))
        · have hp_sum : (1 + p).factorization 2 ≤ ∑ t ∈ S, (1 + t).factorization 2 :=
            Finset.single_le_sum (fun t _ => Nat.zero_le ((1 + t).factorization 2)) hp
          have hv : (1 + p).factorization 2 ≤ d + 1 := by omega
          exact hv.trans ((le_max_left _ _).trans (le_max_right _ _))
      · have hgood (k : ℕ) (hk : k ∈ a.primeFactors) : k % 6 = 1 :=
          (hres k hk).resolve_right (fun hk5 => hex ⟨k, hk, hk5⟩)
        exact (hV2 a S ha5 haOdd hS4 hsub hS heq h3S hSpmod hgood
          p hp hp4 hsucc).trans (le_max_left _ _)
    · refine ⟨0, fun a S => ?_⟩
      dsimp only
      intro ha5 haOdd _ _ hS heq
      rw [hu a ha5] at heq
      exact (hcmod (restrictions a S ha5 haOdd (fun t ht => (hS t ht).1) heq).1).elim

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R1_H2_R2_H2_R1
