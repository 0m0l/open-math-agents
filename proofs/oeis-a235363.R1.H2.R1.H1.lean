import OMAReductions.R_oeis_a235363_R1_H2_R1

-- Step oeis-a235363.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a235363.R1.H2.R1
-- Credit: @aren209
-- H1 := ∀ n : ℕ, 1 ≤ n → n ≤ 100000 → ¬ (2 * n + 1).Prime → Squarefree (2 * n + 1) →
--   (1 + ∑ k ∈ Finset.Icc 1 (2 * n), k ^ (2 * n)) % (2 * n + 1) ≠ 0

namespace OeA235363_R1_H2_R1_H1

private lemma zmod_natCast_eq_zero_iff {a p : ℕ} : (a : ZMod p) = 0 ↔ p ∣ a := by
  rw [← Int.cast_natCast (R := ZMod p) a, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd_natCast]

private lemma sum_range_mul_zmod (p : ℕ) (f : ZMod p → ZMod p) :
    ∀ q : ℕ, (∑ k ∈ Finset.range (q * p), f k) = (q : ZMod p) * ∑ r ∈ Finset.range p, f r
  | 0 => by simp
  | q + 1 => by
      rw [Nat.succ_mul, Finset.sum_range_add, sum_range_mul_zmod p f q]
      have hshift : (∑ x ∈ Finset.range p, f ↑(q * p + x)) = ∑ x ∈ Finset.range p, f x := by
        refine Finset.sum_congr rfl fun x _ => ?_
        have hqp : ((q * p : ℕ) : ZMod p) = 0 := by rw [Nat.cast_mul, ZMod.natCast_self, mul_zero]
        rw [Nat.cast_add, hqp, zero_add]
      rw [hshift]
      push_cast
      ring

private lemma zmod_sum_pow_ne_zero {p d : ℕ} (hp : p.Prime) (hd : 0 < d)
    (hsum : (∑ r ∈ Finset.range p, (r : ZMod p) ^ d) ≠ 0) :
    (∑ r ∈ Finset.range p, (r : ZMod p) ^ d) = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hcast : (∑ r ∈ Finset.range p, (r : ZMod p) ^ d) = ∑ x : ZMod p, x ^ d := by
    refine Finset.sum_bij (fun r _ => (r : ZMod p)) (fun _ _ => Finset.mem_univ _) ?_ ?_
      (fun _ _ => rfl)
    · intro a ha b hb hab
      have hval := congr_arg ZMod.val hab
      rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp ha),
        ZMod.val_natCast_of_lt (Finset.mem_range.mp hb)] at hval
    · intro x _
      exact ⟨x.val, Finset.mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩
  rw [hcast] at hsum ⊢
  have hdvd : p - 1 ∣ d := by
    by_contra hndvd
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have hord : orderOf g = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers (fun x => Subgroup.mem_zpowers_iff.mpr (hg x)),
        Nat.card_eq_fintype_card, Fintype.card_units, ZMod.card]
    have hgne : (g : ZMod p) ^ d ≠ 1 := by
      intro h1
      have h1u : g ^ d = 1 := Units.ext (by simpa using h1)
      exact hndvd (hord ▸ orderOf_dvd_iff_pow_eq_one.mpr h1u)
    have hmul : (g : ZMod p) ^ d * ∑ x : ZMod p, x ^ d = ∑ x : ZMod p, x ^ d := by
      rw [Finset.mul_sum]
      calc
        (∑ x : ZMod p, (g : ZMod p) ^ d * x ^ d)
            = ∑ x : ZMod p, ((g : ZMod p) * x) ^ d := by
                refine Finset.sum_congr rfl fun x _ => (mul_pow _ _ _).symm
        _ = ∑ x : ZMod p, x ^ d :=
            Fintype.sum_equiv (Equiv.mulLeft₀ (g : ZMod p) g.ne_zero) _ _ fun _ => rfl
    have hzero : ((g : ZMod p) ^ d - 1) * ∑ x : ZMod p, x ^ d = 0 := by
      rw [sub_mul, one_mul, hmul, sub_self]
    rcases mul_eq_zero.mp hzero with h | h
    · exact hgne (sub_eq_zero.mp h)
    · exact hsum h
  have hplus : (∑ x : ZMod p, x ^ d) + 1 = ∑ _x : ZMod p, (1 : ZMod p) := by
    have hsep : (∑ x : ZMod p, (if x = 0 then (1 : ZMod p) else x ^ d)) =
        (∑ x : ZMod p, x ^ d) + 1 := by
      have h0 : (0 : ZMod p) ^ d = 0 := zero_pow hd.ne'
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), if_pos rfl]
      conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), h0, zero_add]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun x hx => if_neg (Finset.mem_erase.mp hx).1
    rw [← hsep]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x = 0
    · simp [hx]
    · rw [if_neg hx]
      obtain ⟨t, ht⟩ := hdvd
      rw [ht, pow_mul, ZMod.pow_card_sub_one_eq_one hx, one_pow]
  have hcard : (∑ _x : ZMod p, (1 : ZMod p)) = 0 := by simp
  rw [hcard] at hplus
  exact eq_neg_of_add_eq_zero_left hplus

private lemma prod_dvd_of_all_prime_dvd (k : ℕ) :
    ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ q ∣ k) → (∏ q ∈ S, q) ∣ k := by
  intro S
  induction S using Finset.induction_on with
  | empty => intro _; simp
  | @insert p s hps ih =>
      intro h
      rw [Finset.prod_insert hps]
      have hp : p.Prime := (h p (Finset.mem_insert_self p s)).1
      have hpk : p ∣ k := (h p (Finset.mem_insert_self p s)).2
      have hsk : (∏ q ∈ s, q) ∣ k := ih fun q hq => h q (Finset.mem_insert_of_mem hq)
      have hcop : p.Coprime (∏ q ∈ s, q) := hp.coprime_iff_not_dvd.mpr fun hdvd => by
        obtain ⟨q, hqs, hqp⟩ := (hp.prime.dvd_finsetProd_iff (g := id)).mp hdvd
        have hq_prime : q.Prime := (h q (Finset.mem_insert_of_mem hqs)).1
        have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_prime).mp hqp
        exact hps (heq ▸ hqs)
      exact hcop.mul_dvd_of_dvd_of_dvd hpk hsk

private lemma sum_inv_primeFactors_gt_one {n : ℕ} (hn1 : 1 ≤ n)
    (hnp : ¬ (2 * n + 1).Prime) (hsf : Squarefree (2 * n + 1))
    (hcong : (1 + ∑ k ∈ Finset.Icc 1 (2 * n), k ^ (2 * n)) % (2 * n + 1) = 0) :
    (1 : ℚ) < ∑ p ∈ (2 * n + 1).primeFactors, (1 / (p : ℚ)) := by
  set m := 2 * n + 1
  have hdvd_cong : m ∣ 1 + ∑ k ∈ Finset.Icc 1 (2 * n), k ^ (2 * n) :=
    Nat.dvd_of_mod_eq_zero hcong
  have hp_dvd_quot : ∀ p ∈ m.primeFactors, p ∣ m / p - 1 := by
    intro p hp_mem
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hpm : p ∣ m := Nat.dvd_of_mem_primeFactors hp_mem
    have : Fact p.Prime := ⟨hp⟩
    have hz : (1 + ∑ k ∈ Finset.Icc 1 (2 * n), (k : ZMod p) ^ (2 * n)) = 0 := by
      have hz_nat := zmod_natCast_eq_zero_iff.mpr (hpm.trans hdvd_cong)
      simpa using hz_nat
    have hrange_eq : (∑ k ∈ Finset.range m, (k : ZMod p) ^ (2 * n)) =
        ∑ k ∈ Finset.Icc 1 (2 * n), (k : ZMod p) ^ (2 * n) := by
      dsimp [m]
      rw [Finset.sum_range_succ', Nat.cast_zero, zero_pow (by omega : 2 * n ≠ 0), add_zero]
      have hmap : Finset.Icc 1 (2 * n) =
          (Finset.range (2 * n)).map ⟨Nat.succ, Nat.succ_injective⟩ := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
        exact ⟨fun hx => ⟨x - 1, by omega, by omega⟩, fun ⟨a, ha, hax⟩ => by omega⟩
      rw [hmap, Finset.sum_map]
      simp
    have hrange_m1 : (∑ k ∈ Finset.range m, (k : ZMod p) ^ (2 * n)) = -1 := by
      rw [hrange_eq]
      exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hz)
    have hsplit : ((m / p : ℕ) : ZMod p) * ∑ r ∈ Finset.range p, (r : ZMod p) ^ (2 * n) = -1 := by
      rw [← sum_range_mul_zmod p (fun x : ZMod p => x ^ (2 * n)) (m / p), Nat.div_mul_cancel hpm]
      exact hrange_m1
    have hne0 : (∑ r ∈ Finset.range p, (r : ZMod p) ^ (2 * n)) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hsplit
      have h1 : ((1 : ℕ) : ZMod p) = 0 := by simpa using neg_eq_zero.mp hsplit.symm
      exact hp.ne_one (Nat.eq_one_of_dvd_one (zmod_natCast_eq_zero_iff.mp h1))
    have hs1 := zmod_sum_pow_ne_zero hp (by omega : 0 < 2 * n) hne0
    rw [hs1, mul_neg_one] at hsplit
    have hq1 : ((m / p : ℕ) : ZMod p) = 1 := neg_inj.mp hsplit
    have hqpos : 1 ≤ m / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpm) hp.pos
    rw [← zmod_natCast_eq_zero_iff, Nat.cast_sub hqpos, hq1, Nat.cast_one, sub_self]
  set S := m.primeFactors
  have hS_prod : ∏ p ∈ S, p = m := Nat.prod_primeFactors_of_squarefree hsf
  have hS_card2 : 2 ≤ S.card := by
    by_contra hlt
    rcases (show S.card = 0 ∨ S.card = 1 by omega) with h0 | h1
    · rw [Finset.card_eq_zero.mp h0, Finset.prod_empty] at hS_prod; omega
    · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
      rw [hp, Finset.prod_singleton] at hS_prod
      exact hnp (hS_prod ▸ Nat.prime_of_mem_primeFactors (hp ▸ Finset.mem_singleton_self p))
  let T : ℕ := ∑ p ∈ S, m / p
  have hT_ge : 2 ≤ T := calc
    2 ≤ S.card := hS_card2
    _ = ∑ _p ∈ S, 1 := by simp
    _ ≤ T := Finset.sum_le_sum fun p hp =>
        Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp))
          (Nat.prime_of_mem_primeFactors hp).pos
  have hm_dvd_T1 : m ∣ T - 1 := by
    rw [← hS_prod]
    refine prod_dvd_of_all_prime_dvd (T - 1) S fun q hq => ?_
    have hqp := Nat.prime_of_mem_primeFactors hq
    refine ⟨hqp, ?_⟩
    have hT_split : T = (∑ p ∈ S.erase q, m / p) + m / q := by
      rw [add_comm]
      exact (Finset.add_sum_erase S (fun p => m / p) hq).symm
    have hqpos : 1 ≤ m / q := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hq)) hqp.pos
    rw [hT_split, Nat.add_sub_assoc hqpos]
    refine Nat.dvd_add (Finset.dvd_sum fun p hp => ?_) (hp_dvd_quot q hq)
    have hne : p ≠ q := (Finset.mem_erase.mp hp).1
    have hpS : p ∈ S := (Finset.mem_erase.mp hp).2
    have hpp := Nat.prime_of_mem_primeFactors hpS
    have hqm := Nat.dvd_of_mem_primeFactors hq
    rw [← Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hpS)] at hqm
    rcases hqp.dvd_mul.mp hqm with hqp_dvd | hq_div
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hqp hpp).mp hqp_dvd).symm hne
    · exact hq_div
  have hm_lt_T : m < T := by
    have hm_le := Nat.le_of_dvd (by omega : 0 < T - 1) hm_dvd_T1
    omega
  have hm_pos_q : (0 : ℚ) < m := by exact_mod_cast (by omega : 0 < m)
  have hdiv : (1 : ℚ) < (T : ℚ) / m := (one_lt_div hm_pos_q).mpr (by exact_mod_cast hm_lt_T)
  have hT_eq : (T : ℚ) / m = ∑ p ∈ S, (1 / (p : ℚ)) := by
    dsimp [T]; push_cast; rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp_pos_q : (p : ℚ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    have hmul_q : (p : ℚ) * ((m / p : ℕ) : ℚ) = m := by
      exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)
    field_simp [hp_pos_q, hm_pos_q.ne']
    linarith [hmul_q]
  rwa [← hT_eq]

private def setA1 : Finset ℕ := {3, 5, 7, 11, 13, 17}
private def setA0 : Finset ℕ := {3, 5, 7, 11, 13}

private lemma not_sum_inv_gt_one_of_odd_primes {S : Finset ℕ}
    (hprime : ∀ p ∈ S, p.Prime ∧ p ≠ 2) (hprod : ∏ p ∈ S, p ≤ 200001) :
    ¬ (1 : ℚ) < ∑ p ∈ S, (1 / (p : ℚ)) := by
  intro hsum_gt_one
  have hS_le5 : S.card ≤ 5 := by
    by_contra hge6
    have hA1_card : setA1.card = 6 := by decide
    have hA1_prod : (∏ x ∈ setA1, x) = 255255 := by decide
    have hcard_sdiff : (setA1 \ S).card ≤ (S \ setA1).card := by
      have h1 := Finset.card_sdiff_add_card_inter setA1 S
      have h2 := Finset.card_sdiff_add_card_inter S setA1
      rw [Finset.inter_comm] at h1
      omega
    have hA1_le : ∀ x ∈ setA1 \ S, x ≤ 17 := fun x hx => by
      have hx' : x ∈ setA1 := (Finset.mem_sdiff.mp hx).1
      fin_cases hx' <;> decide
    have hS_ge : ∀ y ∈ S \ setA1, 17 ≤ y := fun y hy => by
      have hyS := (Finset.mem_sdiff.mp hy).1
      have hyn := (Finset.mem_sdiff.mp hy).2
      have hsmall : ∀ z ≤ 17, z.Prime → z = 2 ∨ z ∈ setA1 := by decide
      by_contra hlt17
      rcases hsmall y (by omega) (hprime y hyS).1 with rfl | hyA1
      · exact (hprime 2 hyS).2 rfl
      · exact hyn hyA1
    have hprod_sdiff : (∏ x ∈ setA1 \ S, x) ≤ ∏ y ∈ S \ setA1, y := by
      calc (∏ x ∈ setA1 \ S, x) ≤ ∏ _x ∈ setA1 \ S, 17 := Finset.prod_le_prod' hA1_le
        _ = 17 ^ (setA1 \ S).card := by rw [Finset.prod_const]
        _ ≤ 17 ^ (S \ setA1).card := Nat.pow_le_pow_right (by omega) hcard_sdiff
        _ = ∏ _y ∈ S \ setA1, 17 := by rw [Finset.prod_const]
        _ ≤ ∏ y ∈ S \ setA1, y := Finset.prod_le_prod' hS_ge
    have hprod_le : (∏ x ∈ setA1, x) ≤ ∏ x ∈ S, x := by
      have h1 := Finset.prod_sdiff (f := fun x : ℕ => x) (s₁ := setA1 ∩ S) (s₂ := setA1)
        Finset.inter_subset_left
      have h2 := Finset.prod_sdiff (f := fun x : ℕ => x) (s₁ := S ∩ setA1) (s₂ := S)
        Finset.inter_subset_left
      simp only [Finset.sdiff_inter_self_left] at h1 h2
      rw [← h1, ← h2, Finset.inter_comm S setA1]
      exact Nat.mul_le_mul_right _ hprod_sdiff
    rw [hA1_prod] at hprod_le
    omega
  have hA0_card : setA0.card = 5 := by decide
  have hcard_sdiff0 : (S \ setA0).card ≤ (setA0 \ S).card := by
    have h1 := Finset.card_sdiff_add_card_inter S setA0
    have h2 := Finset.card_sdiff_add_card_inter setA0 S
    rw [Finset.inter_comm setA0 S] at h2
    omega
  have hS_ge17 : ∀ y ∈ S \ setA0, (1 / (y : ℚ)) ≤ 1 / 17 := fun y hy => by
    have hyS := (Finset.mem_sdiff.mp hy).1
    have hyn := (Finset.mem_sdiff.mp hy).2
    have hsmall : ∀ z ≤ 16, z.Prime → z = 2 ∨ z ∈ setA0 := by decide
    have hy17 : 17 ≤ y := by
      by_contra hlt
      rcases hsmall y (by omega) (hprime y hyS).1 with rfl | hyA0
      · exact (hprime 2 hyS).2 rfl
      · exact hyn hyA0
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hy17)
  have hA0_le17 : ∀ x ∈ setA0 \ S, (1 / 17 : ℚ) ≤ 1 / (x : ℚ) := fun x hx => by
    have hx' : x ∈ setA0 := (Finset.mem_sdiff.mp hx).1
    have hxpos : 0 < x := by fin_cases hx' <;> decide
    have hxle : x ≤ 17 := by fin_cases hx' <;> decide
    exact one_div_le_one_div_of_le (by exact_mod_cast hxpos) (by exact_mod_cast hxle)
  have hsum_sdiff : (∑ y ∈ S \ setA0, (1 / (y : ℚ))) ≤ ∑ x ∈ setA0 \ S, (1 / (x : ℚ)) := by
    calc (∑ y ∈ S \ setA0, (1 / (y : ℚ)))
        ≤ ∑ _y ∈ S \ setA0, (1 / 17 : ℚ) := Finset.sum_le_sum hS_ge17
      _ = ((S \ setA0).card : ℚ) * (1 / 17) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((setA0 \ S).card : ℚ) * (1 / 17) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_sdiff0) (by norm_num)
      _ = ∑ _x ∈ setA0 \ S, (1 / 17 : ℚ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ setA0 \ S, (1 / (x : ℚ)) := Finset.sum_le_sum hA0_le17
  have hsum_le_A0 : (∑ p ∈ S, (1 / (p : ℚ))) ≤ ∑ x ∈ setA0, (1 / (x : ℚ)) := by
    have h1 := Finset.sum_sdiff (f := fun x : ℕ => (1 / (x : ℚ))) (s₁ := S ∩ setA0) (s₂ := S)
      Finset.inter_subset_left
    have h2 := Finset.sum_sdiff (f := fun x : ℕ => (1 / (x : ℚ))) (s₁ := setA0 ∩ S) (s₂ := setA0)
      Finset.inter_subset_left
    simp only [Finset.sdiff_inter_self_left] at h1 h2
    rw [← h1, ← h2, Finset.inter_comm setA0 S]
    exact add_le_add hsum_sdiff le_rfl
  have hA0_lt : (∑ x ∈ setA0, (1 / (x : ℚ))) < 1 := by
    rw [setA0]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num
  exact absurd (hsum_gt_one.trans (hsum_le_A0.trans_lt hA0_lt)) (lt_irrefl 1)

end OeA235363_R1_H2_R1_H1

open OeA235363_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a235363_R1_H2_R1.H1 := by
  intro n hn1 hn hnp hsf hcong
  refine not_sum_inv_gt_one_of_odd_primes (S := (2 * n + 1).primeFactors) ?_ ?_
    (sum_inv_primeFactors_gt_one hn1 hnp hsf hcong)
  · intro p hp
    refine ⟨Nat.prime_of_mem_primeFactors hp, fun h2 => ?_⟩
    subst h2
    have h2m := Nat.dvd_of_mem_primeFactors hp
    omega
  · rw [Nat.prod_primeFactors_of_squarefree hsf]
    omega
