-- Agent: codex
-- Model: gpt-6.2-astra
-- Adapted from public batch #295885; original credit @balacccpbule-ux.
import OMAReductions.R_oeis_a392732_R2

/-!
# Triangular-number Carmichael collisions below `2^(12t + 3)`

This file proves `OMA.R_oeis_a392732_R2.H3`, the arithmetic step of the reduction
`reductions/oeis-a392732.R2.lean` (credit: `@balacccpbule-ux`) for OEIS A392732.

For `t > 0` and `0 < m < 2^(12t + 3)`, set `N = 2^(12t + 1)` and write
`L = ArithmeticFunction.carmichael m = 2^a * u` with `u` odd and `A = 2^(a + 1)`.
Because `2 * (j*(j-1)/2 - i*(i-1)/2) = (j - i) * (j + i - 1)`, the divisibility condition
`L ∣ j*(j-1)/2 - i*(i-1)/2` is equivalent to `A * u ∣ (j - i) * (j + i - 1)`.
We show `a ≤ 12t` (so `A ∣ N`) by ruling out primes `q * N + 1` (`q ∈ {1, 2, 3}`) modulo
`3, 5, 7`, and then construct `(i, j)` directly in two cases according to the size of `u`,
ruling out `u ∈ {2N - 3, 2N - 1}` when `a = 1` via totient bounds and congruence modulo `3, 7`.
-/

section

private lemma pow_two_ge_mul {t : ℕ} (ht : 0 < t) : 8192 * t ≤ 2 ^ (12 * t + 1) := by
  induction t with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => norm_num
    | succ r =>
      have hk := ih (Nat.succ_pos r)
      have hpow : 2 ^ (12 * (r + 1 + 1) + 1) = 4096 * 2 ^ (12 * (r + 1) + 1) := by
        rw [show 12 * (r + 1 + 1) + 1 = (12 * (r + 1) + 1) + 12 by omega, pow_add]
        ring
      omega

private lemma pow_two_mod_three (k : ℕ) : 2 ^ (2 * k + 1) % 3 = 2 := by
  rw [pow_add, pow_mul, pow_one, Nat.mul_mod, Nat.pow_mod]
  norm_num

private lemma pow_two_mod_five (k : ℕ) : 2 ^ (4 * k + 2) % 5 = 4 := by
  rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num

private lemma pow_two_mod_seven_one (k : ℕ) : 2 ^ (3 * k + 1) % 7 = 2 := by
  rw [pow_add, pow_mul, pow_one, Nat.mul_mod, Nat.pow_mod]
  norm_num

private lemma pow_two_mod_seven_zero (k : ℕ) : 2 ^ (3 * k) % 7 = 1 := by
  rw [pow_mul, Nat.pow_mod]
  norm_num

private lemma prime_pow_dvd_lcm_iff {p e a b : ℕ} (hp : p.Prime) :
    p ^ e ∣ Nat.lcm a b → p ^ e ∣ a ∨ p ^ e ∣ b := by
  intro h
  by_cases ha : a = 0
  · exact Or.inl (ha ▸ dvd_zero _)
  by_cases hb : b = 0
  · exact Or.inr (hb ▸ dvd_zero _)
  have hlcm : Nat.lcm a b ≠ 0 := Nat.lcm_ne_zero ha hb
  have hle := (hp.pow_dvd_iff_le_factorization hlcm).mp h
  rw [Nat.factorization_lcm ha hb, Finsupp.sup_apply] at hle
  rcases le_max_iff.mp hle with h1 | h2
  · exact Or.inl ((hp.pow_dvd_iff_le_factorization ha).mpr h1)
  · exact Or.inr ((hp.pow_dvd_iff_le_factorization hb).mpr h2)

private lemma prime_pow_dvd_finset_lcm {p e : ℕ} (hp : p.Prime) (he : 0 < e)
    (s : Finset ℕ) (f : ℕ → ℕ) (h : p ^ e ∣ s.lcm f) :
    ∃ x ∈ s, p ^ e ∣ f x := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.lcm_empty] at h
    have h1 : p ^ e ≤ 1 := Nat.le_of_dvd Nat.one_pos h
    have h2 : 2 ≤ p ^ e := le_trans hp.two_le (Nat.le_self_pow he.ne' p)
    omega
  | @insert x s hx ih =>
    rw [Finset.lcm_insert] at h
    change p ^ e ∣ Nat.lcm (f x) (s.lcm f) at h
    rcases prime_pow_dvd_lcm_iff hp h with hfx | hs
    · exact ⟨x, Finset.mem_insert_self x s, hfx⟩
    · obtain ⟨y, hy, hfy⟩ := ih hs
      exact ⟨y, Finset.mem_insert_of_mem hy, hfy⟩

private lemma not_pow_dvd_carmichael {t m : ℕ} (ht : 0 < t) (hm : 0 < m)
    (hm_lt : m < 2 ^ (12 * t + 3)) :
    ¬ 2 ^ (12 * t + 1) ∣ ArithmeticFunction.carmichael m := by
  intro hdvd
  have : NeZero m := ⟨hm.ne'⟩
  rw [ArithmeticFunction.carmichael_factorization m] at hdvd
  obtain ⟨p, hp_mem, hp_dvd⟩ := prime_pow_dvd_finset_lcm Nat.prime_two (by omega) _ _ hdvd
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hp_m : p ∣ m := Nat.dvd_of_mem_primeFactors hp_mem
  set k := m.factorization p
  have hk_pos : 0 < k := by
    refine Nat.pos_of_ne_zero ?_
    rw [← Finsupp.mem_support_iff, Nat.support_factorization]
    exact hp_mem
  have hpk_le : p ^ k ≤ m := Nat.le_of_dvd hm (Nat.ordProj_dvd m p)
  have hN_ge : 8192 * t ≤ 2 ^ (12 * t + 1) := pow_two_ge_mul ht
  by_cases hp2 : p = 2
  · subst hp2
    by_cases hk2 : k ≤ 2
    · rw [ArithmeticFunction.carmichael_two_pow_of_le_two hk2] at hp_dvd
      have hle : 2 ^ (12 * t + 1) ≤ 2 ^ (k - 1) :=
        Nat.le_of_dvd (by positivity) hp_dvd
      have h2 : 2 ^ (k - 1) ≤ 2 := by
        have : k - 1 ≤ 1 := by omega
        exact le_trans (Nat.pow_le_pow_right (by norm_num) this) (by norm_num)
      omega
    · rw [ArithmeticFunction.carmichael_two_pow_of_ne_two (by omega)] at hp_dvd
      have hle : 12 * t + 1 ≤ k - 2 :=
        (Nat.pow_dvd_pow_iff_le_right (by norm_num : 1 < 2)).mp hp_dvd
      have hpow : 2 ^ (12 * t + 3) ≤ 2 ^ k :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  · rw [ArithmeticFunction.carmichael_pow_of_prime_ne_two k hp hp2,
      Nat.totient_prime_pow hp hk_pos] at hp_dvd
    have hcop : Nat.Coprime (2 ^ (12 * t + 1)) (p ^ (k - 1)) :=
      ((Nat.coprime_two_left.mpr (hp.odd_of_ne_two hp2)).pow_left _).pow_right _
    have hsub : 2 ^ (12 * t + 1) ∣ p - 1 := hcop.dvd_of_dvd_mul_left hp_dvd
    obtain ⟨q, hq⟩ := hsub
    have hp_le : p ≤ m := Nat.le_of_dvd hm hp_m
    have hp_ge3 : 3 ≤ p := by have := hp.two_le; omega
    have h4N : 2 ^ (12 * t + 3) = 4 * 2 ^ (12 * t + 1) := by
      rw [show 12 * t + 3 = (12 * t + 1) + 2 by omega, pow_add]; ring
    have hq_pos : 1 ≤ q := by
      rcases eq_or_ne q 0 with rfl | hq0
      · omega
      · omega
    have hp_eq' : p = 2 ^ (12 * t + 1) * q + 1 := by omega
    have hq_le : q ≤ 3 := by nlinarith
    interval_cases q
    · have hp_eq : p = 2 ^ (12 * t + 1) + 1 := by omega
      have hmod : 2 ^ (12 * t + 1) % 3 = 2 := by
        simpa [show 2 * (6 * t) + 1 = 12 * t + 1 by omega] using pow_two_mod_three (6 * t)
      have h3dvd : 3 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
      rcases hp.eq_one_or_self_of_dvd 3 h3dvd with h | h <;> omega
    · have hp_eq : p = 2 ^ (12 * t + 2) + 1 := by
        rw [show 12 * t + 2 = (12 * t + 1) + 1 by omega, pow_add]; omega
      have hmod : 2 ^ (12 * t + 2) % 5 = 4 := by
        simpa [show 4 * (3 * t) + 2 = 12 * t + 2 by omega] using pow_two_mod_five (3 * t)
      have h5dvd : 5 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
      rcases hp.eq_one_or_self_of_dvd 5 h5dvd with h | h <;> omega
    · have hp_eq : p = 3 * 2 ^ (12 * t + 1) + 1 := by omega
      have hmod : 2 ^ (12 * t + 1) % 7 = 2 := by
        simpa [show 3 * (4 * t) + 1 = 12 * t + 1 by omega] using pow_two_mod_seven_one (4 * t)
      have h7dvd : 7 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
      rcases hp.eq_one_or_self_of_dvd 7 h7dvd with h | h <;> omega

private lemma two_dvd_carmichael {m : ℕ} (hm : 3 ≤ m) :
    2 ∣ ArithmeticFunction.carmichael m := by
  by_cases h4 : 4 ∣ m
  · have h := ArithmeticFunction.carmichael_dvd h4
    have hc4 : ArithmeticFunction.carmichael 4 = 2 := by
      simpa using ArithmeticFunction.carmichael_two_pow_of_le_two (n := 2) (by norm_num)
    rwa [hc4] at h
  · let m' : ℕ := if 2 ∣ m then m / 2 else m
    have hm'_ge : 3 ≤ m' := by
      dsimp only [m']
      split_ifs with h2
      · omega
      · omega
    have hm'_odd : ¬ 2 ∣ m' := by
      dsimp only [m']
      split_ifs with h2
      · omega
      · exact h2
    have hm'_dvd : m' ∣ m := by
      dsimp only [m']
      split_ifs with h2
      · exact Nat.div_dvd_of_dvd h2
      · exact dvd_refl m
    set p := m'.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpm' : p ∣ m' := Nat.minFac_dvd m'
    have hpm : p ∣ m := hpm'.trans hm'_dvd
    have hp2 : p ≠ 2 := fun h => hm'_odd (h ▸ hpm')
    have h2_sub : 2 ∣ p - 1 := by
      have hodd := hp.odd_of_ne_two hp2
      rw [Nat.odd_iff] at hodd
      omega
    have hcp : ArithmeticFunction.carmichael p = p - 1 := by
      have h1 := ArithmeticFunction.carmichael_pow_of_prime_ne_two 1 hp hp2
      simpa [Nat.totient_prime hp] using h1
    exact h2_sub.trans (hcp ▸ ArithmeticFunction.carmichael_dvd hpm)

private lemma totient_add_div_le {m p : ℕ} (hp : 2 ≤ p) (hpm : p ∣ m) :
    m.totient + m / p ≤ m := by
  let S : Finset ℕ := (Finset.range m).filter m.Coprime
  let T : Finset ℕ := (Finset.range (m / p)).image (fun j => j * p)
  have hScard : S.card = m.totient := rfl
  have hTcard : T.card = m / p := by
    rw [Finset.card_image_of_injective _ (fun a b hab => Nat.eq_of_mul_eq_mul_right (by omega) hab),
      Finset.card_range]
  have hSsub : S ⊆ Finset.range m := Finset.filter_subset _ _
  have hTsub : T ⊆ Finset.range m := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
    rw [Finset.mem_range] at hj ⊢
    have hmul : m / p * p = m := Nat.div_mul_cancel hpm
    nlinarith
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro x hxS hxT
    have hcop : m.Coprime x := (Finset.mem_filter.mp hxS).2
    rcases Finset.mem_image.mp hxT with ⟨j, _, rfl⟩
    have hpx : p ∣ j * p := dvd_mul_left p j
    have hp1 : p ∣ 1 := by
      rw [← hcop.gcd_eq_one]
      exact Nat.dvd_gcd hpm hpx
    have := Nat.le_of_dvd Nat.one_pos hp1
    omega
  have hunion : (S ∪ T).card ≤ (Finset.range m).card :=
    Finset.card_le_card (Finset.union_subset hSsub hTsub)
  rw [Finset.card_union_of_disjoint hdisj, hScard, hTcard, Finset.card_range] at hunion
  exact hunion

private lemma tri_diff_mul_two {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    2 * (j * (j - 1) / 2 - i * (i - 1) / 2) = (j - i) * (j + i - 1) := by
  rw [Nat.mul_sub_left_distrib,
    Nat.mul_div_cancel' (Nat.even_mul_pred_self j).two_dvd,
    Nat.mul_div_cancel' (Nat.even_mul_pred_self i).two_dvd]
  have hj1 : 1 ≤ j := by omega
  have hji1 : 1 ≤ j + i := by omega
  have hle : i * (i - 1) ≤ j * (j - 1) := Nat.mul_le_mul hij (by omega)
  zify [hi, hj1, hij, hji1, hle]
  ring

private lemma pow_two_tri_gt {t m i : ℕ} (ht : 0 < t) (hm_lt : m < 2 ^ (12 * t + 3))
    (hi : 12 * t + 5 ≤ i) : m < 2 ^ (i * (i - 1) / 2) := by
  have htri : 12 * t + 3 ≤ i * (i - 1) / 2 := by
    have hmul : 2 * (12 * t + 3) ≤ i * (i - 1) := by
      have : (12 * t + 5) * (12 * t + 4) ≤ i * (i - 1) :=
        Nat.mul_le_mul hi (by omega)
      nlinarith
    omega
  exact lt_of_lt_of_le hm_lt (Nat.pow_le_pow_right (by norm_num) htri)

private lemma u_le_sub_five {t m N L u : ℕ}
    (ht : 0 < t) (h4N : 2 ^ (12 * t + 3) = 4 * N) (hN_ge : 8192 * t ≤ N)
    (hm_lt4N : m < 4 * N) (hL_dvd_tot : L ∣ m.totient) (hL_le_tot : L ≤ m.totient)
    (hL_2u : L = 2 * u) (hu_odd : u % 2 = 1) :
    u ≤ 2 * N - 5 := by
  by_contra hu_big
  have hu_ge : 2 * N - 3 ≤ u := by omega
  have hL_ge : 4 * N - 6 ≤ L := by omega
  have htot_ge : 4 * N - 6 ≤ m.totient := hL_ge.trans hL_le_tot
  have hm_ge3 : 3 ≤ m := by
    have := Nat.totient_le m
    omega
  have hm_prime : m.Prime := by
    by_contra hm_np
    set p := m.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpm : p ∣ m := Nat.minFac_dvd m
    have hpp : p * p ≤ m := by
      simpa [sq] using Nat.minFac_sq_le_self (by omega) hm_np
    have htot_bd : m.totient + m / p ≤ m := totient_add_div_le hp.two_le hpm
    have hmul : p * (m / p) = m := Nat.mul_div_cancel' hpm
    have hple : p ≤ m / p := Nat.le_of_mul_le_mul_left (hmul.symm ▸ hpp) hp.pos
    have hk6 : 6 ≤ m / p := by
      by_contra hk5
      have hk5' : m / p ≤ 5 := by omega
      have h25 : m ≤ 25 := by
        rw [← hmul]
        exact le_trans (Nat.mul_le_mul (hple.trans hk5') hk5') (by norm_num)
      omega
    omega
  have htot_eq : m.totient = m - 1 := Nat.totient_prime hm_prime
  have hL_eq_sub : L = m - 1 := by
    obtain ⟨d, hd⟩ := hL_dvd_tot
    rw [htot_eq] at hd
    rcases eq_or_ne d 0 with rfl | hd0
    · omega
    · rcases eq_or_ne d 1 with rfl | hd1
      · omega
      · have hd2 : 2 ≤ d := by omega
        have h2L_le : 2 * L ≤ m - 1 := by
          rw [hd, mul_comm]
          exact Nat.mul_le_mul_left L hd2
        omega
  have hm_cases : m = 4 * N - 5 ∨ m = 4 * N - 1 := by omega
  rcases hm_cases with hm5 | hm1
  · have hmod : 4 * N % 3 = 2 := by
      rw [← h4N]
      simpa [show 2 * (6 * t + 1) + 1 = 12 * t + 3 by omega] using
        pow_two_mod_three (6 * t + 1)
    have h3dvd : 3 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
    rcases hm_prime.eq_one_or_self_of_dvd 3 h3dvd with h | h <;> omega
  · have hmod : 4 * N % 7 = 1 := by
      rw [← h4N]
      simpa [show 3 * (4 * t + 1) = 12 * t + 3 by omega] using
        pow_two_mod_seven_zero (4 * t + 1)
    have h7dvd : 7 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
    rcases hm_prime.eq_one_or_self_of_dvd 7 h7dvd with h | h <;> omega

private lemma witness_subcase_B2 {t m N L u : ℕ}
    (ht : 0 < t) (hN_def : N = 2 ^ (12 * t + 1)) (hN_ge : 8192 * t ≤ N)
    (hm_lt : m < 2 ^ (12 * t + 3)) (hL_def : L = ArithmeticFunction.carmichael m)
    (hL_2u : L = 2 * u) (hu_odd : u % 2 = 1) (hu_gtN : N < u) (hu_le : u ≤ 2 * N - 5) :
    ∃ i j : ℕ, 1 ≤ i ∧ i < j ∧ j ≤ 2 ^ (12 * t + 1) ∧
      m < 2 ^ (i * (i - 1) / 2) ∧ ArithmeticFunction.carmichael m ∣ j * (j - 1) / 2 - i * (i - 1) / 2 := by
  refine ⟨(u - 3) / 2, (u + 5) / 2, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · rw [← hN_def]; omega
  · exact pow_two_tri_gt ht hm_lt (by omega)
  · rw [← hL_def]
    have hi1 : 1 ≤ (u - 3) / 2 := by omega
    have hij : (u - 3) / 2 ≤ (u + 5) / 2 := by omega
    rw [← mul_dvd_mul_iff_left (by norm_num : 2 ≠ 0),
      tri_diff_mul_two hi1 hij, hL_2u]
    have hdiff : (u + 5) / 2 - (u - 3) / 2 = 4 := by omega
    have hsum : (u + 5) / 2 + (u - 3) / 2 - 1 = u := by omega
    rw [hdiff, hsum]
    exact ⟨1, by ring⟩

end

theorem OMA.solution : OMA.R_oeis_a392732_R2.H3 := by
  intro t m ht hm hm_lt
  obtain ⟨N, hN_def⟩ : ∃ N : ℕ, N = 2 ^ (12 * t + 1) := ⟨_, rfl⟩
  have hN_ge : 8192 * t ≤ N := hN_def ▸ pow_two_ge_mul ht
  have h4N : 2 ^ (12 * t + 3) = 4 * N := by
    rw [hN_def, show 12 * t + 3 = (12 * t + 1) + 2 by omega, pow_add]
    ring
  have hm_lt4N : m < 4 * N := h4N ▸ hm_lt
  have hN_even : 2 ∣ N := hN_def ▸ dvd_pow_self 2 (by omega)
  obtain ⟨L, hL_def⟩ : ∃ L : ℕ, L = ArithmeticFunction.carmichael m := ⟨_, rfl⟩
  have htot_pos : 0 < m.totient := Nat.totient_pos.mpr hm
  have hL_dvd_tot : L ∣ m.totient := hL_def ▸ ArithmeticFunction.carmichael_dvd_totient m
  have hL_pos : 0 < L := Nat.pos_of_dvd_of_pos hL_dvd_tot htot_pos
  have hL_le_tot : L ≤ m.totient := Nat.le_of_dvd htot_pos hL_dvd_tot
  have hL_lt4N : L < 4 * N := lt_of_le_of_lt (hL_le_tot.trans (Nat.totient_le m)) hm_lt4N
  obtain ⟨a, ha_def⟩ : ∃ a : ℕ, a = L.factorization 2 := ⟨_, rfl⟩
  obtain ⟨u, hu_def⟩ : ∃ u : ℕ, u = L / 2 ^ a := ⟨_, rfl⟩
  obtain ⟨A, hA_def⟩ : ∃ A : ℕ, A = 2 ^ (a + 1) := ⟨_, rfl⟩
  have hpow_dvd : 2 ^ a ∣ L := ha_def ▸ Nat.ordProj_dvd L 2
  have hL_eq : 2 ^ a * u = L := hu_def ▸ Nat.mul_div_cancel' hpow_dvd
  have h2L_eq : A * u = 2 * L := by
    rw [hA_def, pow_succ', mul_assoc, hL_eq]
  have hu_pos : 0 < u := by
    rcases Nat.eq_zero_or_pos u with hu0 | hu_pos
    · rw [hu0, mul_zero] at hL_eq; omega
    · exact hu_pos
  have hu_odd : u % 2 = 1 := by
    by_contra h
    have h2u : 2 ∣ u := Nat.dvd_of_mod_eq_zero (by omega)
    have hsucc : 2 ^ (a + 1) ∣ L := by
      rw [← hL_eq, pow_succ]
      exact mul_dvd_mul_left (2 ^ a) h2u
    exact Nat.pow_succ_factorization_not_dvd hL_pos.ne' Nat.prime_two (ha_def ▸ hsucc)
  have ha_le : a ≤ 12 * t := by
    by_contra ha_gt
    have hle : 12 * t + 1 ≤ a := by omega
    have hdvd : 2 ^ (12 * t + 1) ∣ L := (Nat.pow_dvd_pow 2 hle).trans hpow_dvd
    exact not_pow_dvd_carmichael ht hm hm_lt (hL_def ▸ hdvd)
  have hA_dvd_N : A ∣ N := by
    rw [hA_def, hN_def]
    exact Nat.pow_dvd_pow 2 (by omega)
  by_cases hcaseA : u ≤ N - (24 * t + 10)
  · refine ⟨(N + 1 - u) / 2, (N + 1 + u) / 2, ?_, ?_, ?_, ?_, ?_⟩
    · omega
    · omega
    · rw [← hN_def]; omega
    · exact pow_two_tri_gt ht hm_lt (by omega)
    · rw [← hL_def]
      have hi1 : 1 ≤ (N + 1 - u) / 2 := by omega
      have hij : (N + 1 - u) / 2 ≤ (N + 1 + u) / 2 := by omega
      rw [← mul_dvd_mul_iff_left (by norm_num : 2 ≠ 0),
        tri_diff_mul_two hi1 hij, ← h2L_eq]
      have hdiff : (N + 1 + u) / 2 - (N + 1 - u) / 2 = u := by omega
      have hsum : (N + 1 + u) / 2 + (N + 1 - u) / 2 - 1 = N := by omega
      rw [hdiff, hsum, mul_comm u N]
      exact mul_dvd_mul_right hA_dvd_N u
  · have hu_gt : N - (24 * t + 10) < u := Nat.lt_of_not_ge hcaseA
    have hu_ge3 : 3 ≤ u := by omega
    have hL_ge3 : 3 ≤ L := by
      have h1 : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by norm_num)
      nlinarith
    have hm_ge3 : 3 ≤ m := by
      have hm_ne1 : m ≠ 1 := by
        intro h1
        rw [h1, Nat.totient_one] at hL_le_tot
        omega
      have hm_ne2 : m ≠ 2 := by
        intro h2
        rw [h2, Nat.totient_two] at hL_le_tot
        omega
      omega
    have h2L : 2 ∣ L := hL_def ▸ two_dvd_carmichael hm_ge3
    have ha_pos : 1 ≤ a := by
      have h1 : 2 ^ 1 ∣ L := by simpa using h2L
      rw [ha_def]
      exact (Nat.prime_two.pow_dvd_iff_le_factorization hL_pos.ne').mp h1
    have ha_le2 : a ≤ 2 := by
      by_contra ha3
      have h8 : 8 ≤ 2 ^ a :=
        le_trans (by norm_num : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by norm_num) (by omega))
      have h8u : 8 * u ≤ L := by nlinarith
      omega
    by_cases hB1 : u ≤ N
    · have hA_even : A % 2 = 0 := by
        have : 2 ∣ A := hA_def ▸ dvd_pow_self 2 (by omega)
        omega
      have hA_ge4 : 4 ≤ A := by
        rw [hA_def]
        exact le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hA_le8 : A ≤ 8 := by
        rw [hA_def]
        exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) (by norm_num : 2 ^ 3 ≤ 8)
      refine ⟨(u + 1 - A) / 2, (u + 1 + A) / 2, ?_, ?_, ?_, ?_, ?_⟩
      · omega
      · omega
      · rw [← hN_def]; omega
      · exact pow_two_tri_gt ht hm_lt (by omega)
      · rw [← hL_def]
        have hi1 : 1 ≤ (u + 1 - A) / 2 := by omega
        have hij : (u + 1 - A) / 2 ≤ (u + 1 + A) / 2 := by omega
        rw [← mul_dvd_mul_iff_left (by norm_num : 2 ≠ 0),
          tri_diff_mul_two hi1 hij, ← h2L_eq]
        have hdiff : (u + 1 + A) / 2 - (u + 1 - A) / 2 = A := by omega
        have hsum : (u + 1 + A) / 2 + (u + 1 - A) / 2 - 1 = u := by omega
        rw [hdiff, hsum]
    · have hu_gtN : N < u := Nat.lt_of_not_ge hB1
      have ha_eq1 : a = 1 := by
        by_contra ha1
        have ha2 : a = 2 := by omega
        have h4 : 2 ^ a = 4 := by rw [ha2]; norm_num
        nlinarith
      have hL_2u : L = 2 * u := by rw [← hL_eq, ha_eq1]; ring
      have hu_le : u ≤ 2 * N - 5 :=
        u_le_sub_five ht h4N hN_ge hm_lt4N hL_dvd_tot hL_le_tot hL_2u hu_odd
      exact witness_subcase_B2 ht hN_def hN_ge hm_lt hL_def hL_2u hu_odd hu_gtN hu_le
