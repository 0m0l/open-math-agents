import FormalConjectures.Wikipedia.AgohGiuga

/-! Simplified proof of the prime-factor sum characterization of weak Giuga numbers. -/

open AgohGiuga Finset Nat

namespace OMA.WG

private lemma div_pos_mem {n p : ℕ} (hn0 : n ≠ 0) (hp : p ∈ n.primeFactors) : 1 ≤ n / p :=
  Nat.div_pos (le_of_dvd hn0.bot_lt (dvd_of_mem_primeFactors hp)) (prime_of_mem_primeFactors hp).pos

private lemma dvd_iff_sf {n m : ℕ} (hn0 : n ≠ 0)
    (h : ∀ p ∈ n.primeFactors, p ∣ m ↔ p ∣ n / p - 1) :
    n ∣ m ↔ Squarefree n ∧ ∀ p ∈ n.primeFactors, p ∣ n / p - 1 := by
  refine ⟨fun hd => ?_, fun ⟨hsq, h4⟩ => ?_⟩
  · have h4 : ∀ p ∈ n.primeFactors, p ∣ n / p - 1 := fun p hp =>
      (h p hp).1 (dvd_trans (dvd_of_mem_primeFactors hp) hd)
    refine ⟨squarefree_iff_prime_squarefree.2 fun p hp ⟨k, hk⟩ => ?_, h4⟩
    have hpn : p ∣ n := dvd_trans (dvd_mul_right p p) ⟨k, hk⟩
    have hmem := mem_primeFactors.2 ⟨hp, hpn, hn0⟩
    have h3 : n / p = p * k := by rw [hk, mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
    exact hp.not_dvd_one ((Nat.dvd_add_right (h4 p hmem)).1
      (by rw [Nat.sub_add_cancel (div_pos_mem hn0 hmem)]; exact ⟨k, h3⟩))
  · by_cases hm : m = 0
    · simp [hm]
    rw [← prod_primeFactors_of_squarefree hsq, prod_primeFactors_dvd_iff hm]
    exact fun p hp => mem_primeFactors.2 ⟨prime_of_mem_primeFactors hp, (h p hp).2 (h4 p hp), hm⟩

private lemma sum_Ioo_zmod {n p : ℕ} (hn : 1 < n) (hp_mem : p ∈ n.primeFactors) :
    ((∑ i ∈ Ioo 0 n, i ^ φ n : ℕ) : ZMod p) = -((n / p : ℕ) : ZMod p) := by
  have hp := prime_of_mem_primeFactors hp_mem
  have : Fact p.Prime := ⟨hp⟩
  have hpn := dvd_of_mem_primeFactors hp_mem
  have hφ : 0 < φ n := totient_pos.2 (by omega)
  have hIoo : ∑ i ∈ Ioo 0 n, i ^ φ n = ∑ i ∈ range n, i ^ φ n := by
    rw [show range n = insert 0 (Ioo 0 n) by ext x; simp; omega,
      sum_insert (by simp), zero_pow hφ.ne', zero_add]
  have hq (q : ℕ) : ((∑ i ∈ range (q * p), i ^ φ n : ℕ) : ZMod p) =
      (q : ZMod p) * ∑ r ∈ range p, (r : ZMod p) ^ φ n := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [add_mul, one_mul, sum_range_add, cast_add, ih]
      have hs : ((∑ r ∈ range p, (q * p + r) ^ φ n : ℕ) : ZMod p) =
          ∑ r ∈ range p, (r : ZMod p) ^ φ n := by
        push_cast; exact sum_congr rfl fun r _ => by simp
      rw [hs]; push_cast; ring
  have hsum : ∑ r ∈ range p, (r : ZMod p) ^ φ n = -1 := by
    obtain ⟨c, hc⟩ : p - 1 ∣ φ n := totient_prime hp ▸ totient_dvd_of_dvd hpn
    rw [← Ico_zero_eq_range, sum_eq_sum_Ico_succ_bot hp.pos, cast_zero, zero_pow hφ.ne', zero_add]
    have h1 : ∑ r ∈ Ico 1 p, (r : ZMod p) ^ φ n = ∑ _ ∈ Ico 1 p, (1 : ZMod p) := by
      refine sum_congr rfl fun r hr => ?_
      rcases mem_Ico.1 hr with ⟨hr1, hrp⟩
      have hr0 : (r : ZMod p) ≠ 0 := fun h0 =>
        absurd (le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff r p).1 h0)) (by omega)
      rw [hc, pow_mul, ZMod.pow_card_sub_one_eq_one hr0, one_pow]
    rw [h1, sum_const, card_Ico, nsmul_eq_mul, mul_one,
      cast_sub hp.pos, ZMod.natCast_self, cast_one, zero_sub]
  have hm := hq (n / p)
  rwa [Nat.div_mul_cancel hpn, ← hIoo, hsum, mul_neg_one] at hm

end OMA.WG

theorem OMA.solution : type_of% @AgohGiuga.isWeakGiuga_iff_sum_primeFactors := by
  intro n hn
  have hn1 : 1 < n := hn.1
  have hn0 : n ≠ 0 := by omega
  have hL : IsWeakGiuga n ↔ Squarefree n ∧ ∀ p ∈ n.primeFactors, p ∣ n / p - 1 := by
    have h9 : ∀ p ∈ n.primeFactors, p ∣ 1 + ∑ i ∈ Ioo 0 n, i ^ φ n ↔ p ∣ n / p - 1 := fun p hp => by
      rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff, cast_add, cast_one,
        OMA.WG.sum_Ioo_zmod hn1 hp, cast_sub (OMA.WG.div_pos_mem hn0 hp), cast_one]
      exact ⟨fun h => by linear_combination -h, fun h => by linear_combination -h⟩
    exact ⟨fun ⟨_, hd⟩ => (OMA.WG.dvd_iff_sf hn0 h9).1 hd,
      fun h => ⟨hn, (OMA.WG.dvd_iff_sf hn0 h9).2 h⟩⟩
  have hR : (∃ m : ℕ, ∑ p ∈ n.primeFactors, (1 / p : ℚ) - 1 / n = m) ↔
      Squarefree n ∧ ∀ p ∈ n.primeFactors, p ∣ n / p - 1 := by
    have hnQ : (n : ℚ) ≠ 0 := cast_ne_zero.2 hn0
    set S : ℕ := ∑ p ∈ n.primeFactors, n / p
    have hS1 : 1 ≤ S := by
      obtain ⟨p0, hp0⟩ := nonempty_primeFactors.2 hn1
      exact (OMA.WG.div_pos_mem hn0 hp0).trans (single_le_sum (fun _ _ => Nat.zero_le _) hp0)
    have hmul : (n : ℚ) * (∑ p ∈ n.primeFactors, (1 / p : ℚ) - 1 / n) = ((S - 1 : ℕ) : ℚ) := by
      rw [mul_sub, mul_sum, mul_one_div_cancel hnQ, cast_sub hS1, cast_one]
      congr 1; push_cast [S]
      refine sum_congr rfl fun p hp => ?_
      have hpQ : (p : ℚ) ≠ 0 := cast_ne_zero.2 (prime_of_mem_primeFactors hp).ne_zero
      rw [mul_one_div, div_eq_iff hpQ]
      exact_mod_cast (Nat.div_mul_cancel (dvd_of_mem_primeFactors hp)).symm
    have hdvd : (∃ m : ℕ, ∑ p ∈ n.primeFactors, (1 / p : ℚ) - 1 / n = m) ↔ n ∣ S - 1 :=
      ⟨fun ⟨m, hm⟩ => ⟨m, cast_injective (R := ℚ) (by rw [← hmul, hm, cast_mul])⟩,
       fun ⟨m, hm⟩ => ⟨m, mul_left_cancel₀ hnQ (by rw [hmul, hm, cast_mul])⟩⟩
    rw [hdvd]
    refine OMA.WG.dvd_iff_sf hn0 fun p hp => ?_
    have hge1 := OMA.WG.div_pos_mem hn0 hp
    have hsplit : S - 1 = (n / p - 1) + ∑ q ∈ n.primeFactors.erase p, n / q := by
      have := (add_sum_erase n.primeFactors (fun q => n / q) hp).symm
      change S = n / p + ∑ q ∈ n.primeFactors.erase p, n / q at this
      omega
    have herd : p ∣ ∑ q ∈ n.primeFactors.erase p, n / q := dvd_sum fun q hq => by
      rcases mem_erase.1 hq with ⟨hqp, hq_mem⟩
      exact ((coprime_primes (prime_of_mem_primeFactors hp) (prime_of_mem_primeFactors hq_mem)).2
        hqp.symm).dvd_of_dvd_mul_right
        (by rw [Nat.div_mul_cancel (dvd_of_mem_primeFactors hq_mem)]; exact dvd_of_mem_primeFactors hp)
    rw [hsplit, Nat.dvd_add_left herd]
  exact hL.trans hR.symm
