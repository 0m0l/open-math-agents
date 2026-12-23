import OMAStatements.S_oeis_a280098
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic

open ArithmeticFunction

private lemma ps {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  rw [sigma_one_apply, hp.divisors]; simp [hp.ne_one.symm, add_comm]

private lemma d24 {k : ℕ} [NeZero k] (hsq : ∀ u : (ZMod k)ˣ, u ^ 2 = 1) : k ∣ 24 := by
  have ds {d : ℕ} (hd : d ∣ k) (u : (ZMod d)ˣ) : u ^ 2 = 1 := by
    obtain ⟨v, rfl⟩ := ZMod.unitsMap_surjective hd u; rw [← map_pow, hsq, map_one]
  have sq {d a : ℕ} (hd : d ∣ k) (ha : Nat.Coprime a d) : (a : ZMod d) ^ 2 = 1 := by
    simpa using congrArg (fun u : (ZMod d)ˣ => (u : ZMod d)) (ds hd (ZMod.unitOfCoprime a ha))
  have h16 : ¬16 ∣ k := fun hd => (by decide : (3 : ZMod 16) ^ 2 ≠ 1) (sq hd (by decide))
  have h9 : ¬9 ∣ k := fun hd => (by decide : (2 : ZMod 9) ^ 2 ≠ 1) (sq hd (by decide))
  refine (Nat.dvd_iff_prime_pow_dvd_dvd 24 k).mpr fun p e hp he => ?_
  cases e with
  | zero => simp
  | succ e =>
    have hpk := (dvd_pow_self p (Nat.succ_ne_zero e)).trans he
    by_cases hp2 : p = 2
    · subst p; have hb : e + 1 ≤ 3 := by by_contra! hg; exact h16 ((pow_dvd_pow 2 (by omega : 4 ≤ e + 1)).trans he)
      exact (pow_dvd_pow 2 hb).trans (by decide : 2 ^ 3 ∣ 24)
    · have hz : (3 : ZMod p) = 0 := by linear_combination sq hpk ((Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp2))
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp ((ZMod.natCast_eq_zero_iff 3 p).mp hz)
      have hb : e + 1 ≤ 1 := by by_contra! hg; exact h9 ((pow_dvd_pow 3 (by omega : 2 ≤ e + 1)).trans he)
      exact (pow_dvd_pow 3 hb).trans (by decide : 3 ^ 1 ∣ 24)

theorem OMA.solution : type_of% @OMA.S_oeis_a280098.main := fun k hk => ⟨fun h => by
  have : NeZero k := ⟨hk.ne'⟩
  have hsq : ∀ u : (ZMod k)ˣ, u ^ 2 = 1 := fun u => by
    obtain ⟨p, _, hp, hpc⟩ := Nat.forall_exists_prime_gt_and_eq_mod u.isUnit 0
    obtain ⟨q, hpq, hq, hqc⟩ := Nat.forall_exists_prime_gt_and_eq_mod u⁻¹.isUnit.neg p
    have huv : (u : ZMod k) * ↑(u⁻¹) = 1 := u.val_inv
    obtain ⟨n, hn⟩ := (ZMod.natCast_eq_zero_iff (p * q + 1) k).mp (by push_cast; rw [hpc, hqc, mul_neg, huv]; ring)
    have hpos : 0 < n := by
      by_contra! hz
      obtain rfl : n = 0 := by omega
      simp at hn
    have hsig := h n hpos
    rw [← hn, Nat.add_sub_cancel, isMultiplicative_sigma.map_mul_of_coprime ((Nat.coprime_primes hp hq).mpr hpq.ne),
      ps hp, ps hq] at hsig
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hsig; push_cast at hz; rw [hpc, hqc] at hz
    have hu : (u : ZMod k) = ↑(u⁻¹) := by linear_combination hz + huv
    exact Units.ext (by change (u : ZMod k) ^ 2 = 1; rw [pow_two]; simpa only [← hu] using huv)
  have hd := d24 hsq; have hne : k ≠ 2 := by rintro rfl; have := h 1 (by decide); norm_num at this
  have := Nat.le_of_dvd (by decide : 0 < 24) hd
  exact (by decide : ∀ t : Fin 25, t.val ∣ 24 → t.val ≠ 2 → t.val = 1 ∨ t.val = 3 ∨ t.val = 4 ∨
    t.val = 6 ∨ t.val = 8 ∨ t.val = 12 ∨ t.val = 24) ⟨k, by omega⟩ hd hne,
  fun hs n hn => by
    rcases hs with rfl | hs; · exact one_dvd _
    have hpairs : ∀ u v : ZMod k, u * v = -1 → u + v = 0 ∧ v ≠ u := by
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    have hm : ((k * n - 1 : ℕ) : ZMod k) = -1 := by
      rw [Nat.cast_sub (Nat.mul_pos hk hn), Nat.cast_one, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_sub]
    refine (ZMod.natCast_eq_zero_iff _ _).mp ?_; rw [sigma_one_apply, Nat.cast_sum]
    refine Finset.sum_involution (fun d _ => (k * n - 1) / d) (fun d hd => ?_) (fun d hd _ => ?_)
      (fun d hd => Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), Nat.ne_zero_of_mem_divisors hd⟩)
      fun d hd => Nat.div_div_self (Nat.dvd_of_mem_divisors hd) (Nat.ne_zero_of_mem_divisors hd)
    · exact (hpairs _ _ (by rw [← Nat.cast_mul, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd), hm])).1
    · exact fun he => (hpairs _ _ (by rw [← Nat.cast_mul, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd), hm])).2
        (congrArg (fun x : ℕ => (x : ZMod k)) he)⟩
