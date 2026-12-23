import FormalConjectures.Wikipedia.AgohGiuga

/- Shorter proof of `AgohGiuga.isStrongGiuga_iff` via a unified prime-factor divisibility lemma
(`dvd_iff_pf`), direct `ZMod p` power-sum evaluation, and `exists_congr` rational clearing.
Original proof: @TheWaler. Earlier shortening: @vailKAKO. -/

open AgohGiuga
open scoped Nat

private lemma dvd_iff_pf {a M : ℕ} (ha0 : a ≠ 0)
    (h : ∀ p ∈ a.primeFactors, p ∣ M → p ∣ a / p - 1) :
    a ∣ M ↔ Squarefree a ∧ ∀ p ∈ a.primeFactors, p ∣ M := by
  refine ⟨fun hdvd => ?_, fun ⟨hsq, hall⟩ => ?_⟩
  · have hall : ∀ p ∈ a.primeFactors, p ∣ M := fun p hp =>
      dvd_trans (Nat.dvd_of_mem_primeFactors hp) hdvd
    refine ⟨Nat.squarefree_iff_prime_squarefree.mpr fun p hp hpp => ?_, hall⟩
    have hpa : p ∣ a := dvd_trans (dvd_mul_right p p) hpp
    have hd1 : p ∣ a / p - 1 := h p (Nat.mem_primeFactors.mpr ⟨hp, hpa, ha0⟩)
      (hall p (Nat.mem_primeFactors.mpr ⟨hp, hpa, ha0⟩))
    rcases hpp with ⟨k, hk⟩
    have hd2 : p ∣ a / p := ⟨k, by rw [hk, mul_assoc, Nat.mul_div_cancel_left _ hp.pos]⟩
    have hge1 : 1 ≤ a / p := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) hpa) hp.pos
    exact hp.not_dvd_one ((Nat.dvd_add_right hd1).mp ((Nat.sub_add_cancel hge1).symm ▸ hd2))
  · by_cases hM : M = 0
    · simp [hM]
    · rw [← Nat.prod_primeFactors_of_squarefree hsq, Nat.prod_primeFactors_dvd_iff hM]
      exact fun p hp => Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hall p hp, hM⟩

private lemma sum_Ioo_zmod {a p : ℕ} (hp : p.Prime) (hpa : p ∣ a) (ha1 : 1 < a) :
    ((∑ i ∈ Finset.Ioo 0 a, i ^ (a - 1) : ℕ) : ZMod p) =
      if p - 1 ∣ a - 1 then -((a / p : ℕ) : ZMod p) else 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hIoo : ∑ i ∈ Finset.Ioo 0 a, i ^ (a - 1) = ∑ i ∈ Finset.range a, i ^ (a - 1) := by
    rw [show Finset.range a = insert 0 (Finset.Ioo 0 a) by ext x; simp; omega,
      Finset.sum_insert (by simp), zero_pow (by omega), zero_add]
  have hmul : ∀ q, ((∑ i ∈ Finset.range (q * p), i ^ (a - 1) : ℕ) : ZMod p) =
      (q : ZMod p) * ∑ r ∈ Finset.range p, (r : ZMod p) ^ (a - 1) := by
    intro q; induction q with
    | zero => simp
    | succ q ih =>
      rw [add_mul, one_mul, Finset.sum_range_add, Nat.cast_add, ih]
      push_cast; simp [add_mul]
  have h1 : ∑ r ∈ Finset.range p, (r : ZMod p) ^ (a - 1) = ∑ x : ZMod p, x ^ (a - 1) := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Fintype.sum_equiv ⟨fun i : Fin p => (i : ZMod p), fun x => ⟨x.val, x.val_lt⟩,
      fun i => Fin.ext (ZMod.val_natCast_of_lt i.2), ZMod.natCast_zmod_val⟩ _ _ fun _ => rfl
  have h2 : ∑ x : ZMod p, x ^ (a - 1) = if p - 1 ∣ a - 1 then (-1 : ZMod p) else 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), zero_pow (by omega), zero_add]
    have hu : ∑ x ∈ Finset.univ.erase (0 : ZMod p), x ^ (a - 1) =
        ∑ u : (ZMod p)ˣ, (u : ZMod p) ^ (a - 1) :=
      (Finset.sum_bij (fun (u : (ZMod p)ˣ) _ => (u : ZMod p))
        (fun u _ => Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩)
        (fun _ _ _ _ h => Units.ext h)
        (fun x hx => ⟨Units.mk0 x (Finset.ne_of_mem_erase hx), Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)).symm
    rw [hu]; simpa using FiniteField.sum_pow_units (ZMod p) (a - 1)
  have hblock := hmul (a / p)
  rw [Nat.div_mul_cancel hpa] at hblock
  rw [hIoo, hblock, h1, h2]
  split_ifs <;> simp

theorem OMA.solution : type_of% @AgohGiuga.isStrongGiuga_iff := by
  intro a ha
  have ha0 : a ≠ 0 := by have := ha.1; omega
  have hp_giuga : ∀ p ∈ a.primeFactors,
      p ∣ 1 + ∑ i ∈ Finset.Ioo 0 a, i ^ (a - 1) ↔ (p - 1) ∣ (a - 1) ∧ p ∣ a / p - 1 := fun p hp => by
    have hpr := Nat.prime_of_mem_primeFactors hp
    have : Fact p.Prime := ⟨hpr⟩
    have hge1 : 1 ≤ a / p := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)) hpr.pos
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one,
      sum_Ioo_zmod hpr (Nat.dvd_of_mem_primeFactors hp) ha.1]
    split_ifs with h
    · rw [← ZMod.natCast_eq_zero_iff (a / p - 1) p, Nat.cast_sub hge1, Nat.cast_one]
      exact ⟨fun he => ⟨h, by linear_combination -he⟩, fun ⟨_, he⟩ => by linear_combination -he⟩
    · simp [h]
  set S : ℕ := ∑ p ∈ a.primeFactors, a / p
  have hS1 : 1 ≤ S := by
    rcases Nat.nonempty_primeFactors.mpr ha.1 with ⟨p, hp⟩
    exact le_trans (Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp))
      (Nat.prime_of_mem_primeFactors hp).pos)
      (Finset.single_le_sum (f := fun q => a / q) (fun _ _ => Nat.zero_le _) hp)
  have hclear : (a : ℚ) * (∑ p ∈ a.primeFactors, (1 / p : ℚ) - 1 / a) = ((S - 1 : ℕ) : ℚ) := by
    rw [mul_sub, Finset.mul_sum, mul_one_div_cancel (Nat.cast_ne_zero.mpr ha0), Nat.cast_sub hS1, Nat.cast_one]
    congr 1; push_cast [S]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [mul_one_div, div_eq_iff (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)]
    exact_mod_cast (Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hp)).symm
  have hrat : (∃ n : ℕ, ∑ p ∈ a.primeFactors, (1 / p : ℚ) - 1 / a = n) ↔ a ∣ S - 1 := by
    refine exists_congr fun n => ?_
    rw [← mul_right_inj' (Nat.cast_ne_zero.mpr ha0), hclear, ← Nat.cast_mul, Nat.cast_inj, eq_comm]
  have hp_sum : ∀ p ∈ a.primeFactors, p ∣ S - 1 ↔ p ∣ a / p - 1 := fun p hp => by
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hge1 : 1 ≤ a / p := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)) hpr.pos
    have hsplit := Finset.add_sum_erase a.primeFactors (fun q => a / q) hp
    rw [show S - 1 = (a / p - 1) + ∑ q ∈ a.primeFactors.erase p, a / q by omega]
    refine Nat.dvd_add_left (Finset.dvd_sum fun q hq => ?_)
    rcases Finset.mem_erase.mp hq with ⟨hqp, hqm⟩
    exact ((Nat.coprime_primes hpr (Nat.prime_of_mem_primeFactors hqm)).mpr hqp.symm).dvd_of_dvd_mul_right
      (by rw [Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hqm)]; exact Nat.dvd_of_mem_primeFactors hp)
  rw [IsStrongGiuga, and_iff_right ha, dvd_iff_pf ha0 (fun p hp h => ((hp_giuga p hp).mp h).2),
    korselts_criterion a ha, hrat, dvd_iff_pf ha0 (fun p hp => (hp_sum p hp).mp)]
  exact ⟨fun ⟨hsq, h⟩ => ⟨⟨hsq, fun p hp hpa =>
        ((hp_giuga p (Nat.mem_primeFactors.mpr ⟨hp, hpa, ha0⟩)).mp
          (h p (Nat.mem_primeFactors.mpr ⟨hp, hpa, ha0⟩))).1⟩,
      ⟨hsq, fun p hp => (hp_sum p hp).mpr ((hp_giuga p hp).mp (h p hp)).2⟩⟩,
    fun ⟨⟨hsq, hc⟩, ⟨_, hw⟩⟩ => ⟨hsq, fun p hp => (hp_giuga p hp).mpr
      ⟨hc p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp), (hp_sum p hp).mp (hw p hp)⟩⟩⟩
