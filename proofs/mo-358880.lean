import OMAStatements.S_mo_358880
import Mathlib
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_358880.main) := by
  intro h
  obtain ⟨c, hc, hev⟩ := h 1 2 0 le_rfl le_rfl
  have hhit : ∀ x, OMA.S_mo_358880.hitCount 1 2 0 x ≤ 1 := by
    intro x
    unfold OMA.S_mo_358880.hitCount
    calc _ ≤ ({2} : Finset ℕ).card := by
          apply Finset.card_le_card
          intro p hp
          simp only [Finset.mem_filter, OMA.S_mo_358880.HitPrime] at hp
          obtain ⟨-, hp, i, hi, hdvd⟩ := hp
          simp only [Nat.cast_one, one_mul, add_zero] at hdvd
          have h2 : p ∣ 2 ^ i := by exact_mod_cast hdvd
          have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h2)
          simp [this]
      _ = 1 := by simp
  have hpc : ∀ x, OMA.S_mo_358880.primeCount x = Nat.primeCounting x := by
    intro x
    rw [← Nat.primesLE_card_eq_primeCounting]
    rfl
  have ht := Nat.tendsto_primeCounting
  have hev2 : ∀ᶠ x : ℕ in Filter.atTop, (2 / c : ℝ) < Nat.primeCounting x := by
    have := (tendsto_natCast_atTop_atTop (R := ℝ)).comp ht
    exact this.eventually_gt_atTop (2 / c)
  obtain ⟨x, h1, h2⟩ := (hev.and hev2).exists
  rw [hpc] at h1
  have h3 : (OMA.S_mo_358880.hitCount 1 2 0 x : ℝ) ≤ 1 := by exact_mod_cast hhit x
  have h4 : c * (2 / c) < c * (Nat.primeCounting x : ℝ) := mul_lt_mul_of_pos_left h2 hc
  rw [mul_div_cancel₀ _ hc.ne'] at h4
  linarith
