import OMAStatements.S_mo_72255
import Mathlib

theorem OMA.key (n : ℕ) : (∃ k : ℤ, ((n.factorial : ℤ) + 1) = (2 * k + 1) * ((n + 1 : ℕ) : ℤ)) ↔ (n + 1).Prime := by
  constructor
  · rintro ⟨k, hk⟩
    have hd : (n + 1) ∣ n.factorial + 1 := by
      have : ((n + 1 : ℕ) : ℤ) ∣ ((n.factorial + 1 : ℕ) : ℤ) := ⟨2 * k + 1, by push_cast at hk ⊢; rw [hk]; ring⟩
      exact_mod_cast this
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      simp at hk
      omega
    · rw [Nat.prime_iff_fac_equiv_neg_one (by omega)]
      simp only [Nat.add_sub_cancel]
      have : ((n.factorial + 1 : ℕ) : ZMod (n + 1)) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hd
      push_cast at this
      linear_combination this
  · intro hp
    have hw := (Nat.prime_iff_fac_equiv_neg_one (Nat.Prime.ne_one hp)).1 hp
    simp only [Nat.add_sub_cancel] at hw
    have hd : (n + 1) ∣ n.factorial + 1 := by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      rw [hw]; ring
    obtain ⟨m, hm⟩ := hd
    have hodd : Odd m := by
      rcases hp.eq_two_or_odd' with h2 | hodd
      · have : n = 1 := by omega
        subst this
        norm_num [Nat.factorial] at hm
        exact ⟨0, by omega⟩
      · have hn : 2 ≤ n := by
          rcases hodd with ⟨j, hj⟩
          have := hp.two_le
          omega
        have h2 : 2 ∣ n.factorial := Nat.dvd_factorial (by norm_num) hn
        have : Odd (n.factorial + 1) := by
          rcases h2 with ⟨c, hc⟩; exact ⟨c, by omega⟩
        rw [hm] at this
        exact (Nat.odd_mul.1 this).2
    obtain ⟨k, hk⟩ := hodd
    refine ⟨k, ?_⟩
    have : ((n.factorial + 1 : ℕ) : ℤ) = (((n + 1) * m : ℕ) : ℤ) := by rw [hm]
    push_cast at this
    rw [this, hk]; push_cast; ring

theorem OMA.solution : type_of% @OMA.S_mo_72255.main := by
  intro s hs
  unfold OMA.S_mo_72255.P
  revert s hs
  intro s hs
  obtain ⟨n, rfl⟩ : ∃ n, s = n + 1 := ⟨s - 1, by omega⟩
  have hg : Real.Gamma ((n + 1 : ℕ) : ℝ) = n.factorial := by
    rw [Nat.cast_add_one, Real.Gamma_nat_eq_factorial]
  rw [← OMA.key, hg, Real.cos_eq_zero_iff]
  have hs0 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  apply exists_congr
  intro k
  rw [← @Int.cast_inj ℝ]
  push_cast
  constructor
  · intro h
    field_simp at h
    push_cast at h hs0 ⊢
    nlinarith [h, Real.pi_pos]
  · intro h
    field_simp
    rw [h]; ring
