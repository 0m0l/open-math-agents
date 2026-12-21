import OMAStatements.S_mo_181495
import Mathlib

-- Problem: mo-181495
-- Upstream: https://mathoverflow.net/questions/181495
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux181495

theorem key (p a b c d : ℤ) (hp : 0 < p) (h1 : a ^ 2 + b ^ 2 = p) (h2 : c ^ 2 + d ^ 2 = p)
    (hdvd : p ∣ a * c + b * d) :
    (c = a ∧ d = b) ∨ (c = -a ∧ d = -b) ∨ (c = -b ∧ d = a) ∨ (c = b ∧ d = -a) := by
  obtain ⟨k, hk⟩ := hdvd
  have hid : (a * c + b * d) ^ 2 + (a * d - b * c) ^ 2 = p ^ 2 := by
    have : p ^ 2 = (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by rw [h1, h2]; ring
    rw [this]; ring
  have hpc : p * c = a * (a * c + b * d) - b * (a * d - b * c) := by
    rw [← h1]; ring
  have hpd : p * d = b * (a * c + b * d) + a * (a * d - b * c) := by
    rw [← h1]; ring
  have hp0 : p ≠ 0 := hp.ne'
  have hk2 : k ^ 2 ≤ 1 := by
    have h3 : (p * k) ^ 2 ≤ p ^ 2 := by rw [← hk, ← hid]; nlinarith [sq_nonneg (a * d - b * c)]
    have h4 : 0 < p ^ 2 := by positivity
    by_contra hcon
    have : 2 ≤ k ^ 2 := by omega
    nlinarith
  have hk1 : k ≤ 1 := by nlinarith
  have hk1' : -1 ≤ k := by nlinarith
  have hk3 : k = 1 ∨ k = -1 ∨ k = 0 := by omega
  rcases hk3 with rfl | rfl | rfl
  · have h0 : a * d - b * c = 0 := by
      have : (a * d - b * c) ^ 2 = 0 := by rw [hk] at hid; linarith
      exact pow_eq_zero_iff (two_ne_zero) |>.mp this
    rw [hk, h0] at hpc hpd
    left
    exact ⟨mul_left_cancel₀ hp0 (by linarith), mul_left_cancel₀ hp0 (by linarith)⟩
  · have h0 : a * d - b * c = 0 := by
      have : (a * d - b * c) ^ 2 = 0 := by rw [hk] at hid; linarith
      exact pow_eq_zero_iff (two_ne_zero) |>.mp this
    rw [hk, h0] at hpc hpd
    right; left
    exact ⟨mul_left_cancel₀ hp0 (by linarith), mul_left_cancel₀ hp0 (by linarith)⟩
  · have h0 : (a * d - b * c) ^ 2 = p ^ 2 := by rw [hk] at hid; linarith
    rw [hk] at hpc hpd
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h0 with h5 | h5
    · rw [h5] at hpc hpd
      right; right; left
      exact ⟨mul_left_cancel₀ hp0 (by linarith), mul_left_cancel₀ hp0 (by linarith)⟩
    · rw [h5] at hpc hpd
      right; right; right
      exact ⟨mul_left_cancel₀ hp0 (by linarith), mul_left_cancel₀ hp0 (by linarith)⟩

theorem aux (p : ℕ) (hp : p.Prime) (h4 : p % 4 = 1) :
    {x : ℤ × ℤ | x.1 ^ 2 + x.2 ^ 2 = (p : ℤ)}.ncard = 8 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a0, b0, hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  have ha0 : a0 ≠ 0 := by
    rintro rfl
    have : p = b0 ^ 2 := by rw [← hab]; ring
    rw [this] at hp
    exact Nat.Prime.not_prime_pow (le_refl 2) hp
  have hb0 : b0 ≠ 0 := by
    rintro rfl
    have : p = a0 ^ 2 := by rw [← hab]; ring
    rw [this] at hp
    exact Nat.Prime.not_prime_pow (le_refl 2) hp
  have hne : a0 ≠ b0 := by
    rintro rfl
    omega
  obtain ⟨a, haa⟩ : ∃ a : ℤ, a = a0 := ⟨_, rfl⟩
  obtain ⟨b, hbb⟩ : ∃ b : ℤ, b = b0 := ⟨_, rfl⟩
  have hapos : 0 < a := by omega
  have hbpos : 0 < b := by omega
  have hneab : a ≠ b := by omega
  have habZ : a ^ 2 + b ^ 2 = (p : ℤ) := by
    rw [haa, hbb]; exact_mod_cast hab
  have hpZ : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hset : {x : ℤ × ℤ | x.1 ^ 2 + x.2 ^ 2 = (p : ℤ)} =
      ↑({(a, b), (-a, -b), (-b, a), (b, -a), (a, -b), (-a, b), (-b, -a), (b, a)} :
        Finset (ℤ × ℤ)) := by
    ext ⟨c, d⟩
    simp only [Set.mem_ofPred_eq, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · intro hcd
      have hd : (p : ℤ) ∣ (a * c + b * d) * (a * c - b * d) := by
        refine ⟨a ^ 2 - d ^ 2, ?_⟩
        have e1 : (a * c + b * d) * (a * c - b * d)
            = a ^ 2 * (c ^ 2 + d ^ 2) - d ^ 2 * (a ^ 2 + b ^ 2) := by ring
        rw [e1, hcd, habZ]; ring
      rcases hprime.dvd_or_dvd hd with h | h
      · have := key p a b c d hpZ habZ hcd h
        tauto
      · have hcd' : c ^ 2 + (-d) ^ 2 = (p : ℤ) := by rw [← hcd]; ring
        have h' : (p : ℤ) ∣ a * c + b * (-d) := by
          have : a * c + b * (-d) = a * c - b * d := by ring
          rw [this]; exact h
        have k2 := key p a b c (-d) hpZ habZ hcd' h'
        rcases k2 with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
        · have : d = -b := by linarith
          tauto
        · have : d = b := by linarith
          tauto
        · have : d = -a := by linarith
          tauto
        · have : d = a := by linarith
          tauto
    · intro h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [← habZ] <;> ring
  rw [hset, Set.ncard_coe_finset]
  repeat rw [Finset.card_insert_of_notMem (by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega)]
  rfl

end OMA.Aux181495

theorem OMA.solution : type_of% @OMA.S_mo_181495.main := by
  intro p hp h4
  exact OMA.Aux181495.aux p hp h4
