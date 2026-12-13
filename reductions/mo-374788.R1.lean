import OMAStatements.S_mo_374788

/-!
# Order growth in the generalized Ordowski conjecture

For an odd prime p the conjecture is equivalent to ruling out the congruence
2^(p-1) ≡ 1 modulo p³. The proof uses the order of 2 modulo p and the
lifting-the-exponent lemma. The split allows the bounded congruence check,
including the two known Wieferich primes, to be treated independently.

Source: https://mathoverflow.net/questions/374788
Credit: @NicholasWierenga
-/

namespace OMA.R_mo_374788_R1

open OMA.S_mo_374788

private theorem dvd_two_pow_sub_one_iff (p m : ℕ) :
    p ∣ (2 : ℕ) ^ m - 1 ↔ orderOf (2 : ZMod p) ∣ m := by
  rw [← Nat.modEq_iff_dvd' (Nat.succ_le_of_lt (pow_pos (by decide : 0 < (2 : ℕ)) m)),
    ← ZMod.natCast_eq_natCast_iff, orderOf_dvd_iff_pow_eq_one]
  push_cast
  exact eq_comm

private theorem prime_not_dvd_two {p : ℕ} (hp : p.Prime) (h₂ : p ≠ 2) : ¬ p ∣ 2 := by
  intro h
  have hle := Nat.le_of_dvd (by decide : 0 < 2) h
  exact h₂ (le_antisymm hle hp.two_le)

private theorem order_mod_prime_dvd {p : ℕ} (hp : p.Prime) (h₂ : p ≠ 2) :
    orderOf (2 : ZMod p) ∣ p - 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hn : (2 : ZMod p) ≠ 0 := by
    intro h
    exact prime_not_dvd_two hp h₂ ((ZMod.natCast_eq_zero_iff 2 p).mp h)
  rw [orderOf_dvd_iff_pow_eq_one]
  simpa only [ZMod.card] using FiniteField.pow_card_sub_one_eq_one (2 : ZMod p) hn

private theorem two_pow_sub_one_ne_zero {n : ℕ} (hn : 0 < n) :
    (2 : ℕ) ^ n - 1 ≠ 0 := by
  have hh : 1 < (2 : ℕ) ^ n := one_lt_pow₀ (by decide) hn.ne'
  omega

private theorem lift_multiple {p d t : ℕ} (hp : p.Prime) (h₂ : p ≠ 2)
    (hd : 0 < d) (ht : 0 < t) (hbase : p ∣ (2 : ℕ) ^ d - 1) :
    padicValNat p (2 ^ (d * t) - 1) =
      padicValNat p (2 ^ d - 1) + padicValNat p t := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hlt : 1 < (2 : ℕ) ^ d := one_lt_pow₀ (by decide) hd.ne'
  have hnd : ¬ p ∣ (2 : ℕ) ^ d :=
    fun hh => prime_not_dvd_two hp h₂ (hp.dvd_of_dvd_pow hh)
  simpa only [pow_mul, one_pow] using
    (padicValNat.pow_sub_pow (hp.odd_of_ne_two h₂) hlt hbase hnd ht.ne')

private theorem order_formula {p k : ℕ} (hp : p.Prime) (h₂ : p ≠ 2) (hk : 1 ≤ k) :
    a ((p ^ k - 1) / 2) =
      orderOf (2 : ZMod p) * p ^ (k - padicValNat p (2 ^ (p - 1) - 1)) := by
  let d := orderOf (2 : ZMod p)
  let r := padicValNat p (2 ^ (p - 1) - 1)
  have hp1 : 0 < p - 1 := by have := hp.two_le; omega
  have hd_dvd : d ∣ p - 1 := order_mod_prime_dvd hp h₂
  have hd : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hp1
  have hbase : p ∣ (2 : ℕ) ^ d - 1 :=
    (dvd_two_pow_sub_one_iff p d).2 (dvd_refl _)
  obtain ⟨u, hu⟩ := hd_dvd
  have hupos : 0 < u := by
    by_contra! hn
    have hr : u = 0 := Nat.eq_zero_of_le_zero hn
    simp [hr] at hu
    omega
  have hult : u < p := by
    have hle : u ≤ d * u := by
      simpa using Nat.mul_le_mul_right u (show 1 ≤ d from hd)
    omega
  have hpu : ¬ p ∣ u := fun hh => (not_le_of_gt hult) (Nat.le_of_dvd hupos hh)
  have hr : r = padicValNat p ((2 : ℕ) ^ d - 1) := by
    change padicValNat p ((2 : ℕ) ^ (p - 1) - 1) = _
    rw [hu, lift_multiple hp h₂ hd hupos hbase, padicValNat.eq_zero_of_not_dvd hpu, add_zero]
  have hiff (m : ℕ) (hm : 0 < m) :
      p ^ k ∣ (2 : ℕ) ^ m - 1 ↔ d * p ^ (k - r) ∣ m := by
    have hm0 := two_pow_sub_one_ne_zero hm
    constructor
    · intro hx
      have hpd : p ∣ (2 : ℕ) ^ m - 1 := (dvd_pow_self p (by omega : k ≠ 0)).trans hx
      obtain ⟨t, rfl⟩ := (dvd_two_pow_sub_one_iff p m).1 hpd
      have ht : 0 < t := by
        by_contra! hno
        simp [Nat.eq_zero_of_le_zero hno] at hm
      apply Nat.mul_dvd_mul_left
      apply (Nat.pow_dvd_iff_le_padicValNat hp.ne_one ht.ne').2
      have hv := (Nat.pow_dvd_iff_le_padicValNat hp.ne_one hm0).1 hx
      rw [lift_multiple hp h₂ hd ht hbase, ← hr] at hv
      omega
    · rintro ⟨t, rfl⟩
      rw [mul_assoc] at hm ⊢
      let v := p ^ (k - r) * t
      have hm' : 0 < d * v := hm
      have hv : 0 < v := by
        by_contra! hno
        simp [Nat.eq_zero_of_le_zero hno] at hm'
      have hdvd : p ^ (k - r) ∣ v := dvd_mul_right _ _
      have hval := (Nat.pow_dvd_iff_le_padicValNat hp.ne_one hv.ne').1 hdvd
      change p ^ k ∣ (2 : ℕ) ^ (d * v) - 1
      apply (Nat.pow_dvd_iff_le_padicValNat hp.ne_one (two_pow_sub_one_ne_zero hm')).2
      rw [lift_multiple hp h₂ hd hv hbase, ← hr]
      omega
  have hn : 2 * ((p ^ k - 1) / 2) + 1 = p ^ k := by
    obtain ⟨j, hj⟩ := (hp.odd_of_ne_two h₂).pow (n := k)
    omega
  have hpos : 0 < d * p ^ (k - r) := Nat.mul_pos hd (pow_pos hp.pos _)
  have hmem : d * p ^ (k - r) ∈ {m : ℕ | 1 ≤ m ∧ (p ^ k) ∣ 2 ^ m - 1} :=
    ⟨hpos, (hiff _ hpos).2 (dvd_refl _)⟩
  change sInf {m : ℕ | 1 ≤ m ∧ (2 * ((p ^ k - 1) / 2) + 1) ∣ 2 ^ m - 1} =
    d * p ^ (k - r)
  rw [hn]
  refine le_antisymm (Nat.sInf_le hmem) ?_
  have hs : sInf {m : ℕ | 1 ≤ m ∧ p ^ k ∣ 2 ^ m - 1} ∈
      {m : ℕ | 1 ≤ m ∧ p ^ k ∣ 2 ^ m - 1} := Nat.sInf_mem ⟨_, hmem⟩
  exact Nat.le_of_dvd hs.1 ((hiff _ hs.1).1 hs.2)

/-- For a single odd prime, the generalized order-growth claim is equivalent to
the exclusion of a super-Wieferich congruence. Failure occurs already at k = 2. -/
theorem order_growth_iff {p : ℕ} (hp : p.Prime) (h₂ : p ≠ 2) :
    (∀ k : ℕ, 2 ≤ k →
      a ((p ^ (k + 1) - 1) / 2) = p * a ((p ^ k - 1) / 2)) ↔
      ¬ p ^ 3 ∣ (2 : ℕ) ^ (p - 1) - 1 := by
  have hp1 : 0 < p - 1 := by have := hp.two_le; omega
  have hval := Nat.pow_dvd_iff_le_padicValNat (k := 3) hp.ne_one (two_pow_sub_one_ne_zero hp1)
  let d := orderOf (2 : ZMod p)
  let r := padicValNat p ((2 : ℕ) ^ (p - 1) - 1)
  have hd : 0 < d := Nat.pos_of_dvd_of_pos (order_mod_prime_dvd hp h₂) hp1
  constructor
  · intro h hdvd
    have hr : 3 ≤ r := hval.mp hdvd
    have hk := h 2 le_rfl
    rw [order_formula hp h₂ (by decide : 1 ≤ 2 + 1),
      order_formula hp h₂ (by decide : 1 ≤ 2)] at hk
    change d * p ^ (2 + 1 - r) = p * (d * p ^ (2 - r)) at hk
    have hr₀ : 2 + 1 - r = 0 := by omega
    have hr₁ : 2 - r = 0 := by omega
    simp only [hr₀, hr₁, pow_zero, mul_one] at hk
    nlinarith [hp.two_le]
  · intro h k hk
    have hr : r < 3 := lt_of_not_ge (fun hr => h (hval.mpr hr))
    rw [order_formula hp h₂ (by omega : 1 ≤ k + 1), order_formula hp h₂ (by omega : 1 ≤ k)]
    change d * p ^ (k + 1 - r) = p * (d * p ^ (k - r))
    have he : k + 1 - r = k - r + 1 := by omega
    rw [he, pow_succ]
    ring

/-- The finite congruence check, including p = 1093 and p = 3511. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → p ≤ 4000 → ¬ p ^ 3 ∣ (2 : ℕ) ^ (p - 1) - 1

/-- Exclusion of base-two super-Wieferich primes above the finite range. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 4000 < p → ¬ p ^ 3 ∣ (2 : ℕ) ^ (p - 1) - 1

theorem main : H1 → H2 → type_of% @OMA.S_mo_374788.main := by
  intro hsmall hlarge p k hp h₂ hk
  have h : ¬ p ^ 3 ∣ (2 : ℕ) ^ (p - 1) - 1 := by
    by_cases hp' : p ≤ 4000
    · exact hsmall p hp h₂ hp'
    · exact hlarge p hp (lt_of_not_ge hp')
  exact (order_growth_iff hp h₂).2 h k hk

end OMA.R_mo_374788_R1
