import OMAStatements.S_oeis_a105880
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a105880.main := by
  unfold OMA.S_oeis_a105880.primitive
  intro p hp
  have := Fact.mk hp
  have key : (-8 : ZMod p) = (-2) ^ 3 := by norm_num
  rw [key, orderOf_pow' _ (by norm_num : (3:ℕ) ≠ 0)]
  by_cases h2 : p = 2
  · have h20 : ((2 : ℕ) : ZMod p) = 0 := by rw [ZMod.natCast_eq_zero_iff, h2]
    have hm : (-2 : ZMod p) = 0 := by
      have : (2 : ZMod p) = 0 := by exact_mod_cast h20
      rw [this, neg_zero]
    rw [hm, orderOf_eq_zero_iff'.mpr (by intro n hn h; simp [zero_pow hn.ne'] at h)]
    simp [h2]
  have hne : (-2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by
      have : (2 : ZMod p) = 0 := by simpa using congrArg Neg.neg h
      exact_mod_cast this
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h'
    exact h2 this
  have hdvd := ZMod.orderOf_dvd_card_sub_one hne
  have hp2 := hp.two_le
  have hpos : 0 < orderOf (-2 : ZMod p) := Nat.pos_of_dvd_of_pos hdvd (by omega)
  have hle : orderOf (-2 : ZMod p) ≤ p - 1 := Nat.le_of_dvd (by omega) hdvd
  have hiff : orderOf (-2 : ZMod p) / (orderOf (-2 : ZMod p)).gcd 3 = p - 1 ↔
      orderOf (-2 : ZMod p) = p - 1 ∧ p % 3 ≠ 1 := by
    by_cases h3 : 3 ∣ orderOf (-2 : ZMod p)
    · have hg : (orderOf (-2 : ZMod p)).gcd 3 = 3 := Nat.gcd_eq_right h3
      rw [hg]
      constructor
      · intro h; omega
      · rintro ⟨h, _⟩; rw [h] at h3; omega
    · have hg : (orderOf (-2 : ZMod p)).gcd 3 = 1 := by
        have := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3
        exact Nat.Coprime.gcd_eq_one (Nat.Coprime.symm this)
      rw [hg, Nat.div_one]
      constructor
      · intro h; refine ⟨h, ?_⟩; rw [h] at h3; omega
      · exact fun h => h.1
  refine ⟨hiff, ?_⟩
  intro h
  obtain ⟨ho, h31⟩ := hiff.mp h
  have h3 : p ≠ 3 := by
    rintro rfl
    have : (-2 : ZMod 3) = 1 := rfl
    rw [this, orderOf_one] at ho
    omega
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two h2)
  have hnsq : ¬ IsSquare (-2 : ZMod p) := by
    rintro ⟨r, hr⟩
    have hr0 : r ≠ 0 := by rintro rfl; apply hne; rw [hr]; ring
    have hpow : (-2 : ZMod p) ^ ((p - 1) / 2) = 1 := by
      rw [hr, ← sq, ← pow_mul]
      have : 2 * ((p - 1) / 2) = p - 1 := by omega
      rw [this]
      exact ZMod.pow_card_sub_one_eq_one hr0
    have := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one hpow)
    omega
  rw [ZMod.exists_sq_eq_neg_two_iff h2] at hnsq
  have h30 : p % 3 ≠ 0 := by
    intro h0
    rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  have fin : ∀ q : ℕ, q % 2 = 1 → ¬(q % 8 = 1 ∨ q % 8 = 3) → q % 3 ≠ 0 → q % 3 ≠ 1 →
      q % 24 = 5 ∨ q % 24 = 23 := by
    intro q a b c d
    have e8 : q % 8 = q % 24 % 8 := (Nat.mod_mod_of_dvd q (by norm_num)).symm
    have e3 : q % 3 = q % 24 % 3 := (Nat.mod_mod_of_dvd q (by norm_num)).symm
    have e2 : q % 2 = q % 24 % 2 := (Nat.mod_mod_of_dvd q (by norm_num)).symm
    have hr : q % 24 < 24 := Nat.mod_lt _ (by norm_num)
    rw [e8] at b
    rw [e3] at c d
    rw [e2] at a
    generalize q % 24 = r at a b c d hr ⊢
    interval_cases r <;> simp_all
  exact fin p hodd hnsq h30 h31
