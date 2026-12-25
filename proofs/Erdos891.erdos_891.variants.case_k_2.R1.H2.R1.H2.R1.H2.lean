import OMAReductions.R_Erdos891_erdos_891_variants_case_k_2_R1_H2_R1_H2_R1
import Mathlib

/- Erdős 891. Powers above a mixed 2,3-smooth number. -/
-- Credit: @pankajarm

-- Credit: @bdharris26
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/190815
/- The strict growth estimate and the use of lifting the exponent at odd primes
are taken from @bdharris26. For odd exponents, the geometric sum is odd, so all
factors of 2 in the difference already divide the first factor. -/

namespace OddPlusGap

private lemma growth {u d : ℕ} (hu : 2 ≤ u) (hd : 2 ≤ d) :
    d * (u - 1) < u ^ d - 1 := by
  induction d, hd using Nat.le_induction with
  | base =>
    rw [pow_two]
    have h := Nat.mul_le_mul_right u hu
    omega
  | succ d hd ih =>
    rw [pow_succ, Nat.succ_mul]
    have hpow : u ≤ u ^ d := Nat.le_self_pow (by omega) u
    have hh := Nat.mul_le_mul_left (u ^ d) hu
    omega

private lemma odd_power {a m d : ℕ} (h : a ^ 2 ≡ 1 [MOD m]) (hd : Odd d) :
    a ^ d ≡ a [MOD m] := by
  obtain ⟨k, rfl⟩ := hd
  rw [pow_succ, pow_mul]
  simpa only [one_pow, one_mul] using (h.pow k).mul_right a

private lemma two_part {x k u : ℕ} (hx : 2 ≤ x) (hk : 2 ≤ k) (hu : 2 ≤ u)
    (hodd : Odd k) (hd : 2 ^ u ∣ x ^ k - 1) : 2 ^ u ∣ x - 1 := by
  have hxk := Nat.le_self_pow (by omega : k ≠ 0) x
  have h2 := (dvd_pow_self 2 (by omega : u ≠ 0)).trans hd
  have hx1 : x ≡ 1 [MOD 2] := by
    by_contra h
    have hx2 : 2 ∣ x := by unfold Nat.ModEq at h; omega
    have hpow := hx2.trans (dvd_pow_self x (by omega : k ≠ 0))
    omega
  have hs : (∑ i ∈ Finset.range k, x ^ i) ≡ k [MOD 2] := by
    have he : (∑ i ∈ Finset.range k, x ^ i) ≡ ∑ _i ∈ Finset.range k, (1 : ℕ) [MOD 2] :=
      Nat.ModEq.sum fun i _ => by simpa only [one_pow] using hx1.pow i
    simpa using he
  have hS : Odd (∑ i ∈ Finset.range k, x ^ i) := Nat.odd_iff.mpr (Eq.trans hs (Nat.odd_iff.mp hodd))
  apply (hS.coprime_two_left.pow_left u).dvd_of_dvd_mul_left
  rwa [geom_sum_mul_of_one_le (show 1 ≤ x by omega)]

private lemma three_part {x k v : ℕ} (hx : 2 ≤ x) (hk : 2 ≤ k) (hv : 3 ≤ v)
    (hodd : Odd k) (hd : 3 ^ v ∣ x ^ k - 1) : 3 ^ v ∣ k * (x - 1) := by
  have hxk := Nat.le_self_pow (by omega : k ≠ 0) x
  have h3 := (dvd_pow_self 3 (by omega : v ≠ 0)).trans hd
  have hn : ¬3 ∣ x := by
    intro h
    have hpow := h.trans (dvd_pow_self x (by omega : k ≠ 0))
    omega
  have hm : x ^ 2 ≡ 1 [MOD 3] := by
    rcases (show x % 3 = 1 ∨ x % 3 = 2 by omega) with h | h
    · exact (show x ≡ 1 [MOD 3] from h).pow 2
    · exact ((show x ≡ 2 [MOD 3] from h).pow 2).trans (by decide)
  have hpow := odd_power hm hodd
  have ht : 3 ∣ x - 1 := by unfold Nat.ModEq at hpow; omega
  have hval := padicValNat.pow_sub_pow (x := x) (y := 1) (by decide : Odd 3)
    (by omega) ht hn (by omega : k ≠ 0)
  rw [one_pow] at hval
  rw [Nat.prime_three.pow_dvd_iff_le_factorization (by omega)] at hd
  rw [Nat.prime_three.pow_dvd_iff_le_factorization (Nat.mul_ne_zero (by omega) (by omega)),
    Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply]
  simp only [Nat.factorization_def _ Nat.prime_three] at hd ⊢
  omega

end OddPlusGap

theorem odd_plus_gap : ∀ x k u v : ℕ, 2 ≤ x → 2 ≤ k → 2 ≤ u → 3 ≤ v → Odd k →
    x ^ k ≠ 2 ^ u * 3 ^ v + 1 := by
  intro x k u v hx hk hu hv hodd heq
  have hd : x ^ k - 1 = 2 ^ u * 3 ^ v := by omega
  have h2 := OddPlusGap.two_part hx hk hu hodd (hd.symm ▸ dvd_mul_right (2 ^ u) (3 ^ v))
  have h3 := OddPlusGap.three_part hx hk hv hodd (hd.symm ▸ dvd_mul_left (3 ^ v) (2 ^ u))
  have hc : Nat.Coprime (2 ^ u) (3 ^ v) :=
    ((by decide : Nat.Coprime 2 3).pow_left u).pow_right v
  have hdiv := hc.mul_dvd_of_dvd_of_dvd (dvd_mul_of_dvd_right h2 k) h3
  rw [← hd] at hdiv
  exact (OddPlusGap.growth hx hk).not_ge
    (Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) hdiv)

/-- A pair of consecutive integers with this product would have to be
the two prime powers themselves. Their residues modulo eight are incompatible. -/
private theorem consecutive_two_three_gap {a b u v : ℕ} (hv : 3 ≤ v) (hodd : Odd v)
    (hadj : a + 1 = b ∨ b + 1 = a) (ha : Odd a) (h : a * b = 2 ^ u * 3 ^ v) : False := by
  have hvbig : 27 ≤ 3 ^ v := Nat.pow_le_pow_right (by decide : 0 < 3) hv
  have hlarge : 27 ≤ a * b := by
    rw [h]
    exact hvbig.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have habig : 1 < a := by
    by_contra! hlo
    have hl := Nat.mul_le_mul hlo (show b ≤ 2 by omega)
    omega
  have h2 : Nat.Coprime (2 ^ u) a := (Nat.coprime_two_left.mpr ha).pow_left u
  have ha3 : a ∣ 3 ^ v :=
    h2.symm.dvd_of_dvd_mul_left (h ▸ dvd_mul_right a b)
  have h3 : 3 ∣ a := by
    obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp ha3
    exact dvd_pow_self 3 (by rintro rfl; simp at habig)
  have hb3 : Nat.Coprime b (3 ^ v) :=
    ((show Nat.Prime 3 by decide).coprime_iff_not_dvd.mpr (by omega : ¬ 3 ∣ b)).symm.pow_right v
  have hb2 : b ∣ 2 ^ u := hb3.dvd_of_dvd_mul_right (h ▸ dvd_mul_left b a)
  have h2b : 2 ^ u ∣ b := h2.dvd_of_dvd_mul_left (h.symm ▸ dvd_mul_right _ _)
  have beq := Nat.dvd_antisymm hb2 h2b
  rw [beq, mul_comm] at h
  have aeq : a = 3 ^ v := Nat.eq_of_mul_eq_mul_left (by positivity) h
  have hu : 3 ≤ u := by
    by_contra! hsmall
    have : 2 ^ u ≤ 4 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : u ≤ 2)
    omega
  have bmod : 8 ∣ b := by rw [beq]; exact pow_dvd_pow 2 hu
  have amod : a ≡ 3 [MOD 8] := by
    obtain ⟨j, rfl⟩ := hodd
    rw [aeq, pow_succ, pow_mul]
    simpa using ((show 3 ^ 2 ≡ 1 [MOD 8] by decide).pow j).mul_right 3
  change a % 8 = 3 at amod
  omega

theorem even_plus_gap : ∀ x k u v : ℕ, 2 ≤ x → 2 ≤ k → 2 ≤ u → 3 ≤ v →
    Odd v → Even k → x ^ k ≠ 2 ^ u * 3 ^ v + 1 := by
  intro x k u v _ _ hu hv hodd hk h
  obtain ⟨t, rfl⟩ := hk
  rw [pow_add, ← sq] at h
  have hpar : Odd (x ^ t) := by
    apply Nat.not_even_iff_odd.mp
    intro he
    have hd : 2 ∣ (x ^ t) ^ 2 := dvd_pow (even_iff_two_dvd.mp he) (by decide)
    have hd' : 2 ∣ 2 ^ u * 3 ^ v := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
    omega
  obtain ⟨a, ha⟩ := hpar
  have hprod : a * (a + 1) = 2 ^ (u - 2) * 3 ^ v := by
    rw [ha, ← Nat.sub_add_cancel hu, pow_add] at h
    nlinarith
  rcases Nat.even_or_odd a with he | ho
  · exact consecutive_two_three_gap hv hodd (Or.inr rfl) (by obtain ⟨j,hj⟩ := he; exact ⟨j,by omega⟩ : Odd (a + 1))
      ((mul_comm _ _).trans hprod)
  · exact consecutive_two_three_gap hv hodd (Or.inl rfl) ho hprod

theorem OMA.solution : OMA.R_Erdos891_erdos_891_variants_case_k_2_R1_H2_R1_H2_R1.H2 := by
  intro x k u v hx hk hu hv ho
  rcases Nat.even_or_odd k with he | hodd
  · exact even_plus_gap x k u v hx hk hu hv ho he
  · exact odd_plus_gap x k u v hx hk hu hv hodd
