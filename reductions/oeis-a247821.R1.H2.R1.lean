import OMAReductions.R_oeis_a247821_R1

/-!
# Restrictions in the odd prime-power branch of iterated sigma

The second divisor sum is a geometric sum. Primality forces its length
to be prime and rules out a base congruent to one modulo that length.
Separately, an odd prime r cannot divide m if sigma(m) is a power of r:
the divisor sum of its full r-primary part is greater than one but
congruent to one modulo r.
-/

namespace OMA.R_oeis_a247821_R1_H2_R1

open ArithmeticFunction

private def G (r n : ℕ) : ℕ := ∑ i ∈ Finset.range n, r ^ i

private theorem G_succ (r n : ℕ) : G r (n + 1) = G r n + r ^ n :=
  Finset.sum_range_succ (fun i => r ^ i) n

private theorem G_ge (r : ℕ) (hr : 0 < r) (n : ℕ) : n ≤ G r n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [G_succ]
    have h : 0 < r ^ n := pow_pos hr n
    omega

private theorem G_gt (r n : ℕ) (hr : 1 < r) (hn : 2 ≤ n) : n < G r n := by
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = j + 2 := ⟨n - 2, by omega⟩
  induction j with
  | zero =>
    simp [G, Finset.sum_range_succ]
    omega
  | succ j ih =>
    rw [show j + 1 + 2 = j + 2 + 1 by omega, G_succ]
    have h : 0 < r ^ (j + 2) := pow_pos (by omega) _
    omega

private theorem G_mul (r a b : ℕ) : G r (a * b) = G r a * G (r ^ a) b := by
  induction b with
  | zero => simp [G]
  | succ b ih =>
    rw [Nat.mul_succ, G, Finset.sum_range_add, G_succ]
    have hf : (∑ i ∈ Finset.range a, r ^ (a * b + i)) = (r ^ a) ^ b * G r a := by
      unfold G
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [pow_add, pow_mul]
    change G r (a * b) + (∑ i ∈ Finset.range a, r ^ (a * b + i)) =
      G r a * (G (r ^ a) b + (r ^ a) ^ b)
    rw [hf, ih]
    ring

private theorem length_prime {r n : ℕ} (hr : 1 < r) (hn : 2 ≤ n)
    (hp : (G r n).Prime) : n.Prime := by
  by_contra hnp
  obtain ⟨a, hd, hne, hlt⟩ := Nat.exists_dvd_of_not_prime hn hnp
  have ha0 : 0 < a := Nat.pos_of_dvd_of_pos hd (by omega)
  have ha : 2 ≤ a := by omega
  have hal : a ≤ n := Nat.le_of_dvd (by omega) hd
  let b := n / a
  have hab : a * b = n := Nat.mul_div_cancel' hd
  have hb : 2 ≤ b := by
    by_contra! h
    have hh := Nat.mul_le_mul_left a (show b ≤ 1 by omega)
    rw [hab, mul_one] at hh
    omega
  rw [← hab, G_mul, Nat.prime_mul_iff] at hp
  have l := G_ge r (by omega) a
  have u := G_ge (r ^ a) (pow_pos (by omega) _) b
  rcases hp with ⟨_, he⟩ | ⟨_, he⟩ <;> omega

private theorem G_mod_one {r d : ℕ} (h : r ≡ 1 [MOD d]) (j : ℕ) :
    G r j ≡ j [MOD d] := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [G_succ]
    simpa using ih.add (h.pow j)

private theorem length_not_dvd {r n : ℕ} (hr : 1 < r) (hn : 2 ≤ n)
    (hp : (G r n).Prime) : ¬ n ∣ r - 1 := by
  rintro ⟨t, ht⟩
  have he : r = n * t + 1 := by omega
  have heq : r ≡ 1 [MOD n] := by
    rw [he]
    have h0 : n * t ≡ 0 [MOD n] := Nat.modEq_zero_iff_dvd.mpr ⟨t, rfl⟩
    simpa using h0.add (Nat.ModEq.refl 1)
  have hd : n ∣ G r n := Nat.modEq_zero_iff_dvd.mp
    ((G_mod_one heq n).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl n)))
  have hh := G_gt r n hr hn
  rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega

private theorem G_mod_self (r j : ℕ) : G r (j + 1) ≡ 1 [MOD r] := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [G_succ]
    have h0 : r ^ (j + 1) ≡ 0 [MOD r] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_pow_self r (by omega))
    simpa using ih.add h0

private theorem base_not_dvd_input {m r e : ℕ} (hm : 1 < m) (hr : r.Prime)
    (hs : sigma 1 m = r ^ e) : ¬ r ∣ m := by
  intro hd
  obtain ⟨a, t, hn, hmt⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (show m ≠ 0 by omega) r hr.one_lt.ne'
  have ha : a ≠ 0 := by
    intro h
    rw [h, pow_zero, one_mul] at hmt
    exact hn (hmt ▸ hd)
  have hc : Nat.Coprime (r ^ a) t :=
    Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd hr).2 hn)
  have hd' : sigma 1 (r ^ a) ∣ r ^ e := by
    refine ⟨sigma 1 t, ?_⟩
    rw [← isMultiplicative_sigma.map_mul_of_coprime hc, ← hmt, hs]
  obtain ⟨j, hj, hsj⟩ := (Nat.dvd_prime_pow hr).mp hd'
  rw [sigma_one_apply_prime_pow hr] at hsj
  change G r (a + 1) = r ^ j at hsj
  have hl := G_ge r hr.pos (a + 1)
  have hj0 : j ≠ 0 := by
    intro hz
    rw [hz, pow_zero] at hsj
    omega
  have hGd : r ∣ G r (a + 1) := by rw [hsj]; exact dvd_pow_self r hj0
  have bad := (Nat.modEq_zero_iff_dvd.mpr hGd).symm.trans (G_mod_self r a)
  change 0 % r = 1 % r at bad
  rw [Nat.zero_mod, Nat.mod_eq_of_lt hr.one_lt] at bad
  omega

/-- The residual square case with no base-prime divisor of the input. -/
def H1 : Prop :=
  ∀ m r : ℕ, Odd m → 1 < m → ¬ IsPrimePow m → r.Prime → Odd r →
    sigma 1 m = r ^ 2 → ¬ r ∣ m → ¬ 3 ∣ r - 1 → ¬ (sigma 1 (r ^ 2)).Prime

/-- The residual higher even powers after the geometric-sum restrictions. -/
def H2 : Prop :=
  ∀ m r e : ℕ, Odd m → 1 < m → ¬ IsPrimePow m → r.Prime → Odd r → Even e →
    4 ≤ e → sigma 1 m = r ^ e → ¬ r ∣ m → (e + 1).Prime → ¬ (e + 1) ∣ r - 1 →
    ¬ (sigma 1 (r ^ e)).Prime

theorem main : H1 → H2 → OMA.R_oeis_a247821_R1.H2 := by
  intro h1 h2 m r e ho hm hn hr hro he hs hp
  have hge : (G r (e + 1)).Prime := by
    rwa [sigma_one_apply_prime_pow hr] at hp
  have he0 : e ≠ 0 := by
    intro h
    rw [h, pow_zero, sigma_one] at hp
    exact Nat.not_prime_one hp
  have hl := length_prime hr.one_lt (by omega : 2 ≤ e + 1) hge
  have hmod := length_not_dvd hr.one_lt (by omega : 2 ≤ e + 1) hge
  have hdiv := base_not_dvd_input hm hr hs
  by_cases he₂ : e = 2
  · subst e
    exact h1 m r ho hm hn hr hro hs hdiv hmod hp
  · have he4 : 4 ≤ e := by
      have heven := Nat.even_iff.mp he
      omega
    exact h2 m r e ho hm hn hr hro he he4 hs hdiv hl hmod hp

end OMA.R_oeis_a247821_R1_H2_R1
