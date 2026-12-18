import OMAReductions.R_oeis_a110074_R1

/-!
# Reduction oeis-a110074.R1.H1.R1: `v` is squarefree, not prime, and `v ≡ 1 (mod 8)`

The step `H1` says: if `v > 1`, `gcd(6, v) = 1` and `2 φ(v) + 1 = v`, then `6v + 1` is not prime.
From `2 φ(v) + 1 = v` we prove:

* `v` is squarefree. If `p^2 ∣ v`, then `φ(p^2) = p (p - 1)` divides `φ(v)`, so `p` divides both
  `v` and `2 φ(v)`, hence `p ∣ 1`.
* `v` is not prime, since `2 (p - 1) + 1 = p` forces `p = 1`.
* So `v` has two distinct prime factors `p ≠ q`, both odd. Then `φ(pq) = (p - 1)(q - 1)`
  divides `φ(v)`, so `4 ∣ φ(v)` and `v = 2 φ(v) + 1 ≡ 1 (mod 8)`.

The rest is split by `v % 16 ∈ {1, 9}`.
-/

-- Credit: @josephabickel

namespace OMA.R_oeis_a110074_R1_H1_R1

/-- Squarefree non-prime `v ≡ 1 (mod 16)`. -/
def H1 : Prop :=
  ∀ v : ℕ, 1 < v → Nat.Coprime 6 v → Squarefree v → ¬ v.Prime → v % 16 = 1 →
    2 * v.totient + 1 = v → ¬ (6 * v + 1).Prime

/-- Squarefree non-prime `v ≡ 9 (mod 16)`. -/
def H2 : Prop :=
  ∀ v : ℕ, 1 < v → Nat.Coprime 6 v → Squarefree v → ¬ v.Prime → v % 16 = 9 →
    2 * v.totient + 1 = v → ¬ (6 * v + 1).Prime

lemma odd_of_dvd {v p : ℕ} (h6 : Nat.Coprime 6 v) (hp : p.Prime) (hpv : p ∣ v) : p % 2 = 1 := by
  rcases hp.eq_two_or_odd with h | h
  · subst h
    have : 2 ∣ Nat.gcd 6 v := Nat.dvd_gcd (by norm_num) hpv
    rw [h6] at this
    omega
  · exact h

theorem main : H1 → H2 → OMA.R_oeis_a110074_R1.H1 := by
  intro h1 h2 v hv h6 heq
  have hsq : Squarefree v := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hpp
    have hd : (p * p).totient ∣ v.totient := Nat.totient_dvd_of_dvd hpp
    have hpt : p ∣ (p * p).totient := by
      rw [← pow_two, Nat.totient_prime_pow hp (by norm_num)]
      simp
    have h1 : p ∣ 2 * v.totient := dvd_mul_of_dvd_right (hpt.trans hd) 2
    have h2 : p ∣ v := (dvd_mul_right p p).trans hpp
    rw [← heq] at h2
    have := (Nat.dvd_add_right h1).mp h2
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  have hnp : ¬ v.Prime := by
    intro hp
    rw [Nat.totient_prime hp] at heq
    omega
  -- two distinct prime factors
  set p := v.minFac with hpdef
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpv : p ∣ v := Nat.minFac_dvd v
  obtain ⟨w, hw⟩ := hpv
  have hw1 : 1 < w := by
    rcases Nat.lt_or_ge w 2 with h | h
    · interval_cases w
      · omega
      · exact absurd (by rw [hw, mul_one]; exact hp) hnp
    · exact h
  set q := w.minFac with hqdef
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hqw : q ∣ w := Nat.minFac_dvd w
  have hqv : q ∣ v := hw ▸ dvd_mul_of_dvd_right hqw p
  have hpq : p ≠ q := by
    intro h
    rw [Nat.squarefree_iff_prime_squarefree] at hsq
    apply hsq p hp
    rw [hw]
    exact Nat.mul_dvd_mul_left p (h ▸ hqw)
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 hpq
  have hpqv : p * q ∣ v := hcop.mul_dvd_of_dvd_of_dvd ⟨w, hw⟩ hqv
  have hd : (p * q).totient ∣ v.totient := Nat.totient_dvd_of_dvd hpqv
  rw [Nat.totient_mul hcop, Nat.totient_prime hp, Nat.totient_prime hq] at hd
  have hpo := odd_of_dvd h6 hp ⟨w, hw⟩
  have hqo := odd_of_dvd h6 hq hqv
  have h4 : 4 ∣ (p - 1) * (q - 1) := by
    obtain ⟨a, ha⟩ : 2 ∣ p - 1 := by omega
    obtain ⟨b, hb⟩ : 2 ∣ q - 1 := by omega
    rw [ha, hb]
    exact ⟨a * b, by ring⟩
  obtain ⟨c, hc⟩ := h4.trans hd
  rcases (by omega : v % 16 = 1 ∨ v % 16 = 9) with h | h
  · exact h1 v hv h6 hsq hnp h heq
  · exact h2 v hv h6 hsq hnp h heq

end OMA.R_oeis_a110074_R1_H1_R1
