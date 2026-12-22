import OMAStatements.S_wp_are_there_any_wall_sun_sun_primes

-- Reduction wp-are-there-any-wall-sun-sun-primes.R1 of Are there any Wall–Sun–Sun primes?
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- The statement asks for a prime p whose Pisano period k satisfies p^2 | F_k. Wall's classical analysis
-- shows this is the same as p^2 | F_n for SOME index n prime to p. The split isolates the two provable
-- ingredients of that analysis from the open existence question:
--   H1 (provable): the Fibonacci sequence modulo a prime returns to (0, 1), so a Pisano period exists.
--   H2 (provable): the lifting lemma, p | F_n implies p^2 | F_(p n).
--   H3 (open core): some prime p and some index n not divisible by p have p^2 | F_n. This is weaker in
--       form than the target (any index prime to p is allowed, no minimality, no period), and contains
--       the usual definition p^2 | F_(p - (p/5)) as a special case.
-- main: with a the rank of apparition of p, H2 gives p^2 | F_(p a), so p^2 | gcd(F_n, F_(p a)) =
-- F_(gcd(n, p a)) = F_(gcd(n, a)), and minimality of a forces gcd(n, a) = a, hence p^2 | F_a. The
-- Pisano period k (from H1) is a multiple of a, so F_a | F_k.

namespace OMA.R_wp_are_there_any_wall_sun_sun_primes_R1

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → ∃ k : ℕ, 0 < k ∧ Nat.fib k % p = 0 ∧ Nat.fib (k + 1) % p = 1

def H2 : Prop :=
  ∀ p n : ℕ, p ∣ Nat.fib n → p ^ 2 ∣ Nat.fib (p * n)

def H3 : Prop :=
  ∃ p n : ℕ, p.Prime ∧ ¬ p ∣ n ∧ p ^ 2 ∣ Nat.fib n

theorem main : H1 → H2 → H3 → type_of% @OMA.S_wp_are_there_any_wall_sun_sun_primes.main := by
  classical
  rintro h1 h2 ⟨p, n, hp, hpn, hdiv⟩
  -- the Pisano period
  have hex : ∃ k : ℕ, 0 < k ∧ Nat.fib k % p = 0 ∧ Nat.fib (k + 1) % p = 1 := h1 p hp
  have hk := Nat.find_spec hex
  have hkmin : ∀ m, m < Nat.find hex → ¬ (0 < m ∧ Nat.fib m % p = 0 ∧ Nat.fib (m + 1) % p = 1) :=
    fun m hm => Nat.find_min hex hm
  set k := Nat.find hex with hkdef
  -- the rank of apparition
  have hex2 : ∃ a : ℕ, 0 < a ∧ p ∣ Nat.fib a := ⟨k, hk.1, Nat.dvd_of_mod_eq_zero hk.2.1⟩
  have ha := Nat.find_spec hex2
  have hamin : ∀ m, 0 < m → p ∣ Nat.fib m → Nat.find hex2 ≤ m :=
    fun m h0 hm => Nat.find_min' hex2 ⟨h0, hm⟩
  set a := Nat.find hex2 with hadef
  -- every index m with p | F_m is a multiple of a
  have hmult : ∀ m, p ∣ Nat.fib m → a ∣ m := by
    intro m hm
    have hg : p ∣ Nat.fib (Nat.gcd a m) := by
      rw [Nat.fib_gcd]; exact Nat.dvd_gcd ha.2 hm
    have hpos : 0 < Nat.gcd a m := Nat.gcd_pos_of_pos_left m ha.1
    have hle : Nat.gcd a m ≤ a := Nat.le_of_dvd ha.1 (Nat.gcd_dvd_left a m)
    have heq : Nat.gcd a m = a := le_antisymm hle (hamin _ hpos hg)
    rw [← heq]; exact Nat.gcd_dvd_right a m
  -- p^2 | F_a
  have hcop : Nat.Coprime p n := (Nat.Prime.coprime_iff_not_dvd hp).2 hpn
  have h3 : p ^ 2 ∣ Nat.fib (Nat.gcd n (p * a)) := by
    rw [Nat.fib_gcd]; exact Nat.dvd_gcd hdiv (h2 p a ha.2)
  rw [Nat.Coprime.gcd_mul_left_cancel_right a hcop] at h3
  have hp1 : p ∣ Nat.fib (Nat.gcd n a) := Dvd.dvd.trans (Dvd.intro _ (sq p).symm) h3
  have hga : a ∣ Nat.gcd n a := hmult _ hp1
  have hsq : p ^ 2 ∣ Nat.fib a := by
    have : Nat.gcd n a = a := Nat.dvd_antisymm (Nat.gcd_dvd_right n a) hga
    rwa [this] at h3
  have hak : a ∣ k := hmult k (Nat.dvd_of_mod_eq_zero hk.2.1)
  exact ⟨p, hp, k, ⟨hk.1, hk.2.1, hk.2.2, fun m hm0 hmk hm => hkmin m hmk ⟨hm0, hm.1, hm.2⟩⟩,
    Dvd.dvd.trans hsq (Nat.fib_dvd a k hak)⟩

end OMA.R_wp_are_there_any_wall_sun_sun_primes_R1
