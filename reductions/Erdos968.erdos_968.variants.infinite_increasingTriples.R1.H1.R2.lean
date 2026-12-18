import OMAReductions.R_Erdos968_erdos_968_variants_infinite_increasingTriples_R1
import Mathlib

/-!
# H1 of R1 from an isolated reduced residue class and Linnik's theorem

The step `R1.H1` asks for two consecutive prime gaps, each at least `C * log` of its
lower endpoint, for every fixed `C`. The published route is Ford–Maynard–Tao
(arXiv:1511.04468, Theorem 1 with k = 2), whose Maier-matrix sieve is the content of the
already-filed reduction `R1.H1.R1`.

There is a much shorter route that needs no sieve: the *elementary* Rankin–Westzynthius
covering produces a modulus `q`, a unit `a < q` and a radius `r` with `r ≥ K * log q` such
that every `a ± d` (`1 ≤ d ≤ r`) shares a prime factor with `q` (this is hypothesis `H1`
below; it is already *proved* on main as step `...R2.H1`, `proofs/...R2.H1.lean`). If
Linnik's theorem supplies a prime `p ≡ a (mod q)` with `p ≤ q ^ L` (`H2` below, the
unproved input `...R2.H2`), then `p ± d` is divisible by a prime factor `ℓ | q` with
`ℓ ≤ q < p ± d`, hence composite. So the two gaps around `p` are both at least `r`, and
`log p ≤ L * log q ≤ r * L / K ≤ r / C` for `K ≥ 2 * C * L`. This is the parent's `R2`
argument with the two-gap conclusion instead of the `u n` monotonicity.

Nothing here is new mathematics: it records that this step's only missing input is
Linnik, not the FMT sieve.
-/

namespace OMA.R_Erdos968_erdos_968_variants_infinite_increasingTriples_R1_H1_R2

/-- An isolated invertible class modulo `q`, with an arbitrary logarithmic radius.
Proved on main as step `Erdos968.erdos_968.variants.infinite_increasingTriples.R2.H1`. -/
def H1 : Prop := ∀ K Q : ℕ, ∃ q ≥ Q, ∃ a r : ℕ,
    a < q ∧ a.Coprime q ∧ r ≤ q ∧ (K : ℝ) * Real.log q ≤ r ∧
    ∀ d, 0 < d → d ≤ r → ¬ (a + d).Coprime q ∧ ¬ (a + (q - d)).Coprime q

/-- Linnik's theorem: a fixed power of the modulus bounds the least prime in a reduced
residue class. This is the unproved input `...R2.H2`. -/
def H2 : Prop := ∃ L : ℕ, ∀ q a : ℕ, 2 ≤ q → a.Coprime q →
    ∃ p : ℕ, p.Prime ∧ p ≡ a [MOD q] ∧ p ≤ q ^ L

/-- All other primes lie outside the covered offsets. Primes dividing `q` are handled
separately, since they need not be coprime to `q`. -/
private lemma radius_le_prime_dist {q a r p : ℕ} (hq : 0 < q) (hr : r ≤ q)
    (hcover : ∀ d, 0 < d → d ≤ r → ¬ (a + d).Coprime q ∧ ¬ (a + (q - d)).Coprime q)
    (hlift : 2 * q ≤ p) (hres : p ≡ a [MOD q])
    {s : ℕ} (hs : s.Prime) (hne : s ≠ p) : r ≤ Nat.dist s p := by
  by_cases hsmall : s ≤ q
  · rw [Nat.dist_eq_sub_of_le (by omega)]
    omega
  have hunit := hs.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hq (by omega))
  by_contra! hclose
  rcases lt_or_gt_of_ne hne with hleft | hright
  · rw [Nat.dist_eq_sub_of_le hleft.le] at hclose
    let d := p - s
    have hd : 0 < d := Nat.sub_pos_of_lt hleft
    have hdr : d ≤ r := hclose.le
    have heq : p + (q - d) = s + q := by dsimp [d] at *; omega
    have hshift := hres.add_right (q - d)
    rw [heq] at hshift
    have hsmod : s ≡ a + (q - d) [MOD q] := by simpa [Nat.ModEq] using hshift
    exact (hcover d hd hdr).2 (hsmod.gcd_eq.symm.trans hunit)
  · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hright.le] at hclose
    let d := s - p
    have hshift := hres.add_right d
    have heq : p + d = s := by dsimp [d]; omega
    rw [heq] at hshift
    exact (hcover d (Nat.sub_pos_of_lt hright) hclose.le).1 (hshift.gcd_eq.symm.trans hunit)

theorem main : H1 → H2 →
    OMA.R_Erdos968_erdos_968_variants_infinite_increasingTriples_R1.H1 := by
  intro hcovering ⟨L, hlinnik⟩ C N
  let P := Nat.nth Nat.Prime
  have hmono : StrictMono P := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  by_cases hC : C ≤ 0
  · -- `C ≤ 0`: both lower bounds are non-positive, and the gaps are positive.
    have hpos (i : ℕ) : (0 : ℝ) ≤ Real.log (P i) :=
      Real.log_nonneg (by exact_mod_cast (Nat.prime_nth_prime i).one_le)
    have hlt (i : ℕ) : (P i : ℝ) < (P (i + 1) : ℝ) := by
      exact_mod_cast hmono (Nat.lt_succ_self i)
    refine ⟨N, le_rfl, ?_, ?_⟩
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg hC (hpos N), hlt N]
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg hC (hpos (N + 1)), hlt (N + 1)]
  · -- `0 < C`: take the covering with radius `K log q ≥ 2 C L log q`.
    have hCpos : 0 < C := not_le.mp hC
    let K0 : ℕ := ⌈2 * C * (L : ℝ)⌉₊ + 1
    have hK0 : 2 * C * (L : ℝ) ≤ (K0 : ℝ) := by
      have hle := Nat.le_ceil (2 * C * (L : ℝ))
      have hcast : ((⌈2 * C * (L : ℝ)⌉₊ : ℕ) : ℝ) ≤ (K0 : ℝ) := by
        push_cast [K0]
        linarith
      exact hle.trans hcast
    obtain ⟨q, hlarge, a, r, ha, hunit, hr, hlength, hcover⟩ :=
      hcovering K0 (max 4 (P (N + 1)))
    have hq : 4 ≤ q := (le_max_left _ _).trans hlarge
    have haMod : a + q * 2 ≡ a [MOD q] := Nat.add_mul_mod_self_left a q 2
    have hcop : (a + q * 2).Coprime q := haMod.gcd_eq.trans hunit
    obtain ⟨p, hp, hclass, hbound⟩ := hlinnik (q ^ 2) (a + q * 2) (by nlinarith) (hcop.pow_right 2)
    have hrep : a + q * 2 < q ^ 2 := by nlinarith
    have hmin := hclass.symm.le_of_lt_add (show a + q * 2 < p + q ^ 2 by omega)
    have hres := (hclass.of_dvd (dvd_pow_self q (by decide : 2 ≠ 0))).trans haMod
    have hsep {s : ℕ} (hs : s.Prime) (hne : s ≠ p) : r ≤ Nat.dist s p :=
      radius_le_prime_dist (by omega : 0 < q) hr hcover (by omega : 2 * q ≤ p) hres hs hne
    have hscale := Real.log_le_log (by exact_mod_cast hp.pos)
      (show (p : ℝ) ≤ ((q : ℝ) ^ 2) ^ L by exact_mod_cast hbound)
    rw [Real.log_pow, Real.log_pow] at hscale
    push_cast at hlength hscale
    have hlog : 0 < Real.log q := Real.log_pos (by exact_mod_cast (show 1 < q by omega))
    -- `C * log p ≤ r`
    have hClogp : C * Real.log p ≤ (r : ℝ) := by
      have h1 : C * Real.log p ≤ C * ((L : ℝ) * (2 * Real.log q)) :=
        mul_le_mul_of_nonneg_left hscale hCpos.le
      have h2 : C * ((L : ℝ) * (2 * Real.log q)) = (2 * C * (L : ℝ)) * Real.log q := by ring
      rw [h2] at h1
      have h3 : (2 * C * (L : ℝ)) * Real.log q ≤ (K0 : ℝ) * Real.log q :=
        mul_le_mul_of_nonneg_right hK0 hlog.le
      exact h1.trans (h3.trans hlength)
    -- the index of `p`
    let k := Nat.count Nat.Prime p
    have hk : P k = p := Nat.nth_count hp
    have hNk : N + 1 < k := by
      apply hmono.lt_iff_lt.mp
      rw [hk]
      have := (le_max_right 4 (P (N + 1))).trans hlarge
      omega
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    have hmid : P (n + 1) = p := by simpa only [hn] using hk
    have hleft : P n < p := by
      rw [← hmid]
      exact hmono (Nat.lt_succ_self n)
    have hright : p < P (n + 2) := by
      rw [← hmid]
      exact hmono (Nat.lt_succ_self (n + 1))
    have hleftGap := hsep (Nat.prime_nth_prime n) hleft.ne
    have hrightGap := hsep (Nat.prime_nth_prime (n + 2)) hright.ne'
    rw [Nat.dist_eq_sub_of_le hleft.le] at hleftGap
    rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hright.le] at hrightGap
    have h1 : (r : ℝ) ≤ (p : ℝ) - P n := by
      rw [le_sub_iff_add_le]
      exact_mod_cast (show r + P n ≤ p by omega)
    have h2 : (r : ℝ) ≤ (P (n + 2) : ℝ) - p := by
      rw [le_sub_iff_add_le]
      exact_mod_cast (show r + p ≤ P (n + 2) by omega)
    refine ⟨n, by omega, ?_, ?_⟩
    · change C * Real.log (P n) ≤ (P (n + 1) : ℝ) - (P n : ℝ)
      have hlogle : Real.log (P n) ≤ Real.log p :=
        Real.log_le_log (by exact_mod_cast (Nat.prime_nth_prime n).pos) (by exact_mod_cast hleft.le)
      have hmono' : C * Real.log (P n) ≤ r := (mul_le_mul_of_nonneg_left hlogle hCpos.le).trans hClogp
      rw [hmid]
      exact hmono'.trans h1
    · change C * Real.log (P (n + 1)) ≤ (P (n + 2) : ℝ) - (P (n + 1) : ℝ)
      rw [hmid]
      exact hClogp.trans h2

end OMA.R_Erdos968_erdos_968_variants_infinite_increasingTriples_R1_H1_R2
